import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s30468 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954857688331354156) (lf 57349) (lf 57349)) (node (lf 10625756950164884619280) (lf 128655075131446) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12396716465226540220432) (lf 76973665943564) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2023651)) (node (node (lf 106507) (lf 1026940571136852058) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 8633895976193365557292) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348821) (lf 8191327223218675843084) (lf 53332287348821) (lf 53332287348821)) (lf 3195157)) (node (node (lf 7748434236364146507923) (lf 7896125281440327368728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 8412670159695316156468) (lf 4094074925) (lf 4094074925)) (node (lf 105784551419033653416149022) (lf 7969759136447480545306) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424599)) (node (node (lf 2214797321) (lf 8633895967397272535068) (lf 2214797321) (lf 2214797321)) (node (lf 15638077577) (lf 9150539925943575281722) (lf 15638077577) (lf 15638077577)) (lf 16577519783) (lf 10201686040))) (node (node (node (lf 1597573) (lf 1008905281906409524) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 125358016593996) (lf 55528894341157) (lf 55528894341157)) (node (lf 5839167571) (lf 5682263784414951669772) (lf 5839167571) (lf 5839167571)) (lf 974903)) (node (node (lf 6346382602072256233604) (lf 6346382606463792283672) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550840499) (lf 8412670155297269645356) (lf 12550840499) (lf 12550840499)) (node (lf 15101272279) (lf 891794094777696276) (lf 15101272279) (lf 15101272279)) (lf 3277089)) (node (node (lf 86321931657349) (lf 8412724187497681911832) (lf 86321931657349) (lf 86321931657349)) (node (lf 15235342531) (lf 8634085131775761973300) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457315920) (lf 999913472794427424) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391845)) (node (node (lf 32437539397651) (lf 7896161312436369653788) (lf 32437539397651) (lf 32437539397651)) (node (lf 129206375243971) (lf 8634085144969901506636) (lf 129206375243971) (lf 129206375243971)) (lf 1974505) (lf 1116976279800709144))) (node (node (node (lf 4630585349) (lf 1116994971498381370) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682631049348) (lf 136353804124246) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12544308436063486623812) (lf 8559964867118130970636) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 136905708339416)) (node (node (lf 1302667) (lf 123155503644696) (lf 1302667) (lf 1302667)) (node (lf 93091568025196665124454420) (lf 9150593961442522431532) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232909840411) (lf 972859988789952534) (lf 52232909840411) (lf 52232909840411)) (lf 3178809)) (node (node (lf 47832447000599) (lf 131951865233436) (lf 47832447000599) (lf 47832447000599)) (node (lf 125907840311429) (lf 7896161326730020814902) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 8191264189316566958122) (lf 15369789603) (lf 15369789603)) (lf 3457393)) (node (node (lf 18143888236557) (lf 9150611967044938924060) (lf 18143888236557) (lf 18143888236557)) (node (lf 1495239061920055308) (lf 8855446078252865290324) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 129207851638955) (lf 1116978478823964700))) (node (node (node (lf 188423) (lf 1053958870366240852) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 6715425585324827770924) (lf 129205167038635) (lf 129205167038635)) (node (lf 103367511432038939215151126) (lf 972854491231813644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3514795)) (node (node (lf 1187977) (lf 8043591147639215128600) (lf 1187977) (lf 1187977)) (node (lf 1107986125593821334) (lf 8264979113515059462196) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1794205) (lf 8560226081394077073430) (lf 1794205) (lf 1794205)) (lf 3195211)) (node (node (lf 7896026202252887867526) (lf 7527082315773431414812) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15637995717) (lf 8855419040162426601526) (lf 15637995717) (lf 15637995717)) (node (lf 1044961022799544484) (lf 8781623065464292442182) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3391869)) (node (node (lf 2214846491) (lf 112162266251316) (lf 2214846491) (lf 2214846491)) (node (lf 14027448519) (lf 9150611998930776129622) (lf 14027448519) (lf 14027448519)) (lf 1974385) (lf 14630838362)))) (node (node (node (node (lf 548869) (lf 1053936880133685292) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 116560715481146) (lf 2886000675) (lf 2886000675)) (node (lf 15101206735) (lf 7969660047360073564168) (lf 15101206735) (lf 15101206735)) (lf 1859763)) (node (node (lf 1155211) (lf 1053965467436007520) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 7822257251347178405932) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348761) (lf 675621310113693716) (lf 53332287348761) (lf 53332287348761)) (lf 3277079)) (node (node (lf 46732801122323) (lf 7896161310237346398232) (lf 46732801122323) (lf 46732801122323)) (node (lf 1532063) (lf 8043744285419708792884) (lf 1532063) (lf 1532063)) (node (lf 122610245099727) (lf 8781541976481743814682) (lf 122610245099727) (lf 122610245099727)) (lf 3391835)) (node (node (lf 84122774184073) (lf 8043618171436002656284) (lf 84122774184073) (lf 84122774184073)) (node (lf 1044949476048404616) (lf 9150593969139103825978) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1108013066850189478) (lf 819738704125280280))) (node (node (node (lf 1597575) (lf 1080962875944468532) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 117661971955796) (lf 99517413499043) (lf 99517413499043)) (node (lf 14430150867) (lf 6272559594774731063308) (lf 14430150867) (lf 14430150867)) (lf 16712130743)) (node (node (lf 7527046286980775231620) (lf 7895909108658213191704) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388643) (lf 8043744281021662281772) (lf 12282388643) (lf 12282388643)) (node (lf 14564384921) (lf 1044916484389994516) (lf 14564384921) (lf 14564384921)) (lf 3227943)) (node (node (lf 117108257235077) (lf 9150666008041444212760) (lf 117108257235077) (lf 117108257235077)) (node (lf 1613893) (lf 8855491096656953032756) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 1044953867785797664) (lf 15101321425) (lf 15101321425)) (lf 3211625)) (node (node (lf 85232590957989897410068490) (lf 8634031075386093895708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8634004080183119200394) (lf 9150639015030982262860) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16712016101) (lf 810733703893778460))) (node (node (node (lf 4630814725) (lf 1008918475777507404) (lf 4630814725) (lf 4630814725)) (node (lf 1324087980348203014) (lf 131956025983066) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12544308436063486509076) (lf 7231817308207136849932) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 7986864223)) (node (node (lf 1695903) (lf 136349643374616) (lf 1695903) (lf 1695903)) (node (lf 99517749035156) (lf 9150666019036560490540) (lf 99517749035156) (lf 99517749035156)) (node (lf 1558297154224209946) (lf 8560027923010472411158) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391803)) (node (node (lf 84023517546404981246148614) (lf 6862963500321660567580) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1468216364241534982) (lf 8634031089679745056822) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 15772442819) (lf 7969903274725300846660) (lf 15772442819) (lf 15772442819)) (lf 3424627)) (node (node (lf 33537051025421) (lf 100067101294636) (lf 33537051025421) (lf 33537051025421)) (node (lf 1695823) (lf 9150639019429028773972) (lf 1695823) (lf 1695823)) (lf 129207784521898) (lf 12080701492))) (node (node (node (lf 1237127) (lf 981902375571374166) (lf 1237127) (lf 1237127)) (node (lf 1053944578930204810) (lf 7896017206044386557996) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 119311441649815) (lf 8191093036038052151308) (lf 119311441649815) (lf 119311441649815)) (lf 3260681)) (node (node (lf 1543675923) (lf 9150395792063801491480) (lf 1543675923) (lf 1543675923)) (node (lf 8120606745) (lf 9150422829054728552500) (lf 8120606745) (lf 8120606745)) (node (lf 1745101) (lf 738675003700281370) (lf 1745101) (lf 1745101)) (lf 3178833)) (node (node (lf 18143619768341) (lf 8264952078723155656732) (lf 18143619768341) (lf 18143619768341)) (node (lf 14027382921) (lf 9150593966940080570422) (lf 14027382921) (lf 14027382921)) (node (lf 15638225063) (lf 8781587038866296668234) (lf 15638225063) (lf 15638225063)) (lf 3506557)) (node (node (lf 6375596059) (lf 123157382692916) (lf 6375596059) (lf 6375596059)) (node (lf 14966972619) (lf 9150593986731289870426) (lf 14966972619) (lf 14966972619)) (lf 202317723664464) (lf 15301927012)))) (node (node (node (node (lf 286739) (lf 819754097556504628) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 125356808634426) (lf 15235063971) (lf 15235063971)) (node (lf 14027432081) (lf 8559964864919107715080) (lf 14027432081) (lf 14027432081)) (lf 958565)) (node (node (lf 42333143965709) (lf 1080989262411497483) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174653585) (lf 7822338316140471222316) (lf 16174653585) (lf 16174653585)) (node (lf 66526426865689) (lf 7305604288900155785236) (lf 66526426865689) (lf 66526426865689)) (lf 3244315)) (node (node (lf 46731190509573) (lf 9150539907251877609496) (lf 46731190509573) (lf 46731190509573)) (node (lf 4765294659) (lf 8855401024664405458996) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708908190) (lf 909820588183601184) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277151)) (node (node (lf 84122707067016) (lf 8855274910680699322396) (lf 84122707067016) (lf 84122707067016)) (node (lf 1663051) (lf 7896161338824648720460) (lf 1663051) (lf 1663051)) (lf 66528037642341) (lf 954846692946640920))) (node (node (node (lf 1335443) (lf 1116992772206690358) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 128657088397396) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430134467) (lf 7674512144379207122956) (lf 14430134467) (lf 14430134467)) (lf 2039929)) (node (node (lf 385055) (lf 94568200896536) (lf 385055) (lf 385055)) (node (lf 6863008549520194945170) (lf 8855401020266358947884) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564368537) (lf 7674728321559367811092) (lf 14564368537) (lf 14564368537)) (lf 3162411)) (node (node (lf 117110136283269) (lf 102265050841116) (lf 117110136283269) (lf 117110136283269)) (node (lf 15369543875) (lf 8043618185729653817398) (lf 15369543875) (lf 15369543875)) (node (lf 7181475939) (lf 8191264186018032074788) (lf 7181475939) (lf 7181475939)) (lf 3441003)) (node (node (lf 120409073885339) (lf 9150548916650155622428) (lf 120409073885339) (lf 120409073885339)) (node (lf 1679437) (lf 8412679184486756958292) (lf 1679437) (lf 1679437)) (lf 61030076604459) (lf 918820095219302428))) (node (node (node (lf 13221568645) (lf 1080976070084001868) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 131956428636256) (lf 1400875) (lf 1400875)) (node (lf 972894631594852500) (lf 7969687071156861091852) (lf 972894631594852500) (lf 972894631594852500)) (lf 25636487262)) (node (node (lf 2214731789) (lf 7822194189957278826520) (lf 2214731789) (lf 2214731789)) (node (lf 3691307031) (lf 8264961099116549947444) (lf 3691307031) (lf 3691307031)) (node (lf 122610245066955) (lf 7969876227838769135638) (lf 122610245066955) (lf 122610245066955)) (lf 3547567)) (node (node (lf 118207768879251) (lf 8043555121041219354652) (lf 118207768879251) (lf 118207768879251)) (node (lf 14430036163) (lf 8265105215404137693238) (lf 14430036163) (lf 14430036163)) (node (lf 57731139018789) (lf 8781695121958818873412) (lf 57731139018789) (lf 57731139018789)) (lf 3408249)) (node (node (lf 10478020867438799962132) (lf 117659287601196) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 7449747535) (lf 8634058128869695373398) (lf 7449747535) (lf 7449747535)) (lf 7584211023) (lf 12483354682))) (node (node (node (lf 9739988966106397196292) (lf 1026938372113596502) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538124898341) (lf 8633886968994110799916) (lf 33538124898341) (lf 33538124898341)) (node (lf 135804653068439) (lf 7674737324360576057356) (lf 135804653068439) (lf 135804653068439)) (lf 3260685)) (node (node (lf 10403094675) (lf 8633895965198249279512) (lf 10403094675) (lf 10403094675)) (node (lf 1414163272303001642) (lf 8265060178308352278580) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1826911) (lf 909811792090497050) (lf 1826911) (lf 1826911)) (lf 3342673)) (node (node (lf 48930482233367) (lf 9150395794262824747036) (lf 48930482233367) (lf 48930482233367)) (node (lf 14564335813) (lf 9150639002936354357302) (lf 14564335813) (lf 14564335813)) (node (lf 16577798311) (lf 8191327260602071187536) (lf 16577798311) (lf 16577798311)) (lf 3408255)) (node (node (lf 14966579355) (lf 136351522422836) (lf 14966579355) (lf 14966579355)) (node (lf 16040845519) (lf 9150666044325327929434) (lf 16040845519) (lf 16040845519)) (lf 132507124957392) (lf 16107266160)))) (node (node (node (node (lf 1106053) (lf 954862086377865268) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 116561923440716) (lf 12013887651) (lf 12013887651)) (node (lf 16174948497) (lf 7453250292487068925960) (lf 16174948497) (lf 16174948497)) (lf 991351)) (node (node (lf 80999653353768227677749252) (lf 1117021359509012586) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 8412634126500250615852) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449987498008) (lf 8191048004439824875540) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3490077)) (node (node (lf 99516071190675) (lf 8634040080386325397528) (lf 99516071190675) (lf 99516071190675)) (node (lf 14161584323) (lf 8634058110177997701172) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 1044943972181000224) (lf 53332690018385) (lf 53332690018385)) (lf 3440993)) (node (node (lf 118757524684936) (lf 8412634117704157593628) (lf 118757524684936) (lf 118757524684936)) (node (lf 99740291179273090748661770) (lf 8265105227498765598796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175145189) (lf 1008889888743620632))) (node (node (node (lf 1089541) (lf 1008908580441292858) (lf 1089541) (lf 1089541)) (node (lf 1026919682631049378) (lf 123159664394326) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8043744303020015894674) (lf 8781316788803793485836) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13872496543863466164312)) (node (node (lf 1187979) (lf 112160387203096) (lf 1187979) (lf 1187979)) (node (lf 4094074917) (lf 8634058105779951190060) (lf 4094074917) (lf 4094074917)) (node (lf 136904298930329) (lf 8560199058696801173524) (lf 136904298930329) (lf 136904298930329)) (lf 3522861)) (node (node (lf 7822230218758660702340) (lf 119857237147676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 13758931077) (lf 8265060179407863906358) (lf 13758931077) (lf 13758931077)) (node (lf 7181459491) (lf 7305793452179133595690) (lf 7181459491) (lf 7181459491)) (lf 3309935)) (node (node (lf 8043618172539944263818) (lf 8634085118581622439964) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 44535388872717) (lf 8265123246295321624660) (lf 44535388872717) (lf 44535388872717)) (lf 1630361895557480490) (lf 1008892087766876188))) (node (node (node (lf 11074183301) (lf 981901276328181844) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 136354743648356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48934106488855) (lf 882782497342226444) (lf 48934106488855) (lf 48934106488855)) (lf 3293443)) (node (node (lf 5436088337) (lf 8855211858086892765208) (lf 5436088337) (lf 5436088337)) (node (lf 12282290327) (lf 9150404814656219037748) (lf 12282290327) (lf 12282290327)) (node (lf 999919527894007962) (lf 7969903249436533407766) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260743)) (node (node (lf 118209782145171) (lf 8855211860285916020764) (lf 118209782145171) (lf 118209782145171)) (node (lf 1761479) (lf 9150548930943806783542) (lf 1761479) (lf 1761479)) (node (lf 13134604255219358924836) (lf 8191291226307494019142) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3506553)) (node (node (lf 10537361557) (lf 131952938975276) (lf 10537361557) (lf 10537361557)) (node (lf 6375989319) (lf 8634085150467459645526) (lf 6375989319) (lf 6375989319)) (lf 132507192090831) (lf 14228185172))) (node (node (node (lf 10268778629) (lf 1117010364392734806) (lf 10268778629) (lf 10268778629)) (node (lf 1351112876580225060) (lf 7527091331768779194412) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 9076770979996205891734) (lf 8560199054298754662412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244303)) (node (node (lf 12013723795) (lf 7896044216647034552344) (lf 12013723795) (lf 12013723795)) (node (lf 102816283967642) (lf 9150503893848021368884) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510338135) (lf 8560027925209495666714) (lf 6510338135) (lf 6510338135)) (lf 3473749)) (node (node (lf 18143619751945) (lf 7896026204447548293148) (lf 18143619751945) (lf 18143619751945)) (node (lf 14564237449) (lf 9150503897146556252218) (lf 14564237449) (lf 14564237449)) (node (lf 15235342503) (lf 8560289168072744091736) (lf 15235342503) (lf 15235342503)) (lf 128652189450247)) (node (node (lf 53328528793629) (lf 117659958689846) (lf 53328528793629) (lf 53328528793629)) (node (lf 62128917192781) (lf 9150666047623862812768) (lf 62128917192781) (lf 62128917192781)) (lf 811091) (lf 16644137080))))) (node (node (node (node (node (lf 90117) (lf 963864887586111532) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 131953610063926) (lf 1335331) (lf 1335331)) (node (lf 12396716473473078771728) (lf 5460866824533992112136) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2023635)) (node (node (lf 221195) (lf 1053962168901124186) (lf 221195) (lf 221195)) (node (lf 11611185293) (lf 8855256905078282829868) (lf 11611185293) (lf 11611185293)) (node (lf 66526426882133) (lf 8560262104693537964044) (lf 66526426882133) (lf 66526426882133)) (lf 3162391)) (node (node (lf 1220629) (lf 8412634115505134338072) (lf 1220629) (lf 1220629)) (node (lf 4094074909) (lf 8634031088580233429044) (lf 4094074909) (lf 4094074909)) (node (lf 123710025195735) (lf 8781532969282489057306) (lf 123710025195735) (lf 123710025195735)) (lf 3490135)) (node (node (lf 48930482233353) (lf 9150404801462079504412) (lf 48930482233353) (lf 48930482233353)) (node (lf 15638143113) (lf 8265105217603160948794) (lf 15638143113) (lf 15638143113)) (lf 1108016365787955398) (lf 774702708119928856))) (node (node (node (lf 1138823) (lf 1026919680415924276) (lf 1138823) (lf 1138823)) (node (lf 55528894275589) (lf 128656551526476) (lf 55528894275589) (lf 55528894275589)) (node (lf 6107603027) (lf 666609712812425228) (lf 6107603027) (lf 6107603027)) (lf 7986667575)) (node (node (lf 7526974222789667537028) (lf 6641530511643681980440) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170915) (lf 8634031084182186917932) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930391) (lf 909808493555613716) (lf 136904298930391) (lf 136904298930391)) (lf 3227941)) (node (node (lf 99516339658901) (lf 9150593950447406153752) (lf 99516339658901) (lf 99516339658901)) (node (lf 14161633475) (lf 9150593965840568942644) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457315872) (lf 1044949469739221024) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424613)) (node (node (lf 50031738724379) (lf 8043735265026314502172) (lf 50031738724379) (lf 50031738724379)) (node (lf 129207314800843) (lf 9150593979034708475980) (lf 129207314800843) (lf 129207314800843)) (lf 2040041) (lf 10470088732))) (node (node (node (lf 1409392645) (lf 954875280517398604) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 123159932829786) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12544308436063486623764) (lf 693631310576697356) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16712007896)) (node (node (lf 1695883) (lf 125354526933016) (lf 1695883) (lf 1695883)) (node (lf 99517816152213) (lf 8634103141776224976940) (lf 99517816152213) (lf 99517816152213)) (node (lf 50033349713947) (lf 999881586956828694) (lf 50033349713947) (lf 50033349713947)) (lf 3211577)) (node (node (lf 47830836371475) (lf 136349911810076) (lf 47830836371475) (lf 47830836371475)) (node (lf 8412670172895966150788) (lf 8043735279319965663286) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925347) (lf 7969930282029413957674) (lf 1925347) (lf 1925347)) (lf 3482023)) (node (node (lf 33537319477275) (lf 9150638988642703196188) (lf 33537319477275) (lf 33537319477275)) (node (lf 14027432139) (lf 9150593983432754987092) (lf 14027432139) (lf 14027432139)) (lf 130857656139978) (lf 11543830572))) (node (node (node (lf 319495) (lf 1080980468130512980) (lf 319495) (lf 319495)) (node (lf 129205167022243) (lf 6862999537914772619308) (lf 129205167022243) (lf 129205167022243)) (node (lf 103367511405016791359471638) (lf 1044912086343483404) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3178761)) (node (node (lf 14026940553) (lf 8412526029114077249560) (lf 14026940553) (lf 14026940553)) (node (lf 3691421721) (lf 8412553066105004310580) (lf 3691421721) (lf 3691421721)) (node (lf 1843413) (lf 8191327228716233981974) (lf 1843413) (lf 1843413)) (lf 3342667)) (node (node (lf 7896026205551489900678) (lf 7822230220953321111580) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 13356277897) (lf 9150566945342316298294) (lf 13356277897) (lf 13356277897)) (node (lf 125909249589412) (lf 8781695123058330501190) (lf 125909249589412) (lf 125909249589412)) (lf 3416479)) (node (node (lf 2214846487) (lf 116560312827956) (lf 2214846487) (lf 2214846487)) (node (lf 14966989007) (lf 9150639020528540401750) (lf 14966989007) (lf 14966989007)) (lf 62129856913489) (lf 14630871130)))) (node (node (node (node (lf 155659) (lf 1116987274648551468) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 117660227125306) (lf 11208532131) (lf 11208532131)) (node (lf 16174948559) (lf 675614713043927048) (lf 16174948559) (lf 16174948559)) (lf 1728691)) (node (node (lf 1269899) (lf 1117015862219309152) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 8043618180232095678508) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882073) (lf 8191029990041315360788) (lf 66526426882073) (lf 66526426882073)) (lf 3293463)) (node (node (lf 29139004497941) (lf 8043735262827291246616) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499295) (lf 8265105214304626065460) (lf 1499295) (lf 1499295)) (node (lf 1008928926708973774) (lf 8781587012478017601562) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3440987)) (node (node (lf 119307280507029) (lf 8264979100320919928860) (lf 119307280507029) (lf 119307280507029)) (node (lf 1044953874094915720) (lf 9150611983537613340730) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1108016365787725990) (lf 819738704393715736))) (node (node (node (lf 1204363) (lf 1116991672695062580) (lf 1204363) (lf 1204363)) (node (lf 125905692565667) (lf 119860995244116) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295916739) (lf 7231790286609372577804) (lf 14295916739) (lf 14295916739)) (lf 2023639)) (node (node (lf 253969) (lf 8264843990133075312664) (lf 253969) (lf 253969)) (node (lf 12282388627) (lf 8265105209906579554348) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043033) (lf 1071938082556870676) (lf 136903762043033) (lf 136903762043033)) (lf 3260711)) (node (node (lf 117110136316053) (lf 94568469331996) (lf 117110136316053) (lf 117110136316053)) (node (lf 55531042086981) (lf 9150639001836842729524) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 1071984262045827104) (lf 123710025179345) (lf 123710025179345)) (lf 3309929)) (node (node (lf 87421711769747) (lf 9150539909450900865052) (lf 87421711769747) (lf 87421711769747)) (node (lf 8634058124478226456714) (lf 9150666036628746534988) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16712081641) (lf 810733704162213916))) (node (node (node (lf 9463472261) (lf 1008918476045942860) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 136354072559706) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14295916693) (lf 7305604284502109274124) (lf 14295916693) (lf 14295916693)) (lf 210014640652382)) (node (node (lf 927828394321723526) (lf 6641602569237720039448) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12148048020) (lf 7527091336166825705524) (lf 12148048020) (lf 12148048020)) (node (lf 1558295504352788506) (lf 8560054944608236683286) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506491)) (node (node (lf 84023517546408279848181766) (lf 7527046286976412385308) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1468220762288046086) (lf 8855392018564662329398) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 15772442787) (lf 7969930296323065118788) (lf 15772442787) (lf 15772442787)) (lf 3506547)) (node (node (lf 18143888187405) (lf 102266124582956) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436465227) (lf 9150666041026793046100) (lf 5436465227) (lf 5436465227)) (lf 1071985919098699946) (lf 12080734260))) (node (node (node (lf 1368199) (lf 1008923973335646294) (lf 1368199) (lf 1368199)) (node (lf 8633913990596238000266) (lf 8043591158634331406380) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 122609976631495) (lf 8560027917512914272268) (lf 122609976631495) (lf 122609976631495)) (lf 3293449)) (node (node (lf 1812111379) (lf 7822239225953552613400) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058061565976) (lf 7822338320538517733428) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 1745053) (lf 765696601867157530) (lf 1745053) (lf 1745053)) (lf 3211601)) (node (node (lf 1677910037) (lf 8412526031313100505116) (lf 1677910037) (lf 1677910037)) (node (lf 15638143175) (lf 8634103147273783115830) (lf 15638143175) (lf 15638143175)) (node (lf 16040927431) (lf 8191327257303536304202) (lf 16040927431) (lf 16040927431)) (lf 3539325)) (node (node (lf 6375596055) (lf 125356405981236) (lf 6375596055) (lf 6375596055)) (node (lf 16040714443) (lf 8634103167064992415834) (lf 16040714443) (lf 16040714443)) (lf 16175194345) (lf 15301959780)))) (node (node (node (node (lf 548883) (lf 837768496066019380) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 128655343566906) (lf 11476983971) (lf 11476983971)) (node (lf 132506252353741) (lf 972852292208558088) (lf 132506252353741) (lf 132506252353741)) (lf 958549)) (node (node (lf 42333143932933) (lf 1080989264223535204) (lf 42333143932933) (lf 42333143932933)) (node (lf 1974417) (lf 7896125292435443646508) (lf 1974417) (lf 1974417)) (node (lf 66526963769369) (lf 7453178241490100633620) (lf 66526963769369) (lf 66526963769369)) (lf 3277083)) (node (node (lf 46732801187861) (lf 8043744270026546003992) (lf 46732801187861) (lf 46732801187861)) (node (lf 5033730115) (lf 9150548929844295155764) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926440472734) (lf 909834881834975264) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3318163)) (node (node (lf 972861642219094152) (lf 9150422815860589019164) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 58829040083011) (lf 8634031101774372962380) (lf 58829040083011) (lf 58829040083011)) (lf 1621361844068098148) (lf 954846693215076376))) (node (node (node (lf 1597587) (lf 918836587893719098) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 131955623329876) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430134419) (lf 7969660049559096819724) (lf 14430134419) (lf 14430134419)) (lf 8121147497)) (node (node (lf 647199) (lf 98966247473176) (lf 647199) (lf 647199)) (node (lf 1482805) (lf 9150548925446248644652) (lf 1482805) (lf 1482805)) (node (lf 136903762026649) (lf 8191246162823429537812) (lf 136903762026649) (lf 136903762026649)) (lf 3195179)) (node (node (lf 6641530511650192507012) (lf 112160655638556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 125907840311491) (lf 8264979114614571089974) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806339) (lf 8191291207615796346916) (lf 6778806339) (lf 6778806339)) (lf 3457387)) (node (node (lf 120409073868947) (lf 8265123215508996046876) (lf 120409073868947) (lf 120409073868947)) (node (lf 44535388921925) (lf 8634040113371674230868) (lf 44535388921925) (lf 44535388921925)) (lf 1630363545429098570) (lf 954848891969896476))) (node (node (node (lf 10000375941) (lf 1117004866834595916) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 136354475212896) (lf 58827831877675) (lf 58827831877675)) (node (lf 1761367) (lf 8781343810401557757964) (lf 1761367) (lf 1761367)) (lf 3187075)) (node (node (lf 5435957261) (lf 8043555118842196099096) (lf 5435957261) (lf 5435957261)) (node (lf 12282388647) (lf 8412535051706494795828) (lf 12282388647) (lf 12282388647)) (node (lf 122610245066907) (lf 7969885235038023893014) (lf 122610245066907) (lf 122610245066907)) (lf 3162439)) (node (node (lf 100615985504407) (lf 8264916049926136627228) (lf 100615985504407) (lf 100615985504407)) (node (lf 1630403) (lf 8412679167994082541622) (lf 1630403) (lf 1630403)) (node (lf 13134604255219359170628) (lf 7674755370644922777670) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3424633)) (node (node (lf 10478020867438799962124) (lf 119858310889516) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5302214727) (lf 8855419057754612645974) (lf 5302214727) (lf 5302214727)) (lf 7584210991) (lf 12483387450))) (node (node (node (lf 1188959098322862084) (lf 1053959969877868630) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 24741897609229) (lf 8855247897879028072492) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061571270) (lf 8560181039900245147660) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326221)) (node (node (lf 12013707411) (lf 9150404799263056248856) (lf 12013707411) (lf 12013707411)) (node (lf 1414163272303001626) (lf 8412634130898297126964) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 53332690034775) (lf 972862187813208090) (lf 53332690034775) (lf 53332690034775)) (lf 3375445)) (node (node (lf 1677910025) (lf 6863008536317934354460) (lf 1677910025) (lf 1677910025)) (node (lf 15638077637) (lf 9150666024534118629430) (lf 15638077637) (lf 15638077637)) (node (lf 15637995687) (lf 8781623070961850581072) (lf 15637995687) (lf 15637995687)) (lf 3441023)) (node (node (lf 1302679) (lf 102266795671606) (lf 1302679) (lf 1302679)) (node (lf 8781650092566125297862) (lf 8634103170363527299168) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 974947) (lf 16643981319)))) (node (node (node (node (lf 1138821) (lf 963869285364187188) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 117661435084876) (lf 15235113123) (lf 15235113123)) (node (lf 132506252353681) (lf 8191246156226359771144) (lf 132506252353681) (lf 132506252353681)) (lf 8121147479)) (node (node (lf 81000834017446539126980612) (lf 1117021359777448042) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 8633995055385167888428) (lf 3959857203) (lf 3959857203)) (node (lf 14564384981) (lf 8781343814799604269076) (lf 14564384981) (lf 14564384981)) (lf 3522845)) (node (node (lf 117108257235091) (lf 9150548914451132366872) (lf 117108257235091) (lf 117108257235091)) (node (lf 15235326147) (lf 8855419039062914973748) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018337) (lf 936859778536783904) (lf 53332690018337) (lf 53332690018337)) (lf 3490145)) (node (node (lf 118757524668552) (lf 8633995046589074866204) (lf 118757524668552) (lf 118757524668552)) (node (lf 99740291233317385855918090) (lf 9150548943038434689100) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16712016101) (lf 1026904287253135384))) (node (node (node (lf 872488965) (lf 1026922978950807610) (lf 872488965) (lf 872488965)) (node (lf 1026915284114751620) (lf 125358687682646) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1744981) (lf 7231799293808627335180) (lf 1744981) (lf 1744981)) (lf 136905708339416)) (node (node (lf 1187975) (lf 116558433779736) (lf 1187975) (lf 1187975)) (node (lf 4094074901) (lf 9150566939844758159404) (lf 4094074901) (lf 4094074901)) (node (lf 16711884953) (lf 8191327227616722354196) (lf 16711884953) (lf 16711884953)) (lf 3424565)) (node (node (lf 7822230220957683957892) (lf 123155772080156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15369674949) (lf 8412634131997808754742) (lf 15369674949) (lf 15369674949)) (node (lf 1876195) (lf 7674737340853250474026) (lf 1876195) (lf 1876195)) (lf 3375473)) (node (node (lf 8043618172539877081226) (lf 9150593952646429409308) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1495239061920104516) (lf 9150566961834990714964) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 131407411962059) (lf 1026906486276390940))) (node (node (node (lf 13221666949) (lf 1008922873824018516) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 131957099724906) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 47834326425623) (lf 891789696731185164) (lf 47834326425623) (lf 47834326425623)) (lf 3318163)) (node (node (lf 9731940489) (lf 9150359763266782461976) (lf 9731940489) (lf 9731940489)) (node (lf 16577388711) (lf 7527109350565335220276) (lf 16577388711) (lf 16577388711)) (node (lf 1843419) (lf 8191264178321450680342) (lf 1843419) (lf 1843419)) (lf 3293511)) (node (node (lf 118209782210711) (lf 9150359765465805717532) (lf 118209782210711) (lf 118209782210711)) (node (lf 14430036163) (lf 8265123229802647207990) (lf 14430036163) (lf 14430036163)) (node (lf 128108474179749) (lf 8560226107782356140102) (lf 128108474179749) (lf 128108474179749)) (lf 3187075)) (node (node (lf 10537361549) (lf 136350985551916) (lf 10537361549) (lf 10537361549)) (node (lf 7449731143) (lf 8855446079352376918102) (lf 7449731143) (lf 7449731143)) (lf 16175194319) (lf 14228217940))) (node (node (node (lf 10268844169) (lf 1117010364661170262) (lf 10268844169) (lf 10268844169)) (node (lf 11068316684945203691532) (lf 7822239236948668891180) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 9076798002144061472918) (lf 7969930265536739541004) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260687)) (node (node (lf 14161207443) (lf 8264979098121896673304) (lf 14161207443) (lf 14161207443)) (node (lf 4094124085) (lf 7896161325630509187124) (lf 4094124085) (lf 4094124085)) (node (lf 6510338127) (lf 7305676349792728727578) (lf 6510338127) (lf 6510338127)) (lf 3490133)) (node (node (lf 2214797333) (lf 8043600157037493141532) (lf 2214797333) (lf 2214797333)) (node (lf 15637979273) (lf 7896161328929044070458) (lf 15637979273) (lf 15637979273)) (node (lf 16577847495) (lf 8781650096957661364312) (lf 16577847495) (lf 16577847495)) (lf 702645113813434392)) (node (node (lf 53328528777241) (lf 119858981978166) (lf 53328528777241) (lf 53328528777241)) (node (lf 62128917192721) (lf 9150639028225121796196) (lf 62128917192721) (lf 62128917192721)) (lf 811059) (lf 810742500255236140))))) (node (node (node (node (node (lf 155653) (lf 981879286095626284) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 136351656640566) (lf 2617548835) (lf 2617548835)) (node (lf 14027448525) (lf 5534689829625983565832) (lf 14027448525) (lf 14027448525)) (lf 2023603)) (node (node (lf 352267) (lf 1117012563684425818) (lf 352267) (lf 352267)) (node (lf 95119165653132) (lf 9150404810258172526636) (lf 95119165653132) (lf 95119165653132)) (node (lf 48934106603545) (lf 8781623033578455236620) (lf 48934106603545) (lf 48934106603545)) (lf 3211543)) (node (node (lf 29139004465171) (lf 8633995044390051610648) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094009373) (lf 8855392017465150701620) (lf 4094009373) (lf 4094009373)) (node (lf 123710025162959) (lf 7453376403172240179226) (lf 123710025162959) (lf 123710025162959)) (lf 3342681)) (node (node (lf 5972959257) (lf 7527109337371195686940) (lf 5972959257) (lf 5972959257)) (node (lf 1044953874766020804) (lf 9150548933142830039098) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 1108016365787955366) (lf 810731504870522904))) (node (node (node (lf 1204359) (lf 1053941277911760948) (lf 1204359) (lf 1204359)) (node (lf 10773132750418740527108) (lf 131955086458956) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5704933443) (lf 6051198665889813790732) (lf 5704933443) (lf 5704933443)) (lf 2040055)) (node (node (lf 7527046280383705464964) (lf 6715317487938654404632) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 8855392013067104190508) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509721) (lf 936830091722489876) (lf 123709622509721) (lf 123709622509721)) (lf 3260709)) (node (node (lf 117108525703317) (lf 9150611964845915668504) (lf 117108525703317) (lf 117108525703317)) (node (lf 15235375299) (lf 8634103146174271488052) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457250336) (lf 1071971067906097184) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457381)) (node (node (lf 50031738740763) (lf 8265096193911231774748) (lf 50031738740763) (lf 50031738740763)) (node (lf 129207314768067) (lf 8634103159368411021388) (lf 129207314768067) (lf 129207314768067)) (lf 136905372803301) (lf 10470121500))) (node (node (node (lf 4630618117) (lf 963882479772155980) (lf 4630618117) (lf 4630618117)) (node (lf 1324083581831888902) (lf 125358956118106) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 102762974708232082422267924) (lf 6051225687487578062860) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 958525)) (node (node (lf 1302663) (lf 128653061865496) (lf 1302663) (lf 1302663)) (node (lf 12148162724) (lf 9150611975841031946284) (lf 12148162724) (lf 12148162724)) (node (lf 1558297154224275530) (lf 1044917583901622294) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227961)) (node (node (lf 84022336846697872777953286) (lf 6641602571436743295004) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1630279) (lf 8265096208204882935862) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 7674737355146901635140) (lf 1859779) (lf 1859779)) (lf 3359091)) (node (node (lf 15944730714125) (lf 9150666010240467468316) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758980293) (lf 8634103163766457532500) (lf 13758980293) (lf 13758980293)) (lf 130857656139946) (lf 11543863340))) (node (node (node (lf 581639) (lf 1117009264881107028) (lf 581639) (lf 581639)) (node (lf 837764100167843978) (lf 7527082324569524437036) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 122610110882003) (lf 1071933684510359564) (lf 122610110882003) (lf 122610110882003)) (lf 3211529)) (node (node (lf 1712273) (lf 8633886957998994522136) (lf 1712273) (lf 1712273)) (node (lf 8120623157) (lf 8633913994989921583156) (lf 8120623157) (lf 8120623157)) (node (lf 1843405) (lf 8560262110191096102934) (lf 1843405) (lf 1843405)) (lf 3457357)) (node (node (lf 7896026205551422750854) (lf 7896017197248293535772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14564335815) (lf 8412724203990356328502) (lf 14564335815) (lf 14564335815)) (node (lf 127558718357668) (lf 8191291228506517274698) (lf 127558718357668) (lf 127558718357668)) (lf 3441021)) (node (node (lf 6375612447) (lf 117659824472116) (lf 6375612447) (lf 6375612447)) (node (lf 16040730831) (lf 9150666042126304673878) (lf 16040730831) (lf 16040730831)) (lf 1657386792662138960) (lf 15033491552)))) (node (node (node (node (lf 286731) (lf 1116987274916986924) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 119859250413626) (lf 11476967587) (lf 11476967587)) (node (lf 15101206733) (lf 7969669054559328321544) (lf 15101206733) (lf 15101206733)) (lf 135255098540210)) (node (node (lf 1400971) (lf 1053967666459263076) (lf 1400971) (lf 1400971)) (node (lf 1417361) (lf 8633913990591875072044) (lf 1417361) (lf 1417361)) (node (lf 66526963769429) (lf 6051225691885624573972) (lf 66526963769429) (lf 66526963769429)) (lf 3326231)) (node (node (lf 46731190542357) (lf 8265096191712208519192) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550856863) (lf 8412679166894570913844) (lf 12550856863) (lf 12550856863)) (node (lf 8265145767599913156766) (lf 8191327230915257237530) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3473755)) (node (node (lf 119307280507017) (lf 8412553052910864777244) (lf 119307280507017) (lf 119307280507017)) (node (lf 1044953874766020744) (lf 9150639005135377612858) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 1108016365385072806) (lf 837753102903230488))) (node (node (node (lf 1335435) (lf 1116991672963498036) (lf 1335435) (lf 1335435)) (node (lf 125906229436579) (lf 123159530176596) (lf 125906229436579) (lf 125906229436579)) (node (lf 14295916691) (lf 7305577262904345001996) (lf 14295916691) (lf 14295916691)) (lf 2023607)) (node (node (lf 385041) (lf 8412417942723020161048) (lf 385041) (lf 385041)) (node (lf 12550824099) (lf 8412679162496524402732) (lf 12550824099) (lf 12550824099)) (node (lf 15101272277) (lf 7453250299084138692628) (lf 15101272277) (lf 15101272277)) (lf 3309863)) (node (node (lf 99516339626117) (lf 98966515908636) (lf 99516339626117) (lf 99516339626117)) (node (lf 13758931139) (lf 9150666023434607001652) (lf 13758931139) (lf 13758931139)) (node (lf 123709958062288) (lf 7453250307880231714852) (lf 123709958062288) (lf 123709958062288)) (lf 3359083)) (node (node (lf 102815008792731) (lf 8265105201110486532124) (lf 102815008792731) (lf 102815008792731)) (node (lf 8634058123378647646346) (lf 8043744303011894837332) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1925227) (lf 819740903416971292))) (node (node (node (lf 10000343173) (lf 1026932874555457612) (lf 10000343173) (lf 10000343173)) (node (lf 12282290339) (lf 125359358771296) (lf 12282290339) (lf 12282290339)) (node (lf 117112149942421) (lf 7453178237092054122508) (lf 117112149942421) (lf 117112149942421)) (lf 25636552814)) (node (node (lf 1187857) (lf 6862963498122637312024) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 7822239241346715402292) (lf 1499191) (lf 1499191)) (node (lf 14967070875) (lf 7453367393773962166294) (lf 14967070875) (lf 14967070875)) (lf 3522875)) (node (node (lf 84023517546408279781031942) (lf 7822194192156302082076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1468220762757849094) (lf 9150539923744552026166) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1876069) (lf 8781587035567761784900) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 33537319477269) (lf 112161729380396) (lf 33537319477269) (lf 33537319477269)) (node (lf 5436465223) (lf 8265123247394833252438) (lf 5436465223) (lf 5436465223)) (lf 1957999) (lf 12214919222))) (node (node (node (lf 1630343) (lf 1008923970718318603) (lf 1630343) (lf 1630343)) (node (lf 1053944578863022218) (lf 8264952087519248678956) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 122609976631447) (lf 7305676342096147333132) (lf 122609976631447) (lf 122609976631447)) (lf 3326217)) (node (node (lf 1812127763) (lf 7896026202248525037592) (lf 1812127763) (lf 1812127763)) (node (lf 171531867439128) (lf 7896125296833490157620) (lf 171531867439128) (lf 171531867439128)) (node (lf 1679517) (lf 882790193923620890) (lf 1679517) (lf 1679517)) (lf 3244369)) (node (node (lf 18143619768329) (lf 8633886960198017777692) (lf 18143619768329) (lf 18143619768329)) (node (lf 14564253833) (lf 9150611981338590085174) (lf 14564253833) (lf 14564253833)) (node (lf 16040927399) (lf 8560262138778398425162) (lf 16040927399) (lf 16040927399)) (lf 3359103)) (node (node (lf 10671579287) (lf 128654940913716) (lf 10671579287) (lf 10671579287)) (node (lf 14966972615) (lf 9150612001129799385178) (lf 14966972615) (lf 14966972615)) (lf 16175194321) (lf 15704612970)))) (node (node (node (node (lf 548899) (lf 918833289358835764) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 131953878499386) (lf 12013854883) (lf 12013854883)) (node (lf 16175079633) (lf 999873890375434248) (lf 16175079633) (lf 16175079633)) (lf 958517)) (node (node (lf 42334217674757) (lf 1117018061242564708) (lf 42334217674757) (lf 42334217674757)) (node (lf 16107536528) (lf 8043699245025388494892) (lf 16107536528) (lf 16107536528)) (node (lf 12691792317210438565912) (lf 7674539170375017906196) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3326235)) (node (node (lf 83417800140907063963435012) (lf 8265105198911463276568) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 5033746499) (lf 8265123228703135580212) (lf 5033746499) (lf 5033746499)) (node (lf 1004422578034032798) (lf 936856480001851424) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375457)) (node (node (lf 118757524684948) (lf 7822338307344378200092) (lf 118757524684948) (lf 118757524684948)) (node (lf 58829979623499) (lf 9150539935839179931724) (lf 58829979623499) (lf 58829979623499)) (lf 197919610052708) (lf 963853892201398296))) (node (node (node (lf 1597603) (lf 954865384912748602) (lf 1597603) (lf 1597603)) (node (lf 125906229436549) (lf 136353669906516) (lf 125906229436549) (lf 125906229436549)) (node (lf 14698569923) (lf 8191020978444014092300) (lf 14698569923) (lf 14698569923)) (lf 8121147481)) (node (node (lf 647215) (lf 100065759117336) (lf 647215) (lf 647215)) (node (lf 3557187605) (lf 8265123224305089069100) (lf 3557187605) (lf 3557187605)) (node (lf 16711950553) (lf 7674755343157132083220) (lf 16711950553) (lf 16711950553)) (lf 3244331)) (node (node (lf 7822122132367603810436) (lf 116558702215196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 125908377182403) (lf 8412553067204515938358) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806307) (lf 8560262117887677497380) (lf 6778806307) (lf 6778806307)) (lf 3506539)) (node (node (lf 6862900449933387776138) (lf 8634058096983858167836) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 44535388921869) (lf 8855401042256591503444) (lf 44535388921869) (lf 44535388921869)) (lf 1630363545429098538) (lf 954848892238331932))) (node (node (node (lf 11074117765) (lf 963886877550231636) (lf 11074117765) (lf 11074117765)) (node (lf 58827831894059) (lf 128658162139236) (lf 58827831894059) (lf 58827831894059)) (node (lf 52232775721031) (lf 738667307118886924) (lf 52232775721031) (lf 52232775721031)) (lf 3195139)) (node (node (lf 2214731785) (lf 8264916047727113371672) (lf 2214731785) (lf 2214731785)) (node (lf 12282388631) (lf 8633895980591412068404) (lf 12282388631) (lf 12282388631)) (node (lf 122610245001371) (lf 8560181045397803286550) (lf 122610245001371) (lf 122610245001371)) (lf 3211591)) (node (node (lf 118208171548823) (lf 8412490002516081475612) (lf 118208171548823) (lf 118208171548823)) (node (lf 14430101703) (lf 8634040096878999814198) (lf 14430101703) (lf 14430101703)) (node (lf 13134604255219359170596) (lf 8191264204709729747014) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3449251)) (node (node (lf 10478020865789331144716) (lf 123156845821996) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 6375989323) (lf 9150566962934502342742) (lf 6375989323) (lf 6375989323)) (lf 13503521126143666798638) (lf 13691314252))) (node (node (node (lf 1188963496369373188) (lf 1080981567642140758) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 33538124898317) (lf 9150395803058917769260) (lf 33538124898317) (lf 33538124898317)) (node (lf 8191327264458147414166) (lf 8781541968785162420236) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162383)) (node (node (lf 14161191059) (lf 7527109335172172431384) (lf 14161191059) (lf 14161191059)) (node (lf 12550824107) (lf 8633995059783214399540) (lf 12550824107) (lf 12550824107)) (node (lf 6510338139) (lf 1044919782924877850) (lf 6510338139) (lf 6510338139)) (lf 3391829)) (node (node (lf 48929945346057) (lf 7527091322972686172188) (lf 48929945346057) (lf 48929945346057)) (node (lf 14027366537) (lf 8633995063081749282874) (lf 14027366537) (lf 14027366537)) (node (lf 16040878279) (lf 8781650092559614853200) (lf 16040878279) (lf 16040878279)) (lf 3473791)) (node (node (lf 14966579351) (lf 112162400469046) (lf 14966579351) (lf 14966579351)) (node (lf 1712209) (lf 9150612004428334268512) (lf 1712209) (lf 1712209)) (lf 974931) (lf 16644104312)))) (node (node (node (node (lf 1204357) (lf 963869285632622644) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 119860458373196) (lf 1351717) (lf 1351717)) (node (lf 8855446076609906966672) (lf 8191327221019652587528) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8121147447)) (node (node (lf 81000834017453136398098442) (lf 1117024658312331376) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3959873587) (lf 9150503889449974857772) (lf 3959873587) (lf 3959873587)) (node (lf 136903762043093) (lf 738671705165398036) (lf 136903762043093) (lf 136903762043093)) (lf 3178785)) (node (node (lf 99516339626131) (lf 8265123213309972791320) (lf 99516339626131) (lf 99516339626131)) (node (lf 13624729795) (lf 9150566944242804670516) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 999910174259494944) (lf 53332689952801) (lf 53332689952801)) (lf 3514795)) (node (node (lf 1269787) (lf 8855355975473992138780) (lf 1269787) (lf 1269787)) (node (lf 99740291233317385788735498) (lf 8265123241897275113548) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1908965) (lf 1053925885017407512))) (node (node (node (lf 1409359877) (lf 1053944576715079738) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682161262724) (lf 128657222615126) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734814781461) (lf 7453160222693544607756) (lf 46734814781461) (lf 46734814781461)) (lf 16712122600)) (node (node (lf 1302673) (lf 117657945423896) (lf 1302673) (lf 1302673)) (node (lf 3557072917) (lf 8412724198492798189612) (lf 3557072917) (lf 3557072917)) (node (lf 9150593986187843240088) (lf 8559982887014198624278) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3473717)) (node (node (lf 7822230220957885309060) (lf 125354795368476) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 14295801989) (lf 8633995060882726027318) (lf 14295801989) (lf 14295801989)) (node (lf 15772459235) (lf 7969885246033140170794) (lf 15772459235) (lf 15772459235)) (lf 3408241)) (node (node (lf 1286173) (lf 8634103132980131954716) (lf 1286173) (lf 1286173)) (node (lf 1495239061920104460) (lf 8412724220483030745172) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 131407411962027) (lf 1053928084040663068))) (node (node (node (lf 13221798021) (lf 1008922874092453972) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 136355146301546) (lf 102815948431523) (lf 102815948431523)) (node (lf 52232641372183) (lf 909804095509102604) (lf 52232641372183) (lf 52232641372183)) (lf 3350935)) (node (node (lf 1187981) (lf 7527082313574408159256) (lf 1187981) (lf 1187981)) (node (lf 16577388695) (lf 7822257255745224917044) (lf 16577388695) (lf 16577388695)) (node (lf 1794261) (lf 8560199059796312801302) (lf 1794261) (lf 1794261)) (lf 3342663)) (node (node (lf 6715326495144419672198) (lf 6715425576528734748700) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 14027382981) (lf 8412697182392592056374) (lf 14027382981) (lf 14027382981)) (node (lf 127558718603460) (lf 8781587036667273412678) (lf 127558718603460) (lf 127558718603460)) (lf 3219847)) (node (node (lf 86321998758028) (lf 100067638165556) (lf 86321998758028) (lf 86321998758028)) (node (lf 7449862223) (lf 9150593984532266614870) (lf 7449862223) (lf 7449862223)) (lf 16040943823) (lf 14362402902))) (node (node (node (lf 684626317392527492) (lf 1008926172358901850) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1351112876580175884) (lf 8264961094718503436332) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 9076798001593970114710) (lf 8191291194421656813580) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293455)) (node (node (lf 12013756563) (lf 9150422813661565763608) (lf 12013756563) (lf 12013756563)) (node (lf 4094124077) (lf 8043735278220454035508) (lf 4094124077) (lf 4094124077)) (node (lf 6510338079) (lf 7453250302382673575962) (lf 6510338079) (lf 6510338079)) (lf 3359063)) (node (node (lf 1677893641) (lf 8264961085922410414108) (lf 1677893641) (lf 1677893641)) (node (lf 15638143185) (lf 8265096210403906191418) (lf 15638143185) (lf 15638143185)) (node (lf 16577847463) (lf 8781695132953935151192) (lf 16577847463) (lf 16577847463)) (lf 702645114081869848)) (node (node (lf 10625473221738958618640) (lf 123157516910646) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12396716473473078771788) (lf 9150666049822886068324) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 679987) (lf 837764098019508268))))) (node (node (node (node (node (lf 286725) (lf 1008900883859898412) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 112162668904506) (lf 2885984291) (lf 2885984291)) (node (lf 132505178595533) (lf 666607513789169672) (lf 132505178595533) (lf 132505178595533)) (lf 1859795)) (node (node (lf 614411) (lf 1053965467167572064) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 7527109346167288709164) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 8781695091172493295628) (lf 66526963769431) (lf 66526963769431)) (lf 3227927)) (node (node (lf 46731190509587) (lf 9150503878454858579992) (lf 46731190509587) (lf 46731190509587)) (node (lf 1532087) (lf 9150539922645040398388) (lf 1532087) (lf 1532087)) (node (lf 123710025162911) (lf 8560181047596826542106) (lf 123710025162911) (lf 123710025162911)) (lf 3359067)) (node (node (lf 5972893705) (lf 7822257242551085383708) (lf 5972893705) (lf 5972893705)) (node (lf 972891882010476680) (lf 9150566947541339553850) (lf 972891882010476680) (lf 972891882010476680)) (lf 1071984269831225510) (lf 810731505138958360))) (node (node (node (lf 1335431) (lf 1053941278180196404) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 136353133035596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6107619411) (lf 6124985642184786214924) (lf 6107619411) (lf 6107619411)) (lf 16712130775)) (node (node (lf 7527046286980976582794) (lf 6862891440528599253016) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550856883) (lf 9150539918246993887276) (lf 12550856883) (lf 12550856883)) (node (lf 16711885015) (lf 972858889278324756) (lf 16711885015) (lf 16711885015)) (lf 3162407)) (node (node (lf 99516071190661) (lf 9150638986443679940632) (lf 99516071190661) (lf 99516071190661)) (node (lf 8338874188302428700867) (lf 9150611980239078457396) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401054597152) (lf 999917870841004064) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3506533)) (node (node (lf 50031738707987) (lf 8412670146501176623132) (lf 50031738707987) (lf 50031738707987)) (node (lf 8043708269824413548682) (lf 9150611993433217990732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175145189) (lf 774704907143184412))) (node (node (node (lf 4630683653) (lf 981896878281670732) (lf 4630683653) (lf 4630683653)) (node (lf 1324087979878400006) (lf 128657491050586) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 12544308434414017740820) (lf 6272586616372495335436) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 25502318652)) (node (node (lf 1695879) (lf 131951596797976) (lf 1695879) (lf 1695879)) (node (lf 12148162708) (lf 9150638997438796218412) (lf 12148162708) (lf 12148162708)) (node (lf 1558297154224275482) (lf 8191093041535610290198) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359035)) (node (node (lf 84023517438318590189256710) (lf 6715389547731715719196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12027664488512300269574) (lf 8412670160794827784246) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1859747) (lf 8781541999571487998020) (lf 1859747) (lf 1859747)) (lf 3391859)) (node (node (lf 33537051025429) (lf 98967589650476) (lf 33537051025429) (lf 33537051025429)) (node (lf 936861435992506508) (lf 9150611997831264501844) (lf 936861435992506508) (lf 936861435992506508)) (lf 130857655943338) (lf 12080021511))) (node (node (node (lf 1122439) (lf 1117009265149542484) (lf 1122439) (lf 1122439)) (node (lf 1053936882281627786) (lf 7822230229749414133804) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311441748119) (lf 7969732107153134878732) (lf 119311441748119) (lf 119311441748119)) (lf 3227913)) (node (node (lf 1204243) (lf 8855247886883911794712) (lf 1204243) (lf 1204243)) (node (lf 8120623129) (lf 8855274923874838855732) (lf 8120623129) (lf 8120623129)) (node (lf 1843357) (lf 8781695096670051434518) (lf 1843357) (lf 1843357)) (lf 3490125)) (node (node (lf 1253401) (lf 8043591149838238384156) (lf 1253401) (lf 1253401)) (node (lf 15638077639) (lf 8634085132875273601078) (lf 15638077639) (lf 15638077639)) (node (lf 15638225095) (lf 8560226109981379395658) (lf 15638225095) (lf 15638225095)) (lf 3473789)) (node (node (lf 2080595991) (lf 119858847760436) (lf 2080595991) (lf 2080595991)) (node (lf 13893198023) (lf 8634085152666482901082) (lf 13893198023) (lf 13893198023)) (lf 202317723713640) (lf 15033524320)))) (node (node (node (node (lf 548875) (lf 819754097288069172) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 123157785346106) (lf 12013838499) (lf 12013838499)) (node (lf 16174948557) (lf 8191029983444245594120) (lf 16174948557) (lf 16174948557)) (lf 991349)) (node (node (lf 1663115) (lf 1080989262411497479) (lf 1663115) (lf 1663115)) (node (lf 1974445) (lf 9150422824656682041388) (lf 1974445) (lf 1974445)) (node (lf 53332287332377) (lf 6272586620770541846548) (lf 53332287332377) (lf 53332287332377)) (lf 3195163)) (node (node (lf 46732801155093) (lf 8412670144302153367576) (lf 46732801155093) (lf 46732801155093)) (node (lf 12483739806) (lf 8634040095779488186420) (lf 12483739806) (lf 12483739806)) (node (lf 1008928926708973726) (lf 8560262112390119358490) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3490139)) (node (node (lf 119307280490633) (lf 8633913981795782049820) (lf 119307280490633) (lf 119307280490633)) (node (lf 1044953874766004360) (lf 9150666026733141884986) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 1908841) (lf 918817896196046872))) (node (node (node (lf 1597579) (lf 954863185889493046) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 125358553464916) (lf 99517413499013) (lf 99517413499013)) (node (lf 14698602707) (lf 7453151215494289850380) (lf 14698602707) (lf 14698602707)) (lf 16577650871)) (node (node (lf 647185) (lf 9150287705672744402968) (lf 647185) (lf 647185)) (node (lf 12550824083) (lf 8634040091381441675308) (lf 12550824083) (lf 12550824083)) (node (lf 16711885013) (lf 7453367392674450538516) (lf 16711885013) (lf 16711885013)) (lf 3326247)) (node (node (lf 117110136348821) (lf 100066027552796) (lf 117110136348821) (lf 117110136348821)) (node (lf 14295802051) (lf 7822257256844736544822) (lf 14295802051) (lf 14295802051)) (node (lf 1859683) (lf 8191237164420267802660) (lf 1859683) (lf 1859683)) (lf 3391851)) (node (node (lf 102814874558611) (lf 8634040082585348653084) (lf 102814874558611) (lf 102814874558611)) (node (lf 8634058124478159274122) (lf 8265105231896812109908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 61030076801099) (lf 837755301926486044))) (node (node (node (lf 11074084997) (lf 1053954472319729740) (lf 11074084997) (lf 11074084997)) (node (lf 100066766635142) (lf 128657893703776) (lf 100066766635142) (lf 100066766635142)) (node (lf 14295802005) (lf 7674539165976971395084) (lf 14295802005) (lf 14295802005)) (lf 25636552798)) (node (node (lf 1140957193) (lf 7527046284777389129752) (lf 1140957193) (lf 1140957193)) (node (lf 3691405335) (lf 7896026217641687826484) (lf 3691405335) (lf 3691405335)) (node (lf 14698504347) (lf 7674728322658879438870) (lf 14698504347) (lf 14698504347)) (lf 3350935)) (node (node (lf 100615582834835) (lf 7895981168451274506268) (lf 100615582834835) (lf 100615582834835)) (node (lf 12027664488512300269574) (lf 8043744286519220420662) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731139264581) (lf 8781623064364780814404) (lf 57731139264581) (lf 57731139264581)) (lf 3375481)) (node (node (lf 33537050976269) (lf 116559775957036) (lf 33537050976269) (lf 33537050976269)) (node (lf 6376005711) (lf 8412697199984778100822) (lf 6376005711) (lf 6376005711)) (lf 7584211051) (lf 12214951990))) (node (node (node (lf 9739988966106397196292) (lf 1008923973604081750) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 8412526040109193527340) (lf 1417261) (lf 1417261)) (node (lf 122609976533143) (lf 7453250294686092181516) (lf 122609976533143) (lf 122609976533143)) (lf 3195149)) (node (node (lf 10134659219) (lf 8264961083723387158552) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 8043699249423435006004) (lf 1531963) (lf 1531963)) (node (lf 1008926177527169180) (lf 891797393312579610) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3260753)) (node (node (lf 2214797335) (lf 8855247889082935050268) (lf 2214797335) (lf 2214797335)) (node (lf 15637995657) (lf 8855491097756464660534) (lf 15637995657) (lf 15637995657)) (node (lf 16577798343) (lf 8560289160376162697290) (lf 16577798343) (lf 16577798343)) (lf 3383707)) (node (node (lf 1302683) (lf 131953475846196) (lf 1302683) (lf 1302683)) (node (lf 16040714439) (lf 9150639022727563657306) (lf 16040714439) (lf 16040714439)) (lf 16175145169) (lf 16107233392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954862086109429812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 136351925076026) (lf 15235080355) (lf 15235080355)) (node (lf 15101206673) (lf 1044909887320227848) (lf 15101206673) (lf 15101206673)) (lf 2023543)) (node (node (lf 42334217805837) (lf 1080992562758418538) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 8265060173910305767468) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495457816) (lf 7969687075554907602964) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3440925)) (node (node (lf 86321931657363) (lf 8412679151501408124952) (lf 86321931657363) (lf 86321931657363)) (node (lf 13624713411) (lf 8412697181293080428596) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1071964470836232224) (lf 1843297) (lf 1843297)) (lf 3408225)) (node (node (lf 972861642219094152) (lf 7896125283639350624284) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 99739700883462732043010058) (lf 8043744298613848326220) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 197920146980969) (lf 981868290979348504))) (node (node (node (lf 7158066364012550996100) (lf 981886982677020730) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 119861129461846) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14698569875) (lf 8559955859918876213260) (lf 14698569875) (lf 14698569875)) (lf 8121032793)) (node (node (lf 81605370723245044590002182) (lf 102264782405656) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 33538661834789) (lf 8412697176895033917484) (lf 33538661834789) (lf 33538661834789)) (node (lf 15101272217) (lf 8191264177221939052564) (lf 15101272217) (lf 15101272217)) (lf 3457325)) (node (node (lf 7822230220957885309074) (lf 117658213859356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 15369609413) (lf 7822338321638029361206) (lf 15369609413) (lf 15369609413)) (node (lf 7181459523) (lf 8191327237512327004198) (lf 7181459523) (lf 7181459523)) (lf 3285391)) (node (node (lf 8043492070650799079562) (lf 9150566931048665137180) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 42336231399437) (lf 9150548947436481200212) (lf 42336231399437) (lf 42336231399437)) (lf 1630363545428901930) (lf 981870490002604060))) (node (node (node (lf 13221601413) (lf 963886877818667092) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 131956697071716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232775720983) (lf 765688905285763084) (lf 52232775720983) (lf 52232775720983)) (lf 3252619)) (node (node (lf 5435957257) (lf 8633850929201975492632) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 8855256909476329340980) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 7674755344256643710998) (lf 120410684874907) (lf 120410684874907)) (lf 3227975)) (node (node (lf 118209782161559) (lf 8633850931400998748188) (lf 118209782161559) (lf 118209782161559)) (node (lf 1695943) (lf 8855401025763917086774) (lf 1695943) (lf 1695943)) (node (lf 13134604253569890156580) (lf 8560199086184591867974) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473785)) (node (node (lf 10478020867438799912972) (lf 125355869110316) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 7449731147) (lf 8412724221582542372950) (lf 7449731147) (lf 7449731147)) (lf 16175194347) (lf 13691347020))) (node (node (node (lf 1188963496839159814) (lf 1117010363385823239) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 33538124849165) (lf 6863008545114027376684) (lf 33538124849165) (lf 33538124849165)) (node (lf 9076798002144061571222) (lf 8191264172823892541452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211535)) (node (node (lf 10403111059) (lf 7822257240352062128152) (lf 10403111059) (lf 10403111059)) (node (lf 12550758555) (lf 8855355988668131672116) (lf 12550758555) (lf 12550758555)) (node (lf 53332690034719) (lf 6272631660065350516762) (lf 53332690034719) (lf 53332690034719)) (lf 3424597)) (node (node (lf 5972893719) (lf 7822239228152575868956) (lf 5972893719) (lf 5972893719)) (node (lf 15638143173) (lf 8855355991966666555450) (lf 15638143173) (lf 15638143173)) (node (lf 16040878247) (lf 8781695128555888640080) (lf 16040878247) (lf 16040878247)) (lf 3506559)) (node (node (lf 1826975) (lf 116560447045686) (lf 1826975) (lf 1826975)) (node (lf 62128917192783) (lf 9150639026026098540640) (lf 62128917192783) (lf 62128917192783)) (lf 974899) (lf 16643981323)))) (node (node (node (node (lf 1335429) (lf 981883684142137396) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 123158993305676) (lf 55528894275619) (lf 55528894275619)) (node (lf 1728595) (lf 5534689831825006821388) (lf 1728595) (lf 1728595)) (lf 974935)) (node (node (lf 95118293049477) (lf 85772107743256) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 8265096202707324796972) (lf 12282405043) (lf 12282405043)) (node (lf 119311441764505) (lf 765693303332274196) (lf 119311441764505) (lf 119311441764505)) (lf 3244321)) (node (node (lf 117110136283283) (lf 8412697165899917639704) (lf 117110136283283) (lf 117110136283283)) (node (lf 14161600707) (lf 8412724202890844700724) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 1044946171204288544) (lf 53332287299617) (lf 53332287299617)) (lf 3375461)) (node (node (lf 32437673631771) (lf 9150503880653881835548) (lf 32437673631771) (lf 32437673631771)) (node (lf 120410282221763) (lf 9150566957436944203852) (lf 120410282221763) (lf 120410282221763)) (lf 16712081641) (lf 1116976279532273688))) (node (node (node (lf 2483101701) (lf 1080966174479351866) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 131955757547606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933972254741) (lf 7674521151578461880332) (lf 48933972254741) (lf 48933972254741)) (lf 16712122584)) (node (node (lf 1695889) (lf 119856968712216) (lf 1695889) (lf 1695889)) (node (lf 33538661720085) (lf 8634085127377715462188) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 936831191234117654) (lf 1794139) (lf 1794139)) (lf 3522869)) (node (node (lf 1237015) (lf 128653330300956) (lf 1237015) (lf 1237015)) (node (lf 15369543813) (lf 9150503894947532996662) (lf 15369543813) (lf 15369543813)) (node (lf 15369789635) (lf 7969903260431649685546) (lf 15369789635) (lf 15369789635)) (lf 3441009)) (node (node (lf 18143888236565) (lf 8855464061865049227292) (lf 18143888236565) (lf 18143888236565)) (node (lf 1495237412451287052) (lf 8634085149367948017748) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 131407411765419) (lf 1080949681804935196))) (node (node (node (lf 73735) (lf 1026937272601968724) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 136355548954736) (lf 129204227498147) (lf 129204227498147)) (node (lf 103367511432038939215151174) (lf 936825693675978764) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3482023)) (node (node (lf 14026940557) (lf 7822230218754297856024) (lf 14026940557) (lf 14026940557)) (node (lf 135801968320663) (lf 7896044232040197341236) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794253) (lf 7969930271034297679894) (lf 1794253) (lf 1794253)) (lf 3162443)) (node (node (lf 7895918115861830975622) (lf 6862999529118679597084) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14564253893) (lf 8634058111277509328950) (lf 14564253893) (lf 14564253893)) (node (lf 127558718603428) (lf 8191327255104513048646) (lf 127558718603428) (lf 127558718603428)) (lf 3375485)) (node (node (lf 1302559) (lf 102266661453876) (lf 1302559) (lf 1302559)) (node (lf 14027448523) (lf 8634103164865969160278) (lf 14027448523) (lf 14027448523)) (lf 131957436268750) (lf 14362435670))) (node (node (node (lf 1138699) (lf 1008926172627337306) (lf 1138699) (lf 1138699)) (node (lf 11611234469) (lf 8412535047308448284716) (lf 11611234469) (lf 11611234469)) (node (lf 1777753) (lf 8781587004781436207116) (lf 1777753) (lf 1777753)) (lf 3326223)) (node (node (lf 14161240211) (lf 7822338305145354944536) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 8265096207105371308084) (lf 4094124061) (lf 4094124061)) (node (lf 6376087639) (lf 7674611231267590848538) (lf 6376087639) (lf 6376087639)) (lf 3408215)) (node (node (lf 5972893717) (lf 8412535038512355262492) (lf 5972893717) (lf 5972893717)) (node (lf 14564335753) (lf 8634031091878768312378) (lf 14564335753) (lf 14564335753)) (lf 16040648871) (lf 10201653272)) (node (node (lf 87046200935750735069642768) (lf 125356540198966) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12396644407632502292496) (lf 9150666053121420951658) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 13651122103079349665842) (lf 954857688062918700))))))
set_option maxRecDepth 524288 in
private def p30468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99a6c8c08d1b2109ae046826a82bb01a40ae416380d2058a0b2c06902c9028e04480a28143022405040a78112029a0b0c06902c1057e034815e9783022c5e041b7811606da0dac08b0369373e3128dce80df39cc03740778a3e01da756c549006d1ade3a186b69d57129c313863a9947328c0e081bf185d328e62e81c51945396602580671cb1090e16882429d5313e455446e38d9e1b8a6ddc04f1b7501f6026807c9d4f00cc1a14ea5841608ea751c35908f13a863108d929d3f130c6c9467b87da163205bc67b016d3a7607283e101953a6e072868787c6032a03ec18900f919e602f80b700be19e43a68687028a0b341274e998da6198a74bc05f010e196c71f4e958d1e1b52749c69f04013a0e18a8e829c5b38b405b4e13850e384a719c0e50dad1b863ae86e08daf023406543ab811e0eaa33ac05f016e19d43ad866300e6001c12042918522032a1a3c0b71c66051a038c0b70cea19e43ad874d0cc61b5c0388009068d3a4616c830e875f023c1d74e5780d6032a03bc0771cae0802747c51707fd3a362d78d92882310440654e3f8796017c71f4e8b80be0024038467f8cfe02da744c51704013a1e2d085829d0b017c0b681469d0716c41ce465780be195a740c65b069938d60b68e349cff19d405b4e7d80be01da120c24104891d1e3b187470bfd39ee02f803f00dd38e602f80709c43017c02080708d5b1474201424380be38e438986ad048600440038e209c73017c335868b1c7138b671682489cf317bc14a46ab802e02dc35586548dbb1b3c36e4e77841a08da33bc677016d1a0601e805f01aa06fc0388681022939d6198846c9ce7395c0fe4e71841608da737c42709e6131a12bc08504ad1b263b186c89c6b017c06a81e303fa051434fce350d3d19ce37886cf0ce538c604480dd050638c2736c6470ea21d8c3b04e37817a031471b4e6b86b211f2330c6610df539a63b887098ec61c223a9c7550ea519f633e80b69ccf1c0c38e87768deb1d8c37a4e6585f60a6c1794e638c3e13e43274e6183de0c3a72fc29d05e51db63b7876d1bed1a06340875d0cc939761f280ca9cb70fc4288465d81b61972707c0bd0182383a358c75b0d61396606d807c8d531d343544e578d3e199e3a686669cab018405b8e3302991b1e3b786c69ca70324187466f8eba19ba6c9c5ff0c8e364c3a24e519c9a193a727c60f1bee39363238d930ed939065ed871e9c63015405046b38eba1aca716ce310d511a9e0318e408cbb022402580a08cb71b7405b865d0cfd194e35386ad0ca6196c33186db1c59392e33c80b68caf02dc33a86790ca6195c33186d71c5b38b40394e498622391e05b83490cf239163a686d69c871ab438986da9c8308241224e3f862a0d2271ec31508ba0d3a71dc0ed1c5d38e60378005028938de026807c9c5f38bc05b4e358e9a1a1a719c6871c631d3433c4e2f8cf636c40a24e2d80120d22341c75b0d0538ae030803f01aa05b4708c06f016e384433146938e6e1a4a70ece1d0d4d38a60f381449c4f1d6c3534e2580ce01f2347c75d0d1d1b4e3ad86d29c4702dc34786ab8eba19da34ec0b71c221a720dcc08b03711a2634487370d5538860a2806f1c3f1a0c70ec75b0cc5386e3ae868084d302341344e198cb61ab270bc5b31c2b1dc4397c7630e5d090635680b70cb619f211cc239003e09020ddc08b0375384e1048242837703dc0dd4e118eb619d2707c0530141383605e830e9c1701ac105824e9c131dd43a0c5e70cbf197c3a04e078c321934702cd830c71380e0108035046d380607082949bff022c0dd449d893a18fa6fec215042e1832330c6610eb137ee0fd85229bf3055c17041d1834607426fbc6190c9d37d60918da7853e0b1a292c6470a4a369c3b04df3894e37c6314863e9bdf369401b4ded8a46184c21087190dee110a6f5c6210c9d37a60918de785420b1a6f2c5ab0be1378e2908de18dea369e3b187168d77191c6d386ba9bbf0fd42f84ddd8542376e09582c69bb3189c253863e8e931d242ff46978d2e1bde3aa86f69baf167c6eac6250c791b2e387871d0d95374e37987078ede1c1a6e8c7070ede1d3a6e7c59f0c75373637986fd8ede1bf26e5c7550d75372614980ca9b8f086c1334dc58c4612240a084609b87192c2f2876d0ede1cea6e0c6391b7f14843a987550e31083e107820d05f136f617c808d041a099a237c46f08d604026ddc06701c201f26dcc2c301e604ca23dc31d08f536de04783e7063a0eba6dac133006208f26d9c6d91b631cdc3444daf85420b126d6c0c3018e00da6d5c6110ab236a632387231b4f1d543b24da5841e08443064da38be232ce1f880ca991703d421c46e99976322c22c8cb28003002400083470dd210026d0c6250c81367e07781349b3b12d432146e98da61d6c374450f823208a401b447b811e0f9c1d3447588f6180c23a450b8a1e03242854d9b87c614426ccc4310866182c162846d846a08b401b446588da11940ca4d97872a13146cac6470e0e364e3b7875e9b23084c1324d8f872a16da6c6c7510e431d8c3904d8b84f2362632386b70e861d9a6c3c3950995361620484170195360e3a78bdb8ede1db25e0c0ff036d2ed63038603049e1622216c42d1782120c5ed442d890e12345da442b885610b401b4d81846227ba6bfc4f3084e131231cc60f0c71) (ReplayFast.packedGroup 6 0xb127ddc62b1d453ee664e81c118493ede04b86470d3607527dac5310aa9327e1298c8f811a323c7da81c1038a327a7dacc8f0112023461481bf18ad3ece2478fb18846110a7d7c421090a110a7d6c6230282121408684611b9a110a7d5c53104a60e542dc4ed1811200ac00d808b1da207727d4c3f51f4f1d2c32f85e4991f0224046808b188e33ac0e58c8e9ddf0f4c7774e4d9c9a19327c6c2fd1f193e96060830e9f4715547d0c5910fe13e7e3e782e50f953e762788e4e9f3713d42634f998cc2110a7cbc089011607727cac7330ee53e4e05c82949e073c0c3a24f919e621102736c60f1cd912ae31384ab0c7d31860e28c609f1f015c0524f8d84a61d7c36382f08433086410d860c9f17039420e4f8987ae3e1e18a834e9f0b03b41a34f838752137c1d74f81845e049c165417582ea052a7bfc5190a3e34727bec1ef05ee06d27bdc27f1ef308341324f7780663d8c21581349eeb0d4401b4f738a62155a7b8c6d70196022c17c4f6f876a0ecc6154f6d8cbe1d5a76fcedf069d3dae73484c69dd70f34775834c9ed31c6c3b24f6781d203b461046658caa19921a3c061068d3d9602e803684af081c13982569ec715147b0c62d0c193d7e05f85de9ebb0f6c1a44f5b83da03dc0b24f5985ee09927abc70f0eee1c3439685cf0b6617cc3254f5581ba02926c1cd830c9d3d4e4f789f10b2227aa7a8c1f3061d3d3e1d985209e9b3d1c27c86f31e972f6c3254f498976190a6f6c4811bd93d1e210848108853cfe2108f3e9e8b1c842aa4f438a463d0638d87769e7f120473184431e7b1bdc3b94f3b82460b1a09ec0f1036904de09e801d026d3ce62e7864c9e6f1c8c3984f358e96197c2f44f338c12158a798c6fb0ec93cbe27a85229e5b06c4795c2a105f13ca637a87210aa617e42204f278b4e1572792c2a105913c8e3af87050b6d3c86317847c9e3f0cec78ec42908a13c6e37b84409e331d2c78bc72d0b713c561188dae9e27098417c4f118a7a170a787c6990ec93c3638b85209e1718bc0ab849f08ed3c262a08036899313d42644f0788463c163858f038dee110a780c5410a7e00da77fc7050ebd3bf613085c49df714f42af4e6d9cda18e220dc3e30836032a77cc5310b71132e21184ca9cc30bdc7304ef780c61b6c7228e191c9600341224ef5810e0f5c36f4ef3803a08da778c66f0da93bbe18a8eed86923bae74c80729dd3018422e86811b660532773c1cb01313b962a185c29dc70104770c3491dbf3a6471c4d1398ba0ee46894edd8096028a76dc1ed01ee06d25e0c4d317813b6625b852c9daf03f415081b49dab08e411d82a3058d011606980450772026a2cbc6370b2d19c633786b30ce13ab601f80729acb152c7564d559aaa0f3c1ec8d529aab35941e68d548af703cc07a85758aea15ec306432186420c7c3064ed39c3a0912768c4eb02713b3e3998ecd8e161312765c37f03293b2614f82c49d8f1aec1604ec580d207cc0654ec383ea0572760c53d0ab93afe2f582949d7b0c240654ebb8096038471882831d7313b40524cb383ee32ca75bc135027a03cc1624eb58bbe3ace2a185c89d63147c1ff4eaf86220d3a74ec5d901953a5e07781649d0b00541a44e838a7a172273fc2d11c521a241244e7385a238a265cc29b05e132be65c837b195d390e6d2823a8d3f146c22b81ff0d3e051a71ec45d029938b618883489c5707cc077815c9b6b0fbc065476f9b52155a338c099000e09620fec1e10ce21a840fe46b582fa38e218dc31b06321832351ce391c3e38a2112c2250d461ad23b5c7650ed31c6c29047678dce1d923b1ce4306911d8633380728cf301ac33c407780be01da120c06304811d760318e2c8eb70f4c74b465380ca194a3aac1e31c5500061e680008a1f049c28746ad879e1ab23a6c0871d051a061ea8e3c81d703ac340474980b236d23a1c06d1d391ce60f18e8480e7017c039407580be01d22abc6110aad026e040809a84b3021412c41a9810606a21a5c06506950d2603283488133020404c4399810e0e621a7c065069d0d36032834c848f018c123424b80c6092a122c063048909260318248829b01840a6414780c2051a0a4c0610291052e030814a828b01840a24397810e0e5a1cdc08707350276040809c8e6f0fe41dd42c18c2a0b02222c613088911263098448888f184c22344438c26110a1cec08707391106309844084b7021412d45598c2215622a9c6110aa51556308855480fb01a403e47338eaa1d22380c7550e011c8e3aa87228e3b1d8c3b046c58e9a1b12351c74d0d451b7e3ad8e7e8da31d6c36f46cd8da21b3235fc6d10d7d1ae636886b88d371b4434d471b8e3a1c6a387c71d0e1d1c0e38e87028df71c7437d46e78e3a1b9a34cc71d0d311cb63a187328dcb1d0c37247258e861c9232cc76f0cb11c163b7872c8d9f1b3c38246f18d9e1bc2389c7130e711cae389872a8e231cdc38846a18e6e1a8232ac75d0ca9191e3b586468ecb1da432347618ec2191a3afc75f0c8d1d2e3b386468e8b1d9432345ff8e9617fa32cc7450bfd005e32c80168cab195400b406f81aa017c0374e1380c6384a714c0ed00c238a224ec6270939371e0468dc69b7301646dc43a7811e0e9a054c0890151029604480a4849f01ac12743a9811e0ea21d6c08f075909b6046826c84cb02341324267811a)) (q (ReplayFast.packedGroup 6 0xa484a50ed886200da875c44908820af421e50e9924211fc2418bd70c5611cc23a85a10c0e10cc0aa903aa1cf055c83550c9965a43245914f17964e3c5c5915095818e0eba572d09515c943963158472a1c7189c23950e18df61c9a86fc3eb1bc92c1657e8b0516054336211848d2172433438550dd886600da86dc3371fb5436631c84410b1e435e194855ca1ab1d4c2c78fc2a1a707b407b81b6a1a30ca47ed4dd39afe374c7a350cf8b22179a866c6f70576110a865d0c517dd3c1685c8423091a3c12864cff716393c5e78b90b89e0f3c1c85c50c78b3640ba862cd952171430e39790c18e7a179285fc59b1ba92c165828ff715fd42f63128582a1770c0c49d50b988463fb26e8c4231fda12346e88fc2a16f00dc15790b588661832265c4230996374c22050ad8a6242b42a94f218866056479050b397ee13d45f74f178a623c5c38650b1891a11220b1c163033142be17488c4a15b3cdc2dc50ab8df61d647e150a99d8a0652853c5cf1c0d42967318b0ea1471cb43ba864ca1430d041198562a13f103c2d38337071142763078613160d426e29d859d0abd262e17d8303131542661728b64a12f2fdc1728b66a12b0bec181898e95cf25bc17f8ae6a1271d4431c509185ca423e17488b4a11b06541bc8190a1172c0458190898c2241f2843c2e512fd420e1be9082a10b084c136508386ca161a840c2e5169141fe17289809213121c4844f1b9e361cc283ec5311e3141ee57182ff12d541e6246848116252b9657282ff12d91a7e0f2869e80ef035c03b4fff81ae415232dc3d90cb53a2e06b8e8a9e9b187c7a64eeb81ae3baa774c1eb1dd11d6e06b875a83a30bfc0e84ff78b9e3fda7d6c1e91ffd3b9e2108fac9cf3039473c474d80863b9a356c0d90d591a061e9874c82f3019434040eb82f203aa829c05d20a50e5e1e58396a08307c4820503783e240da748c1f31d21134e0f884d2978307c45e04dc78b7a371a839d073014a41de00f8266a0eb182c17c5073817e099c01a83a8a0e30fe4290506f8902110213dc22104f541b63a586e5077936266c4827aa0d712a423a50698062007411e407180e2000c0078edea0cf3bb412350658c12162282fc31100820b4482f86630da6389c1a480b504911ad6168817301d200f435a8145016202ac1248e1d1c711ad601e868b1b6238643348249015a1ad2831c60b05c139c60278e709d2f0c441a5416382c63a5c0cd506181be029a806ceed2019417e0b98074a0bb0fc482dc1f70a2133ce02c813a98c30cac7b94c5186060c1453a4c0998a231846794c0582fa30340b58c0882ef05f40bb817f18094166316853b0b05415e17c827f1b79134e07f84d2a0ab147c2014edd81b63b72829c27f0ab64146106823aa09f183418d904d8a8e00da702c6191c0a192a825c48d1cd90e5e18983b3072d412617c830ea08f084c133504581fe135c6ff50438302035471c504187d21354288503f8a920e842e1503d925624f4110892ca077161c2c182df0c560592435c4850912122c5e1465b8106019422a81e90cb63aba42ac86b10b6121c42a486b891a120c4354eb98176006475c5039884611027b4cf690a4d40de26a81b698a3072c0df8c50a06b07ac819c45d028d40c6036806b0c5616227b6cf6d0bc940be29d855ca05b181423e502b84120902353c2870d4d40a636c8e451b62392c0058146a04f14ec2af458b8c0e180423c45878b1618042c34cefa04e33bc0e28c5aa04f072c0df8c4aa02316643159010a04b18643254f8583ce3e12811c2210ab13bb600a80071dd9405e0348067202d40862d18dd4a03f10842204ee386223b8a80dc0c7018a01b403485132036144260dc06d00d2019c60e8c0f08b2306a80ec6250c7d406e2178478981705dc605501782fa405c0bd901982de301280bc06902fa019c644cc0b02d6301a0bec18102fa05cc644414d84961a240a64f4b9e961c523b4c7690eed1ea6314863c8ef71ea43bd501584623cce79982c4a02701ac034829f05c14046036806b201f14ec2c44dcd8842403c6e68dc4a01f043c7a34e8b8cd21b64745834e848705cc121500d8ca60912805c20520130a2c12247618ec21bb2803c5430b9540162ee85430b05400e18b83a689a7134c6ff50019bfa093a75cceb901413ffe26081a891c7079c076814c915b09441c885ca8f671d2c39685b28f231e443d988ad021e269a3d9c10b0226243a3c8c8e312d60434580477b8ef61e4408987848f533ffc3d4810f0f653ffe086810b102d3ff62148ffb8c5e18327fcc5310aa53fde27a8ff70bf217d42d98e150c953fde27a8f571fd93fd62aa85f9088510f62fc843d0aad3fce1828ff29fb714ec7ed4ff3812e0f063a586e507813fc631784729fdf0a9408f82c89fdb13d426247678ece1cda7f5c331067e00da753c01d1d4d3fa602b80a89d67023c0468eb29fcf1c8c39f4fe58112023411882849fc712cc31f4ed39da601ca7f0c6f31fbf1bf42304fdd821a3eba7edc59d0ab9333e3098fc0987f16ac31e4c3b999e30fc1d98c3a999f0ed41db8cce9fb313fc27c887e9faf05046618181181d3f56016824e9fa70fe43b54fd19e623eca7e7c2cb0206111a7e6c5ff1f971bec2204fc9872a35fa7e3c5cd0c993f1638e87511f87186431c4fc1853a3e327dfc08f011a3a0c3f64fbd8c12) (ReplayFast.packedGroup 6 0xc1c83f4557860208841958e871386184c3b287450df61c8c2ab85f91b9e1102743c6130eca1d1437d87230aae17e488b8440839f0a3c88781cf13333c8c1d483eb187d073e14781cf09c2269c4968391210e24b488783911d0e0c04183899904e6375c4e049998c260c043a287231332449c4ba8531044210f414c8ea09d0f252c4aa895b099e0c1c83e82f9128e1dc430486211d0d421e270911906020c1c88d8273210d446627083071b8d41f6390912a9e6f181431e42738656184c3b2874520fa1b9c39183bf04e631824d3c28f1e6e269a5d2c2e51501269e14789a72232443c1c88ba5167b044c1818613221e0e448718b3d012e44c45fd87650dce1bec1df83bd06520fd42d58eab070a2f7c23f8421088544c6309832b2265438e3098a9b15862b1c19587650df61124223847f083e10848718aae974b044c1818613225e2dae59e80970eca1b9c17283bf06560c1c5b54b3d974a0c1c59e512f82260c0c3098a9b15860cac3b282e50df62a04224844708fe120c20f8ff1155d44661c88a71060a3cdc89b49a7851e3cdc4d34cab8b4a17c261fc5992242161c82c8e0a96770b9453c49a7934e073c14781130606184c1c886470eca1c7434d86e70ee22cec88c84db099e449c17c80971956181415383bd03ae30fc5b68bf50a3a37aa893c6130eca1bec32386bf221e0e4489382210f66441c16085cd0b1e17f414c85f108860f7c23f83a90c860c9459f862d0b05449e6eb8ba6a2330c0c880c613072244046558dd7158932ae3098caaa203443c1c88a99153a41ce3d985cd0b3e42f42f8832522312cee30983030eca1bec37386470d7e1a6c089839105ca136c26782f9054e41cc8568b3b16ca393c04b83bd0a3a075a839c61320e52f5e241848d17ad42b63098221220e0b042fe908b8c6e110a839ca7f14f232ae1958caa934f0a3c4d38f379e460ea41f583df22013c8e01a80212261269e0e7910f051e0e444d384cf05f2181430482a704af184c7918531044a0cac655830518a2298431090ad04ad3c8e5938a6f15a60c14310871d0ee23a1e7e390bc995714c43b287450f661b9c39185cd0776449c2a949a7839e443c14782ef0722136c26782f90c0a1824049ccab044a269c0494e178b1e3f1c2f840938c26024c83e4cab8c2629bc58f8619060a123438e8fc50ee2163c32685cd0b05326620a85f0934f0c144e342579c2e1932112c61314ca0c143d985cd1d0d024e19586130eca1d143d986e70e460a241df8c61012e024c103822504ad073e1479139225e073c64c8cab134e13844d449a784a20e44270894d134e0c048444cab89c2258a64cc1cf051e44e48978251195618541818f230c2a411c128910f07223262655c391051e094489c912f039e32aa791caa3172644ec5e24c9986063262655ca67060a422a0e7c28f227244bc128910f0722184c0e784e119563c8c4e1896d12ae266c4de830104420cac3b2874b1b561bec392858f21d611fc3214f2389c241cc79b86131e463be4844873106021c8c4a5912ba07a3182791c95506023c64791852f215b173485e4f37933e270479b895aa0ef1c8c63050738c2625844a2896b06563be439887350e461b9c63083bf04ee44fa655c4e1039e184c1479139225e411c128910f195625b44ab89bd060208846c54cab84a20e4465584e1060e421c8448f1b8602371e1728946995709442708f1b215a163c2c3862b1b8e16220e7c28f227244bc83b9073208e094488781bd027644ac0e78cab02260c0c3098391227a45241838b3d06561d9437d8dcf08912cf654d8b3d04420a647634cab84a20e44181861319333c8c2e68caa839f0e448a18613221e0e448a08391060a29bc5328ef90656136c26787310e6a29b437b86e7077e0eec0e481cf1932146422451419e463c6483e85cd0a5e42f4593512ba08e094488783912282451408983030c2641cc1c8914909b6452c19582e5060e44ac5b3514b85ca0c1c59e514995862e9404b86470eca30d434d86e703ae0ef426d851d17e54516089830304a245128a3c22118c14516309907d0eca3c6479186fb0bf217342218491091a136c8745141a282450e5388305226d45064e383050c263c8c78c907d0b9a14bc87f8587161a163c2418fc4a27f41f4270896a9e6f14c41958ef904423cdc2ab513d958e2ea45fd913b8442362604b8d88a26f184c89b51398062099a89bca71164a2bd41959135812e44ce3b286e7077d44be83b912f006a44c61928317046e158a897c3a91b5a086c106911ea25b08742b2512b8eca1bec858512981be028a893c3f50b1e17c2892c5531b1a3f0a891c6fb089132ae2d085869937326c65581c11871448629d911f8b32157a88ecfeb0ab9445e23f8483222e26ba88dc2e512e944661ef83a8a22f10bc87250bd8b3e42f26e7c47f1b9d44567988448a2270cac80f4f1b92c225ac4b2832b1df210842418f1aa15b25844b5832b215944463158582a21f0c741f383a8a21b0e14028838ca05b07bc0f9902d05f1442e24189ac97b3120c5ec510983de06da883c531220b36a42aa47b38a621eca881c3eb2203169c2f850ff8c56163287ec2e5125d43ee1728a02a1f30b9450050f789fe131287ac4f9179d43ce3078611164d43c631384ab1b6e37c42398475086210cc1d780c902b943be010823ca12b))) (q (q (ReplayFast.packedGroup 6 0x26e44da896d155e255a203c4ed0c910ad60e782b5178a024c2d582b5039e0a3c209840709ca139c1d58957137a266c1f5830104420cac2f8858f1b55101e273896c856b16ac04981cf07220a3c15a8f23075e0eb420383eb09da17c44dc89b51386163c6e842b587222afc15a89ed1572374c5fb4ab98d7213b44dc46b98c3242e427a848d1ba21c3c384858f0eee1c5c1e2c64b0d72148215ac61315722c645f58bef17ce0c041108619091a0f143b2874b1bae1bec39282b521d610f42a7c54f1b252afe1c883ab07be0fac2f8858f1bae37946e98bf3157e2e841808fc584423a861958daa9bcb2cac6e88b209baf2ae458c8bef17ce0c0430c904a9ba7184c5388ac70602432a6e3c32b1bbd16ae6eb85aa9b2b13941d583ad07d60c9485e4bdf8ee21932324c3ab07be437a2d5c1cf0c9216ac5e2c28f1e4613941d645ab839e19242098093051e16ac5e2441387be104a2d5c4e507220eac1f585f117be139c4cf895b0b5627025efc58f0c26139c1838dc70a5a0c0423f8fc4978b192404984e7125919260e78649044b0a3c1124b6784a20be254ac5a7070926ce3b28d930df60ad422149538846377a324c0930c26073c1c8828f16ce254c4d98531152a108c5e290b9098a431c18083070f661d7c5b48649053219625e2c5310e1e1d941808307150a0a6431085fe952b2aec4db830104e613b45cf49b3958a0c0475049538c260e4430c8bdf0a6226cc2118b5f152a254c1808d9305320c1c4fe495389da254a5cec2e514f92a561d583df07d617c42c78a6b13a926ce1c88a95156a26cc180827309da2e7254ac61307222a546ca8301178936562768950952b123430983ab07be0fac2f8858f1f8629ac3a88a9519570cac7944bdf948a29c45b5c30721312d9e1c88b67163a2c8c85c84f50e1e0c1c3bb8deb15b12d9e1c889e713d22d7e85c84f5167b1c3c3bb8df694d70c045354aaf86024312538c613217243346ca4735887a364a2d5c30104e5024e0e7828f0126089679183af21aa0eb2049c28f0126073c30983910b56044c18182250c620c1c59e84e514e21cd411087450ebe372c38382c105322d9c85c8b5e8e6b0e4455c8abf1ba61cd45574a7197e62fac1c88dd317be1cd625390f0844b16ac18181130c2636dc1c8822509ca438c5b58b3c844b184c11283c521962fda1e2c613078a08843a28dcb0e461bdc16085fb0bfa422c2aa4225844a2fea2d5c61307222c645389143060a13943af8b210e0e42e2209c41307550f1655c8f05157d08965f58f0517e5024e04981cf044a0a3c27283c522060c0c3099095011e0e442d587350f6608842e691070b1e17c41ef8abd8612372239ac3910c260c0c38e87711d420c1c1e18cab0c423f1c6f245ab8606044c3098391178a16ac75043c589ca440c18181130c260e441e287450ebe372c37b870505ca42b439a85cd0b6617e41838443091a2d9239acdb70e6a163c1e185f0878b0c0c0898613178a0f122d5cab7157a374c55685ab1d55431e55d90b915813a863098bf5218a2fb2535c221220d1cd63098fc5091a124487443c5956e3c1455e422581260c0c08981bd0c26073c1d583ad01920f7c1f58035006606dc1478f2304ce1d146e587530dee17c417c858f052e0b04277852d08fe110c2fa84230c7244041108a448127073c1c88093044a0a3c1e2853114d631441e187351d4129ae309839117890f160e78093044a0a3c535830518a229bc1e290c694d7073c04991250449095e1f585f0844b06f46db839107560eb4064803500660c940db828f060e3c8c13390490c0a095a049c1cf0722024c14782250a6244ac39a8b930b651cd618287350e1e1394535512b8c262f12112c1cf01260a3c1c8912b060a0894537512b839e024c892c28f0c260e443af87072256440e79183af21ab0f0c88142259e460ebc27283c307d629ac53685f10e16123486a4093837a36dc177839107560eb406483df07d600d401983250be20a3c13381b70b1e3c8c17c8605012614b44f5847f0a620894195912494d729ac85c8a6ca2572c5c85c84e5163d449e22e8c34a247094477c511b882a3b62871c303022644bc87151198e561b6a88bc5fd0581443e891872684ef0cac39887350e461b9c6308277077d3c2627c864a868315942af83411e11421e3048dbca0ff18b417050738bfa0ca489682c09f2310bc7f84ea18b6617346f24ddf8c263e42655cdd716d9073e26f81ce978b1ecc5c9c5cd1331269e315835908e5266620785568d730fd42e685f0839f13840e78935039e0a3c4cc8b030d723c8c1d483df07d632ac4d38bc88d730a3c0e7899915462e4c04b8b03178a088430a830104fb191c35c827c934f0c1c8404999a21e0a3c4cc81cf051e269a6e7c7230aaa163c31e4aa180aa02a24d3c391221e269c6e7861506062a841838ddf04421ecc88385cd0b1e17c41ef83a9006a3a1e12785869bbf375c5e34aa1a21e0e445509073154d373e5338aeb16022c1c18280970c221ecc3b285cd0dce0ef42cf8dde934f183c4d383030c8e1ae46e783071d42025c743907d85ca2d1a750c2e5166d3a1e110827c9b9f0c1c1728a7a934f183c5338aeb16020c1404b87b30eca173437383bd07ea155e2d085f0839f1384887828f134e24b40e7899b12ae155c4de8f2307520f7c1f58cab1386) (ReplayFast.packedGroup 6 0x3a1c5194a9d85422fcc5c89125153a3c9c73a855ea10f0fa41d54e75835e39d283cc4310c1941d61ef83aaa08f18ac6cc860c9eff076416341cf89ea108c150848d039e3a7e37b8e9e9eaf16645e54f4f88461bd4384911108813a7e5af8442960b2bac57e8b03072a2c126ebc2a11b0f36f46d74c698e0e131a5c8c12d046a0b225afc103058d2cf66f1903891b3108c3d484f51fee42e43858701167a2a0c46c8dc515612cf627686310a9a26e42d28d6f03b607642c98c77196e347439480d10cde1d3259bc70b0dee40e21e2c61f09f20f1256ac2b315a92ca630a8e5091ff2e4459b88ff084e13cc6e24b19867e15822d2c5a51e6e44aa56ad0bf15a91cee39d8bdb0ca12b5627081ac8fff173c310864a8e1b1c743b8864a8d731c74235c7710ca106b63ff89e70ffe1ae459584ed15f20e5459184eb160e20ac41690bd21722a74386819d035a06bc372853b078644844dc8329067e0cc47f584cb0776082c83c8f7f08d62c62412c53b21011ae627687ff09d627a44128ad50d722ca459dc39516bd2ca6246842315ee186427a85cf204a1dc463487728d7327841ca86b895ab13ac40c8aeb102e0e5427a8b05153a067459e84c8904b2c0c413882515ea2b54211848d0c322cec59483f90a421c5c38c8c698dea1d4c29d90d89677123454e86b9033a3e6c38587090dee1c5c7a79038953b169c8958dd7055a0abc7f5480d8c562a423ffc4ed0ffe292c2758b3b06022a9c560880d15392e961ac838c901b2b1c1ca880d10163d5c85c85a70e1a1b947ed912106520cfc19883bb210e0fd410785f1035a176c6e44b3b96762e94634847f084618543af8bdb0eca1c3c6c384811f363a7c3b2870f1f36067489982a7061a0be482390f1173618bc306846b20e9361e27587650e1e2e8c6c38d97033a13c483a896c98d318543af8bdb0eca1c3c5fb848f0902249c5f18f9b09ea067463490cb9bd62dc2634c2a70c5e0be48238df8974b2cec30a876512a60ca43af870517b61c3c5d290cb1f36067463482a71d3f3a7c899c3952171432e5d18d9507862fe25d2c9530eca1c6c5fb8ba9219613d47a74b3b89d618548998bc28fff1ffc1838aaf85ca27ea3ffc4ed0ffe2abc89c830716762e941ca8a70974b0c045d25139a2722aba89ec53b0ac144e630a913ca2230ca4634819d1f3542061ac9110a0eb43c42ce83590c561624239904720e92abe18390f4954b13c48124a9186b216223ffca91227213ac1839081072a185430c84f517423fdc1808aa50ffe20041e19121067e0cc48438aaf041d2a4689c84eb0c2a2a44180913d8c3244ee27a8e50a27313ac51651378dca1be259dc30116753a7e30a8ba9167e2e8431084f505323a7c2d7864aa2672f248628b9498d343c463451318846131a6c3cba321d62fa46c38bf6a25f108c6c3512ba1e236f42af4f618a763d827cdc4231f3544962a0853f210d440e1998562a2031884326446b8c56144423583f10b1943de17289f6a1eb0b944fe50f18c12150432450eb97d2108c5e1417782ee3012874c4211bbd435617287889b9b13e46e6501180d2019c0cb4bf3811600b43244b19a0222fca56ac4f51631239658788e515aa4354871c4271b89437e30e861b159d435658c84f3161d433609782c6a19313e427a8b0890230b9c40850c796222bdc58d8fc9165137461ca8dd0a18b0e545d050bd96562c7457c83952191422e7ad8190a10f41b401b81af0c9141b615682af006d40b61ca8cda9f970b8c3cf4f6d8b9e40927abc615072a2e847fb830115913a1e1ca8ff69c77018471d4bf38c562fca6f2cf6d1f851da627c84870ed240926cac3951b29375e2ae90870ac9374e19d83c29ba3109c27f8f57098936fe21390f69b2b173c2d985f30c9934ce1fc8097077934be04b906c98d336f42b14bf3806e0ab48274beb844236aa5f3c4f91bf52f1638587011b892e863af870709ea3fb42fa8e50972713d487a4b438442275255fc70f0eee37aa55ecdcb0bf60b0255cc30112b52abe0ce864f1cd2132253dc62d0a8e18324b6c4ff09ea2f72324c26705f1024e324809309d613a41d583eb051e0eb401a8267064a00cc0648db7036e0c1c557495586060c044aa48a585ca27fa324c4dd0125167e17488a4878714ec79342258c5618320e7c7731bed024e0498a310c9208940e79095011e0f0c2cf8ab90be1192611281cf0c9108960e7822512d926e61d6828f1e4525b604981cf212a36dc047839114f625b430a828f09ca26e45dd8bc7154e2f0c29883011e321d9453587b304a21c3c2c785cd1fda35fc2f8841f176e0f7c8168dc89373073c84a808f13722ae61f58abc93730f0c14780930be2163c18382e5137125b653d8093039e0e4457e8b07160214c42728aff09ea2e4c4b64a7b8126073c6db83ab075a0fac01a803300420c9418b828f04ce0c1c4f18a7b178e0a3c553861514d6163c7434a7b87d60c1c0648a7b09ce06dc557c2f90c0a0ad253dc3df060e278c05f828f014a08fc1728b47166e2d0c5a28a7b044213d46998d2f077231a24dcc615168e29ac53d49b59b7e3f0a4b6c5b31c2a4092167c487059d16ae7e587268827139c0db82f8880f10845ea42cf89e635fc38587010e660b3c23042b5849e1632049c1cf01260ad46db8d948127073c2d582b501260e4414784070c26)) (q (ReplayFast.packedGroup 6 0x2cb42e6899915f129861ac838483b718bc6fc4115822a05845294115860e233c0ed82a11e76058408a8bef16e2249c27a848f120e1bcc38a8fb302f6148a483c4f517b637aa08ac161119e0a8479d8a611b5e08746de819d1f361c2c39186f718c20454276890694c305840ed8a4a91ff10c42a2822491cf0cac8878c6091cb10c47b148df89ea2afc7cd48cf82c228d2429c5cf0ffe38542da47038e0e44c237ec73d0bcd189630888528c4718e46c68fb4859f1244241891484ef0e5416742738dfa1d3a138c70108c10586138816101d22932138c27102c2293a138cdd909c2058418384ed16a61894138827715562e641ca827309d62eba13bc5310c22187c21384ff1b2e2bc459c82991b2509c61388aab06022c2a138c3070a62184421384ff04ee13ac1384277884e0c0454b8a7d072a188c766427194da2bc457f83950656131413b870b1df21c8c1388f728c4b14c43088b15179a2d6c312861f053213ac6c984211771189658a8301156906c61ca8dbe82c337640748307036218940b084e10e0623fc5c98b288e0723fc5c984eb1602184c728462583621c0c27084eb0c4a1844183871d0ee2233c27a8b56919f398c5e846258c2214c43a284ed119e43145828a930c4a08846e748cf8c221d2c39288cf15522eb48a38b96919f2874515832b090243a2311c2990c461cca381c1b116a61384864830711be19163088e50856f1c8c38c41b19bb20c1c07482b702c223fc2708b930362193c3b887090c8a0c045618aad1afe0e542768a988c8b2c345928d7f072a13b457941b1962e0c0455b4161860e03a41508de91bae058416282c7033a06c4097850b1b7619145c988ff0c9e1dc438491311cde2ec2322cb5d123e2f3c5c98fd6856f0c1c07484e10a16239c5a984ed09ea0adc3818b570ee21bd44678301153618947f1863f154611fc32248cf961e2bd42758b03090219161959038856f0adc32282b90c8a0c0427a8a83012608e469886ff872a2732322c4f5060e237c32787710e121cbc32286ff14d23f2453246ff84e227841ca8ef88c8b13d45418093047234c41ca89e0856f14c4183816111ca0c045308093119e0adc4e884f50c8a187c21387471162272437f8dc4919f13d44678a93072a08e469848cf89ea08e46638d31072a29e40a088ce94c30c1c0b08c7691cb0c1c0b084f511ca298404989e1172240b2472c30702c22ffa46bcf430c9d05867ad816100620abc3244703860e1c0c1808a8105c6235a381c8e50e061ddc8524a8389ea14c43228307196e0c045af8ab115062d3c30f842705323e525afc5cf16be194265bc4f5060e237c3278b5f8ee21c845af8fb498ef0c1c63b82b914c329842e789ee94c3237c27a864b0ee21dcc3978701113209c45348a6121c6232a63bc4f5060e2ffc1808239198e2744458814113912ffe27a83070472331c5c8c8b313ba05044f24b579cc637ac5aa4b4f9cc637ac5ab48e789c20c1c5a984ed09d6239c5a787710dea2e445f9cb0915fa2bbc5e2c48122252d3e7318deb169d2e4618089d296bf163c7a448e791ce0c048644b5385423dfc6eb4b11913238543284b058e3a1dc47314ad589ea0be40ce8e510bea131a54ec3f91ed11ae630984f50d7126e630f85cf1e96148a47fc61f0c422d4a473c4f51d51237e30f8621159d237627a84f91225236685188998a6216d2443cda91ff121f67f385e8882306c46c34405880a1042432c0350871216e22390e11ff1214e83b874490930e54195903909961be40ce872d22460be2405c61114d51f8630891068c8711dc23c83ed0a2116961948f2688d702fc28940e989c203a20edc1b11bad06b6218846c81d313b40ed80e90c6206b415084eb08d6169c54e912b10b6212443e8887033a108c897870b1d3e14ec818885488d7076c52181db149e076c2758a2d01d2076c31881ad0542108c79d8a5108d63a7c2c9c491118111ae39887731b2a287a0edc4ed03b50f162188351064d076e0748631035a13ac0ed8a47039e28c20edc0e90c6206b415081db0b4e3dfc89541db81d218c40d681db1492173c1e283f914390f163b482a117222fcc3f08a37224a411a0edc4eb01d218c40d681cf1ce903a60748a4f09da03a481081ad1132076c0749021035a0a845f784f509d62f245d48bff07f23cec493848f1e9e3c320b4c1031e7d03a60748a4301d2292c56a816913cd09d638b8771078905a62758a2b054216a475582c702063cfc51b40e981d242fc52940e989da13ac07481ad02d22e5443283951ead076e2d38a9c82d3108c30980e9035a13d40ed81690b4e2a7401380c5018e214c40590951d72099c28883951b2e31dc13a8d4083b713d41508f3b1fee173c1ca8907091e3d3c235416985423cec5d58929072a42e438586f7022b2d7c7d940e995aa13ac2d48f491d56142c32190c901d2142c1838b0515d62bec56688df137216941ca81411eb6336a074d0c9060e108c47f88e7137216940ed819d03b23d6c7cd870b0e0203a456588dd1b8a2bb2074c54d037a0e5446c8d6f18ee347465b8cdb0b2602540b480e90e52386c08a48ff9fee0e5456588dd15da1ffc7338dc491cf239c5888ad7178a431a321c307054218f416286430c2e36f423f819d09ea193c3b887730e123d3c38084c9072a23fa7abcff717963d5c54e4e759432) (ReplayFast.packedGroup 6 0x5b47458db10e72004c0028ede98ef020c7c24c69809e37ba5ffc5211e82193a5f9c35909520e325f7c6110e3918ee14680ca8947128c31d4bd586b241aa34bc423021a110c34b81d097a722ec17489e297a305642c54bcf95ea2c7a5e6c6030c0a04025ddc0db01490cd629f83350ab92ee684581dc976315f43064bad8846111a5d0c62d0b112e762a0822b0abd2bce4b68af317d12e6628583f28cef054408046718ce219da5cbc62f20f12e4e7c68be2964308d45904b37966e42e25c8c2370416076a5b6c29f1ec52dae2eb85c496cb18ac85a4b638116023417c4317811e0c5a5afcaf516bb10bc7fd4b579e460ea2584c53d0abe2c2402e855c84d708341354b5383da03dc0ae4b4f83de37fa5a3c0311de50c5e18b803691ef123447b43d587aa355259dc2fb19712ce630c8e6c84b316c412c4b2f86460e9a594c2e103e6057a0d6cb29163e06b2551c60b0c122a8a13bc0bd04ed2cae30a909c96530a7c7fd4407822a101c5dd4b2188da2c0c5904b278c5a2bd43064b2585c22c8e07d860c964304741634b1f8c5e42d258ecfbd0abd2c5e13285c8961f047401b4b098a7a172473b855e96070a8c152803695f718646c18fc295eb0aa457a4af9829e064a57ac2ab006d2bce27c8bd495d73fbc16482a3006d2b5608b81dc835706ac0ee4ad38c5e10cc155860c959b27ec27a89fc922b123459748dd91ba247427f8914959713e427a8a3680e301940384ac793c62b1624189e481e703cc07a860c8bff18642ff4ac389c213b4130853d0b9217141f5828d011e0e9c0148ebc957f0c045f54abb88461ae255bc2e311912ad627380e895631bc42004aad88f23b0c2394aab8442276a554c6050c7d2a8e193906c953714c42d946519c82194254cca0105ce2312548c42308422f4a53fc9f714f30b944f14a71884228da535c6190ea21dc470b863892430d64250838a923f1284530490f8c5a1612385c72121811ae6634875e8bff187c3108b588823187c27f84271ed6192a13bc0bf0a29058625c863e822b108c2138bb681d309dc074811502c22fd420882a1054e426458f441184ee0454074816117ea104413b811501d205845fa83071e762d94173892088232dac58f411581d209dc52a84eb01d2104415382a1052e045413b84e10c32183c2ff870b08462124569890f0d7229c2208c4eb0821243e53f830115a51046183811504ee03a420888df93fe212617289ea8e1741f458045ff96ba0b9458b441189c203a413b81151e7617fc20882e7039e243a32cc487176117fe5a381cf16b910465ae82e7123d045613b816101d22b142088b270602185408a84e117da43142748ba688230a8453c427782c2104415082a704ee17fc84b8b208bff13ac32c85ff022a237c2088659022a09dc1538b9c8cb309dc20882a113d117fe08a827708220a9c14b85ff173a14c4308822106020b9453587650e961d7c3a28b450c661bec39286591b9610f485645ff822a14c413b8411054e0a8414b861115a22bfc30e84e1162a108c7e6832b09da2bc213bc4eb082209dc08a85ff054e43e22ffc411054227b413bc5ff09d61c2c20882a10e6a138413b870b08220a9c15082ad0c12181414b85310c2218644f389e308461d1c3a88fc30b1e093c5484735891a278a13bc2770bff1044270870b054e233c4248aae84ef13ac20884e10e160a9c15082972192437c2ff84ed21be09dc5668b3b159509de298861104ee108c39a45ff8a62184457e8b09084217fc27686fb17e510462758410952f18ac3068a858a8a4132208c11508220c1c87a8a8494f729ec01b4a85950a10444f44a85950a10441838f3b1527230417389fc950b10440b08a7916451186733846094f3433408a49078bfa131a46fc61114f1104620889070e16237c424c4f50602393a208c70b0822212424684eb13c5212620889ed09d6241c20889e3109213b44f04a8393ba2a0617388b284ef2bec575842704ed29e631b8a6a91a70b9c4694907860e1c2c208890709c22aba483c4e113cd237e18388cf85ca2722385c4eb02291046866811508221c2a399c4870926244a208c411039e0c1c79d89fb05ce22fa385c115060e3cec2d7c9f705ce22ea08ac16101d204545fa8ac5178e2fec30985af052e0a841538b2716da0c0431084e117da108c5d086b99d1a1ae22d7c0e902c204545e3861317f62b145fa84e117da108c3858b2706021d145d086b90b5e1ccc1838b6c8e173cec183892516da241c3798fb302060b2446f8dbc822b05843858ac1022a2c8c1808bf70a62184427090eb0e8a1ccc1838b688e1704540b088cf0c221c2c53a8ac70a6205842708abb084613d453c4733853218843994a79860e2a1414c86210e6b3e546f5470b919e045439a82a7052e0584308870b06021c743b884e114f22fbc5b88a7d89ea37aa53cc2210c220c043a587250c8e1afc160843d0a62364c3108b6314fa2e842d886b88e1705843088b2b15b214c431084e1163a108c27a87330e1613141ca84ed15f11cd6467811502c21844270873516562fbc18084f50e3a1dc418390ca8e6b0c1c29881610c2229e418082210c8e1d7c3a586bf0e0e1c9453e825115aa2d8c14c86210e6a0b0253ec2210c220c046c54a7982c203a456c8b1d14f2237e0ce88de94f313d429882f904a23c5c4298b11072a)))) (q (q (q (ReplayFast.packedGroup 6 0x22260468b6b1111328e04687970f1e0e545b5879c9927023c044808b1946324c67881cb18993256044808b194a32540e08c30a08f1df424887b4a06f2184248879c9927023c044808b1946324a818c3010f4d40b631b86aa8f371e6c248885ea0531aac414859121b6208a3c3c7870d55401e80386aa90230bec18087fc8f17006c016823c8f0f0c1c408878705ca1e2a408c2e91021406635587cb200f0ba43c04d8b9f9a1aac30787ed0fa61f1412982fd1b153ee61478fe51f431fac7d086aa9e6f1374015801b09c204d23d9c6110f6533a6047808d200d327630286090b05323675a85c68d571aac3fc4c559f7232320e2cc5519d2071464e46ab8182163c3d4808d01163cdc82441a1833e06843555013906e094c4414ffb84a620dc1ca88329ff308dc304855e99df3cac7d24c9199de32427f7c60520c93f9e612855118553f8e26d851283ff07040ff4fd780ca034c7234f2b811a022c7954e9582f23a547d64fd5885e13627e6c08d011e3a0a7e5c26101470a1406e80a284c736bc6f3805904c53f26182871c9f7b14740f282009f6722cc84888c89f3338bc7044247840a091a5a1cb4314993e561f8858281bf26ac087897081b7037c06d838c9f0f188417f8e4c9c833ce47208fb49f0b150c2e2426384c2098c11d4f7f864613441d74f7781e600da7b5c2e103e62c947fe815e923b137448e4f299e52424a7abc60d0b1a37f47ab4f6384ba0be27abc2d3049d02a602980a89e9f08c48134bcf979e00da43ec87d0ab13d2e2178b2e9e8710a47a0c62f02ae11e2791c4f52049370630d84f31b81118630f84610c9d3c5e26d84e7036d2eee0258bba9e1710a47854f0d853a0bc22dac5cf0b693be61f885de96d7150c5b54ef38bae3b921cfc39f064d33b610582d9049d329e1ed900c9943184c38e48878b22221a624cc49038a06fc62c4c499892072c6764c91992230b264bcc33192e07046534c91994207046484ee18396071467a4edf94b22aac4f84ecd9faa032a606c16f030206146064ec381da051a75cc21904c93aae25f81b69d530c541e983489d1b05ec0be90189d1702140418c469cff0f441ed8c709ccf078c7334e7583c605bc733ce93028938f6027855d0479366e0fa8d9a9c5f084c1274e1b84723a9470bc29f00b20b1a70acef7069217460078015048113ee2e884fb0c95382631583590b1937e60ab81989bdf13cc2914dd7879610026d4cb03006e04641634d6b821a11226afc4210906350685584429a6f184473685f32209306e09584b108a12a7e0978da691ab3e5432748d1953e235424688d091b72a9c560848f11b52a7e2498491153d1c2e2e7870b1f6921e630282c490d3150c2c24855886611e2415c2ff0e391b2e2e786191c123ce22d9d0c30b650c5e02e83168a431c5c3b885210bc6192a263c6cb098d206e0fd82ff1ed11cde2408737226e407a40bc2371bce0992407c3cd08b23aba343c0e300ce07dc343426987a63e1a10dc26904ca086c2e1479f81ee40da3cac1e7028d1ba60f58e3c8d6b16fc2ef463f8a7a1712292c3f90a49116e3348e3880df203c03787c905d2375c3bf406f8fba203c03787c90fca0ba40818f3f0fb212c43bf40cf8a863bf2037c0c7018a144c01487e500d2019c0378197019e116c31f90210f3d18fe2448c0488b718fc43c40cf80d2019c0cb80cf0f2a124c60240cf80d2019c0cb806d00d6121c6028817183634dc67186b50dd100ee067803b0d4501be012801900de365c09c406fa04201bc40d887900d2019c17481990f2901be26e882b2042031c06285130fea306c30f87e5018a01b40358069004a00642438d5f1a6e338c22d8d4100de06f409981b702ce3434714868b1c3239fc12380ad000e1a8a037c61f0fca121c0358d3700d2338c0368d5f08b6350460d885502da078c71a800500dd21563f284871a4d20c61ed82050ec500a601487c9101e1e16174877e8ef70e442e1402990aa1dec3c28da9101e00a43f28afb0b1e1f644188d6b084621a26b5c421106100a60b380c7018a144c05d806d00ce00a400c84b109d230746af84eb074e028c6b58c81062a0f4c01d80cf1dc121563f2880f0f0a121c3ee477b8f0a203c3188da9018e031428984dd09c221543bd8025003204ec6ebc06900ce06423bdc025003204ec3bd84bd1975373e0d18e6e9b8b12c40c94da98f0a1f7427c87e49b2b3d1c08181909a8337dc1688460906301b403388310ee21ddc37a871b0882350429048318c2e193a415c7e509f213d4434481789f21e52407d0210fe91e1603480670c4e18bc3c28817105620c4171880f0f3d205e3c2862f0f9201a403382e505d21e24407c49f03311e1631387e500d2019c0128019101e36544158817091a365c3c281391809365e0348067033136564078d951b2e18bc0348067033243526cbc2e91b2b203c3178627106236548088fca9b2b01a403380250032066409c480f8c5e189c407882b10620b8c254879e901f18bc6ca880f05ce12a43c24d958c5e0b9417484a90f11363631790128ccb19940394d879f3218e26c1c45d0e7135be37a901e9aab12ec6f84d4186520fd41c44d3186763f6a68ecda70479128e31384a287ab13c41ea474d81a21d3266dc61521e518a63148160998f00d47bb4cb980c238ba65bc06120511d8e3b190088e73) (ReplayFast.packedGroup 6 0x40e2011c17d1d1a3222000c023051e163c11f878d1f4a00043c78df509ee04ac3968103012a1aac30787db08461e1a3c7c023051e08fc00d802d09b11e3600d802d1e563fe45b144c3885208921ccc35d0ab908fe3c687c5012a008c35587eb0f1a183c047801b011a00b4045839905660884180823f16d61fb4298878f060e1f4c14d82531a5a33dc26186331b251e3e17287ce87330e643e5478d851e008e0118fa08f0f18dc78147839022204c17e87fa8efb0cdc2b246658226111a011cd31012a00042c7877d1fb63f3406180c1004602e41af86651d9a177c82c477d811a3f6c061808f0efa1e0c75a90588f073f6c3be84bf005e00ac1b1835908721e0c0cc82d71ec11e0e316808d0a76030c0478eb50b091df6060802b005a093c332836306b205940cc46658186023c0468eb50b0d025600080950cca04ac27b4665812a1f8c1cc8fe500021aac67784f71bea040c33287df0e5a1f6c307842109063c0a396cf2b192e1ebc17e87a68ccb0a7c2178f608733006c0168cef1f720e6204ac02b00360254332813b09c21f8a37fc6ff1031199626e87e287fb0ff4181903087fb1eac18287fa834f069c241848d10dd069e42b848710b902563f18089011607743558095034e3f341fe87ab104e323c64985b10cc91bfe241881c8ccb183c30c828f0ff60c1472643fd8a9a1aac33280890116077414782e50f5a0c1c1fe87ae8ccb0a3c26e86ab0c1e163c6478303205a3efc17287650e8a1bec6e586650226445483984428ccb20044178253060e20d226cc2372241069e044808b03ba1e9426e81a70f96044c3ed41a78f9602540d3808d16d61fb20d3cc93191e137435585b10fb60c0c307808f011632843b287450ee21bec6e581a7085e2a9426c45b9865642c20d3c12f10e242b41478802825f10842418442812b1374044808b03ba1aac061812f1d6602542dc859110461eec0d3888c8b73022404581dd018620a444b87bf034f323c6498113034d09560898c9a825f3f343f684dd0112022c0ee87a51926323c7e680c30b621f2c3ed8113025d000680387cb0b72000480c8f2b0dfe20da0d3c5b1025f177c64d40018056006c25f812f00023b44099412f825e3cac3e9412f897e069c2dc80018112022c0ee812f1f9a0004803902904a916e60d3812f0a9a3f941fec089011607743d287c5193e41320d3c2ef025e00ac00d858f1a6204e4813812f1fca08746c5412f80023e8204ac6ab10c6164442f400181120234045800103ba3cdc04a812f16d6220a097c6ab0002022439684e7012a2224795808b03ba04bc081860f034e3f347f2883d10c21e7440482fd1fa1069e0d383fd0e5902563968095034e0ff613783fc834f0a3c3e240958002022439684ed09ce022c0ee812f1e563cdc08186ab012a20d441b8839034e20ca04ac00101121cb42768fe509ce022c0ee812f1e6e040c3558095100a27344038801034f0e5478240958002022439684ed09ce022c0ee812f1e6e040c355860f05fa1f8c04a878f10863f44425409584a60bf4044808b0d56183c047808d072a31bc67e8095034e3bfc047808d072a34440448c6f01a201fc2dc852f0a7214dc88f8dbb1832017c332472d9da20006803808d00023cdc39687ab191e0a3c3fd87871026094c5b588268e5b000437fcf3709ef369c67743fd803600b4677839984763b22000c00107320ff437f8f2b051e1f1427b87b70f5e1eec3d887bd04a60bf41ca908889ef325c79586ab0c1e1d2c39687c50fae1df4440883b09ee22323bec7e30fda3eac3e944f784a613da37fc08d16d50ff600090070056006c046813316d609521ccc001200e00ac00d8fcd073204cc12a439987323f3400086ab0c1e3cac7f283fd0dfe1ebc3d887bd0f4e094c1ca82fd09c61ee43af8f190e0e17e47f646ff9e56023c04586ff139a20243c187fd072a068c67881fb09c6201a37fcf2b011e022437f877d012e1e4c3c6883d072a31740fd84e310711e4e044808b0346094c621879d03f6138c444477d9066094c42746ff9e56023404584f710661e3c0d18ceb03f6138c42544f7811e0224046808b012e31bc6238395034620f21fecf2b011202343cb87b7108e201404b901318ae07ec271887e87333f3400090070056006c09a82551e563f941cc87b7100a404c6474399a00e000400d802b026a0954795808f011a0e643be87af0f621ef43d3839504a632b40bd8d1087333cac044808b191e324c651839910c2213c41e8809021a025c0d18c2087333cac7fd86fe84ab207c3d58815104e0e546494001a0321aac04780890056006c20783c709d20ca409a833700021e6c82386ab011a2dac81b860f192e1d2c3928f73043a0b2414f8cee8003023c044840f078e1394274801b005604d41d885e10d5618c404582550f2e1edc43f885903f604346048c93194a308c1af8379097a034c6488c0708a600047774255811e02241e3801b005613a409a858f0be20ca479584e507621784355863101161ed46048c8f19260d7c25e8c9108a60f4c18a82690daa391437086ed0732325c12a879910ba0ff40868c9484ab1aac307808900fe022c38e89530e2e1e4c41a8dfb03f6206c0d1825509ee3f5c6214c979e560c1417f8fb90ff91ed62e686ab0f721ed481c86f317b63c8a604cc09192d41363f68fcd0fd5)) (q (ReplayFast.packedGroup 6 0x15b42bf8c2d017a2c8c1a58c07180607dc6048c34981736cc0a54c0987b2308c06a8ee31cfa30ac33483710d4222046184c07986e38941bc804f227a3f9c461434b849e054c60f888d049e054c60f82cd03be052c3468db10dba19a46038c0300ea00241a54c07849e054c0f84b238afe30b412782cd03be30cc5918153183e11640a5868d1b621b74334834b1d2e0d340048c2b079a01d4618837518052c8e2bf8c3303e607dc60f8475186a115c45e4aa59806077c1058c25007e07cc0f781f71846307c7b38c3501aa115c71c8e1f028d254e34686dd07b9236e0b98c1e91a30604611400d87b60f440068c2c87bb11741a641438b9a0b3405e824f1c5e082c6148c25010a0a241ee81431805217613f8294861b382c1868f7a8f770d7c615446585160f241f683e107ce30d46188c2f01ae1eec33a43dd83ee308c1ee8c34828700b400f8e25028630b41b683572151050e00f8c231c4a084c6148c3905120214126820b0a8e00c41a283db02860d344688c1f03e640ec42c8571070237f4618846501b230d40f2885c91a3059c611813f03c632dc06c8ecb1861050e018845310b2307c0a1888d88ba22260fb8c348287309460f84591866117461a8203005a009c06583e307d230c4617814318060e0c3fe8c3682870c54032803f1c7e1d6c36a81430ca920461098c290416309401680270afe1d544088c2c90b307cc0b242df80020b7c61480b5015a163c0728e570e860f7c6168c2f062a06346018e2f10130b6460f8173101106361098e2f031a07c216fc289187203941f28e5683e3307c611885901c230dc00082cd00d618b416f8e2502ce0654846837f06da30ac6188c2d06220f341a486d91b6238a40a58145184211740738c35006e07c42a28f950f3d190606c878f0f1a1bc434642df986e013c028913d00a2013c7f38c1f184605bc03c88c2831b0dd40728c3700020b5c16f86411112013c7f382c9227a27ac3d48a590c6e0ba4619818d1185222616f80e500d60da47128153029e1e7c01b83e50a8a160a320cc37003e085c1058e251fce15840c68c330c8218dc52c4883879a00fc402866d0de2198c36980d7110630e42f184031dd638fc61783e909f230d2441c3f1186a00fc40286690d42308c440c0d703023ef2437c06b05ae183418d80fb085610e2434c5e30ae630da401c36f186d1ff62f180e10ffa01448468e248ffb30ac18888028d0f15a416d82d30c1a0dec61583110d0e308c1348c2f06921b646d887fc86cb0c541a4414d86da30b2006c3651861002e005800d029921762298359185a0194740485983c6211e16c8c1e8eab02fc05e80b90eaa1e7c6014755819a00fc039866301ca30c43aa883b879a0f4461688358afe30e23aacc2301ca30c406680bf017a00fc0428835185a3bac40284530cd21a843aa80b1051230e42bb857d1076307c0b6845d186a3a24289483b85b2059441bc0f916451d5602f87550dbe307c0f08c2105b23d6a41acc2301ca30c401f8805043a198c335866d1c4e1cac3788829184e15fc2b98c39186e178c2ca8fff1fce0d7c6194829840e0a1c122482782ce05b40ae8c1e8d4b114c22e86a49047308c6018c33030639f240fc1f7103b3f8c28a481b8486309a344c5ad04d900560098015028e1a2412240118db21b6c6d88e19028e00441224815811e00046178c37070230c41b7826918591e7e03380e101951b46273879e872f03946188c23019a02fc05e8c2b1ede3884331866d0da21bc41cb83ff097e145c28e850d186920261a48e991cf90f2e1e5819b0796300c05780b502ce0b344048c31079a0f446168c3906be30ac2bf8e21102a309a404c3c902ae054c1b28c2d07b2202461a48159c3a0922409c2871c6630a2404c52b0a250f2e1e58c3106d21a1c61643cb80d20f2c617808f079e0f4461a8c3900f632ca377c31b1ec909a606c831507960dec7b782690dde078c60f818d18663ac437687ad9c8a0d22377c26902ce0dec7b7880701b20f2c28f8eb10dde1a8410042698f5a30d41bd8f6f1856038406c83cb07063894619801d1d621bb47228269101e114c60f81f502bd1eb61bd8f6f01b20f2c28e83ff0dda391440482688d4b059460f422787a230e2024c02d04163094070801f06de30dc1b18fe71cae30ac0248e2502ce0da41b68203102609bc11386a50d42077c6188c33184603643d6481386de0da4700857f0be1204665991268d0f0f643438c3490131154403c3831865201606b807290073f9c7ae91190b2920061f48f7e8ffb0b341858307184641140f1816f1ece05123fdc08520551ede00a90088d0f0f4c1e68c2f1862023c34346738f6e19ca3e9c42d14bd1eee27e84028f6f000c0068ed28ceb021c1e586748f6b078461147af9c5e30a23d6c51f04011eae00085e30e8630c23d3c2c51b4e1e9602c81348f3712442498bbc8a3332fc28c8cc28f331e64609817319811e660c38c0a8f2f234446d47798c5e11da3b0c761196a0edc618476187720ecc617467181ae1d8435544f780fe0a242d883d70ef219c204cc0d3076a0f2c27b80988f27117451d478f83c611640a5478d879a41523c3c05d06851cb602d813a8d570ecc6eb4673851619d227bc67308010f761ee8754812707dc04944cd8bae21a211fc347196e004c1a7417d83e213340dc40959e7a) (ReplayFast.packedGroup 6 0xd22136c0f71842020c00483c90b02309c03180b70d26392c72280e7006230bc333826d05de3eb41ce4667985e0f24041800900c619fc3718e4b0cce39142d6831309820e7661a83ed06ca30b2189c3c9073a0c541898c2d18560d8c1af882283070f24073803107de0fc41f58c2d186a30bc2608fad062a060a343c0250056003406687bb01960f9461845bd9d0a092a2c0c2d9073511c62bc85810c19060e1ce82ef0d1100260188183049e16f461c8471185a00240c180b501ce003416682ab0aee17741488b1f01f610dc60f8515186a254c37445bd8012173477281830062093c0048289185217042e68471185a060c05a80b1015a039c16682d905b6307c2c185bd18060e043438c308b7b05cc7718145185636c482986691cf63092238c1830afe30e40c18031049e00ac0068743186211c461783e700120a2461485c10092060c05a80b1015a039c16682ab05b20b6c3068c1f004610dc0a2847b0d1a21a41d88ab088e300240c183910afe3b921cdc031049d00260c18031049e060c0048c39051230a41839084801300241f78c2d07d630bc18a83f1186a060c05a80e700660074012802b06921b54347839b05de41b47d6829101fe30821cdc00907d630bc1f88c3507de30b40c180e7001a0c3c74882cd04cf3ba460f4009830602d40568033003a00940158031001a032c133826d18521e7c6018c230aee15fc3aa8c2d184a382c1668b2705b220240c080ff183e00243518c2084cf00ac0128183006600748368267052315dc5d8426780660bbc0c180e7001a03ec21b80ff0866307c1d78c21185e15fc6168e950a2a30d20c1c025005600c40068c2705160a1c61c8c290d3a060c13382910bbd060e613828718521a7c17b80330056009400e906d0d3a0a2c61c80310b7a060c61a881f086642dc23881008307309c1438c29051630e42df8c2f0b5a1a7c17b8c2105de0034015869d0f3e300c0128c2308ca30c405a80e709823eb434886950cce1b8c1ce839b00120c547b78c2d06be060c619469f984e0034015869d004a032c1438c2900620a34132469d804a309c2328c31050e30a41458c39015a039c018800d07e230d434e830f04da0b341558c230b7a147459282dd1cea307a34ec28b18720fac61783ef185a0c541f88c35050e30a405a80e705de0bdc6108fad0f5a1a42232c28b187200341f28812848b0a2c12286af0de2119232dc3d107b60f5c6188c2d185e023c3a145018f7638e21a5c51d03ca13c46168311079a1eec1fa800d06921b6472287110dda1ab42f18c37070630cc29684550a02174c25f834b0cb602144368c21185211d417b81ba89a7023c00683e90f3e308c6168c2b18060f343dd81811dc512661f7800d0f3e0004401418381aa060c71c44958d5e389c36e86630692002403a437f87b601941448085068d0d2e3dd806506f6308c61581e51c910d1e3dd8c2303ca1a74440425b852a09bc2e68569068a0fa46178e3f0daa1acc3708571068e30a414485b10d021d6c12d82ef034a30842698f56868f0fa46178e3f0dba19b43dd827f1d5a309212ccc290406085e144825883bf32dc1a7414d88b208fa024c79f001b0dfc618800d079e2222006c37f18621eec0068c2703be308c10b81f303de07dc60f8c211ece30d428e816f009230cc22b869f068e051c0e1828b0d1a1b3c24c8495194218645ef40498696300c024814c8ffb05c461946839cfa198c3418e728f7703646114739841a09fc13340498f7622341bf8c31184603641e681ef184201240b78c7680930dfc6188c2303ee30d428e83cd01b21ce460180491866003461380c905160a1c61c8c2906f20d346158e450dda0ffc20187610bc21ad2024cc2306fe30c40ef80d90a3e05c4749817100910dfe1bf87bb83e6307a1bfc37f0696300c3dd800d184e04fc16881951b76091c612437f86960dfc60147bb8d5e1b741a58c0306fe0da41ba8c33185a30ac74b845508b230d40fa8c1e8f2b0d9c616479384fe39e21a5c34b0ce70354611434b8ce630b43c9834b009119ce46886728f2707cc46d46738ce630cc3c98e210f751e4e0068c270cc61a0c0f981ef183e39cc610467383ee30d473e86630d0607cc0f78c1f1842115c7b38794842f020c6094175851619ca0a1c21904d901260ef81f303de07dc60f8f67206630d2006c1f3183e085c61c804902860032024cc1f1846012440381748093012461688110ff901263c980c9009207c23fec175186e1e4c0f88217187202f400f820b1c4a06541bf87fd186105d63c982cd101e307a006cc1f03be300c4688c2301aa00346198c0902ea0d2e6d886691cf9085e10b881106952a960b98c029023307c186c16f1845085e60f80bd003e085c105830d0f2638941668167032a203c2548379180e30dc2b08fe714750c366118c03183e05b40068aa51865003660180d502da003461c834b0416309401f8e390cc61a0c0ef81ef10223d9c0a3400d980605b406a81df001a050c60c8003000a00fc65c8c2505120c346144c1991a203540a186a3182707bc6104c099866115c4444c0786da22346164793819202f41278e0b003e01247128c2d03e6307c846819509520e0c61b913d03ee3f9c3c98c3496471a3436e834c900f05c4403480f98460e0c1bd836f070230cc6158c2d18621e3c6d9880e8697))) (q (q (ReplayFast.packedGroup 6 0xf6c0008c230f1a1bb47228349069a0c5422a8c2f186a0fa402441878d5630ba057c357020230dc0008048801f0f340f1817108b202bc007823e815f05c40574101984620540c381011871061e1c08c311846003424c80fd185a09a4617410186f630ac1c08c3118460dbc616834b04d230d42698c2e81fb0fac3cf40b7984600340f281e1186a30841f486d109aa1432057c1e308b2077a055c3cd1c5901c60f5884680c714f42b14007986e15ac616856d184e0e04601837d06e630cc6158041062200340c3905f00ea307c33180690da600240038348802b0b3416c8249184d004600087bb186200343a18c2d015e02b460f88db0022117461a8e9b00d6309c16884950491004646d8c1f00021eec618800d0e8630b405780ab015a018c61a8e9b00d6309c00a80110691018e46d8c1f00021eec618800d0e8630b405783dd0db21b746d8866d206a001403a400b849e0b6460f8173001630b4006831100c630e432d86731dc5018e035800d0ada30dc0318001001230c2031c7bb079a2022005c24f05b2307c169862d059a01ac001800d0afe15cc1908471187230dc0f8865b00021eac6018743006e05cc61880390f761404351866b0cda308439586f10b2e100461983b106be30ac3b083e709ae0e9a004c0e51cb9001e0478001185e30dc1e98794800700cc0038c2d01fa308400183c907b20f4c1e68c35185e30c426a83a7081a4102001c007185a000c613800b186a02dc0388063183e00240c181a880e3002c61a80b700c6307c0c18063183e000c61382d108a6000c6138007185a018c60f8061001201c47258e450d5216f2038c00b186a03f46108025005600340438c2f07d2135413b80ca8007000c0038c2d00c6307c073803100e2300c1a686d91b62093c16681730291000e0318c1f000601c455240038006300c038c0fd184203fc0318033003a00940158031049e2c9c2b481f08007018c60f845300e2002c61a80b70012039c0188003030619e2001c00b186a03f46108033001a021c0018c2f1c720fa426a83a70cda14341d886f11d1d01c60058c35016e03f46108007185a018c60f800901ce00940158031001a30c41f18c230196078c0718c0302da01c42298459186614ac28684d5185e021c33c4071800e30b40048070816f0094015800d019a1eec06583e31861002e018800b184e02dc166824e816f018c60f81eb000e30b422e800901ce1ba434686dd02023954007834e801702dc0038c2d00c6307c0f5845d0012039c080800b1ca906a677b85d1069d03f60d48c3901fa309c0318c1f03ce0024015800d0d0e09043cf8243180509060d48c3900c6307c0f38083000e30b4030800907920fac1f8867f185e30d436e831508ba0d3a0d4c0fd184e018c60f81a905a204020d4c063183e03f461382d10351089e71f8c2e8353001c61683db00c6307c0f380090106018433f86dd0cfa386407e85bd184d04060038c2d00c6307c07380250056003406687bb019630c41f183df186a3ba461740fd833a001c6168063004a00ac018800d01fa093c16682ab020210dc21981a907920f640658277186906a60318c1f03ce020c00480e7061a32e207ec007185a018c60f80e7004a00ac018800d019a1eec0658c3107c60f7c1278c35185e0b3477440f781fa03fc23840b780c60b4460f4007800e018c60f80b7000e0b341cd40b785a2309a003c063183e018400480e7000e0f241f683e707c20fbc61a8c2f186230e40f580870f7619fc72a86f108ae30cc1af836b185630dc2f186aa800f001c613800d016e196c41a40078352300c07b8db10cd21a2c70c8007015e02da0d4c369186202dc24c8226800f00240398007049503de0318c1f01ee060e0f18c2281ef018c60f80e7028a2a941b687fd184502de0318c1f0012039c012802b001a032c3cf80cd1806308c0b681e3028a32e46d8800308b5018e61182411872003432d80f7184207842c08c2700c603dc6108083001200ac012800d0306032c066867d0e2602dc34982dd185a09b46178241187203ec07c80e700661d743fd82cd18520c3c17781a9097e0ebc2d685c10baa18343d5856f186d0b761208c39005600940068183019603342c08c2701ee308400483db05b909b61208c3907ae00ac012800d0306032c0668581184e018c07b8c21010603e400480e7062630b4136815908de0c3c61a82ef03d2388c7d6426d848230e41eb802b004a00340c180cb019a160461380f718420024073826d103a30d2120c00d01ee03e407d839d048230bc2ba8313185909062dd85bf048218321cec18301f603e40198575185a0c4c7c18c2e862700ac012800d0306032c0668581184e03dc610800907a60b763da8e1484db018c04181e90eba02dc1668693061e0bbc7d6424185ba41220c1c581184e09b40c18c290792018c07b8c21010600241208c2d07da0f9c1f78c35185e30e40f484c11dea16c433f86630dc60c4a120c581184e09b40c18c2904120f2407b8c21010600241ce8c3907e230d40f48240873b08241e480f71842002480486af0ff61b740f4839d186a0c541f48c2e84db1604343826d0ccf19cc601426d8f7630c41f083810b0d060e07b8c210f6a0f242c08c2700c603dc6108083001202dc33e8e4b0cfe1a4c70c8e450dc6060c61c826d07ce30b43db839d8792) (ReplayFast.packedGroup 6 0x2eba03bc86b17ba21ac2478bb680eb01d449189110902246a03ac075059e243203ac48d121101ce0398cc302e63052039c18102de303a02fcc0d0f310126182913480830c146c4403f84a60a7417e82f08073120c889401584c21722008c22f02620b22006c6131575002e579864a8013037402a80a509da38c2003ce0b04160a5470d83c300ba369c11b4005878e137c6db400380060b340088c27000e382c61287550f5d000e0088c27000a001c05d80b90092300c001800918521d541448c251872382c105857d05a6002a004c011184e002460f80491806308c0b68007019a000c0068213002a30843518039007e309413f881680230014001800d050e30a40088c21002b0bdc7be84e11bfd00460048c1f000e01246018c2302da03343414005800a02cc0048c1f000e03340248c0301ca30c441d881a801700440058c2a800b002460f8049180605cc0048c1f0306005461380410012307c00380cd0092300c02f8e11000a00fc65c8c2500e30b347054041800600340428087010630a46178c2105ee133c6ff40158012307c00380cd0092300c61181e30485004610586ee801301246018c230302010461380111c4e00541668e1318520024317800718460394618804918060a3403882651d72080c233824b186602c403b4071860e0052020c2d9002b0034001815d0012012400a80110da6001c0728c310012114c1e6834c802b066c2348c2c8023198c0038c23019a012460181811cf900260048c2d000600340b2815f0796059c1668007019a012460182d9184e39f43318e2720cd0026001800d02be00240248c0302ca0f2c0b3800706be0e5c61780b71856033471086631c4e0b3416c82d5184e384c12381751852309461c8f7b0b7e0bdc82b4009800600340af80490335001e0048c37000e00442b98c268023001c036800d002a30940208c29002201c4617808f019501c600a8c25008230a4008800700da002461b800d0722032c2b3856b0b9630e42d887ec80230a1c04280111862001c0248c0300be0f241f68347186901060088c31000e01b40048c370092300c00686d710ba414c1f385e1185630bc0208670802b0044618800700da003400a86631c4e20a48058c2918720fbc36b40158092300c01f88048023001c0048367186d001e0048c37185a00540038c390022309c1b98c2b062201c2008c009002a001c61c8011009200340358ecd1cae1b5c674808f185230bc2d882d90322008c3ce407187b61d8c4188209184a1e4c6144015802230b40068c31002a30bc0388c290dae01246018e3f0dba19b43dd90171cf901c66168049180630c400a8c2f1c7e1b6c70c80710d4e309a038c251185a01246018c31002a30bc71f86d50dc200440048c37001a01ac2b48ecd0ada395c2e583071872022c14485b10d0230843ad81a5107900566188015002200340478e57184e30b403a8c3900e21ad46144071879a012460187bb050e403200ac011001a023c72b8c27186230b40048c370bd601d461c4011985a00240248c030022309c6118015186201d461c83f100e630d403886d880eb0a2c03a40158092300c61180d50792031c061805f000600340038e9b07be119461c8c35185e07940438e4b1c8a1aa47c481790d4a005460f40758092300c3dd8ca680e70124601800707d6089c6184011801230dc2b68c390ae201cc147826f07920124601801118621eec12d8c3506fe30a471782d9183e360c6114011818e030c0068e9b07be30d461780fd002101ce00483c9186e01246018ebf052a30e42f085ef18621eec3298eed2012309c0398c25007e2014331866d0da61bc471f8403185e0fa461a851d184501ce70585991c3501c635088808023004433186b10da601c40bc884680e3093c717825880230124601904318450026004806d00d601a42c78fef20fe002403580491806309c0348c1f02e60b440c887888013002461c8001001a00440398c268023002461c80010b1e01246018003001a395c1e48357185a32740808c3107be0f8c16f8c2f186a0c547ae86dd0cda01c47058c25007e02bc03a801102ce0572038c0491806021c038865705b20042080c0491806000400187bb015e3094705820b0c5a1bbc61580ab00821b743368804815f0124601803f1dde30bc1ef8883186101ce065828b00020124601800d079201cc8068c2d0e860fb41f38c31186a30bc2f18675048a07a41048c2118520bdc7bd8205184901ce02486668013000400680cb001a00040048c310092300c1f58c2f07de30b471f86dd0cda1b6c70c83f1186a0f243dd80af184e15f403980fd8092300c0018005008200fc6158c251c16082c37782cd05ae099a057c0491806000c00690671cfa0b344138c22809303840578c2d009230e40808c370002308c033800d001203f461880cb185e1eec1e683f1062a30d41a481e50a3a1b6472286a10dda08041ff81671ede01447124049815e040461b85cd0002019c00185870092013c10580370a8a160c0c3c62d1c1501262e68101015e161c0248c31031a040461b804918620dd461280af185a0f6c615831106921b5435980e30002003461482071cae0f7c2058c2f052a09bc10b4049809230cc0578c2d020230dc2f187bb18460de461580ab0696391461a86ed09a6061a024c0af185a040461b85e30f76)) (q (ReplayFast.packedGroup 6 0x1ac02781531c1601fc1058d1d01c2001c13780ad0aee0a0c02185e103f9010e0338ca918c6347c0b880431dc202620a9ce0b00fe013c1058dbb1a3a0cdc19880e1000e09bc056828304820d8c1bc809d03820f3419480d903fa17842ed8b6b075207fc28084030d5a33946bc851702ae054c28941ff8dda1bac722866f06ca32bc3a68c7883fb382c027820b1b763474198824100ce42340a783171b5a3ad20e0cced19a9061e1ed8b2280d7023c1f583a70ad601aa0b8c33101163fac07f8b268293116459140ad80fe112a04ec37900fe04fc0ca8dba80ff01fc70582ab009e082c3418dba80ff019c105831703fe382c166814906f20d8c1ba804f05b638940b3818708e2022c03f8d5b1ace0f4c0b8407f815a022403f808b009e38940b381ff1c160b340a4837906c60364260866b04de0272056c0890116013c712816703fe382c166814906f20d8c1ba80ad016a05c46ad81c104de13020b8c1fd0db236c40b88e291a1d07f61a6836508b235b20e0c0ad013b31cc6ab8d07076a07040fe809c8983022c0278e2502ce07fc70582cd02920de41b184c11ce20a5486d81230bc21a24320851f1a0e03b473346898112022c6418d6d1a1e0ed4343c1c10f6119ae0f183cd001e32e40768d0e85b7013c1058067017218b423841ff9c1605241bc836306ea013c105806705b2338466a866b079a0b6c1698dbb1d76059c6208683062e1bbc66e808b06ca32f436c86a103fd1a0e07a81191ec208f2340c18901de38dc0af41499c160de469483631a3236ec0c48cc508b2059c1ba8d23079a013c1058067059a18b41a686d91b62238c0a48cf501ce022c238c6ef1fd60b0c11e444b8896082c0278d1c800b382c105804f000a369c11e844ba0b214ec1b1855c800b3aec70587a9051e0b4c3168ced19ce082c02780671b7609fc0c78f851afa00146b1858320b211642a2858b047a040443988750d9621ea002c18f1afa321c695820b00ce0da41b1835306b211c42bc8d771aa2001471e834f01ea112c28f83b90872136c425444d889a322a33ec01507d63bf233cc2ff05f625c233ac54b04be1712035c06b006e093c21b8f608ce7167482c44d389a619c677880448cdb13fc58542198cda10a42e48219078a0f72336c5490a960f72335cce50a3e3382026c067009a3dda334c2fb1291199e028834288ef10bc23b46638a920e942e5465b809e3b5232bc1c71941194e1828a888c97192c32988f3090623b2329c48509222d62325c8eb1682122c5a641bb837607722f5c1dd09c22d3a0ddc4e10375179630682c701ea1bba2f1c9fd140a12344fb45d58c2a3c3c0eb45d18c0a18242c245c183f6123c34b45bf8c2220aa2dec42303460034781851b03a116ee1fc85e889ef12a40ab84f7086607c22d8c5d7133116962468fb08b37369411e40af815e259a2cbc155032916061f583a68afb0d6424c44f782ae06546fc804d02750e665ce911c86cf0d9c1cc44c78346108c2638e5e84b7068c12d41e18382078406884f6815f02bc485811311c1037e2be80df021a042c583457d922222bc08988e88adf173c143456b8c120aac88e41438c0a182c0a1456795ce0bec18189908a570c0c17f8ade81f303e442c445f9316117c4b4450d89ba3f6222fc98b05fe2b82139c61b084e13cc31c827308bd0f7608d8129006d07fe0f081fe83e318ac0f843d987b20f72007c0d9001d05c60b8878e8a0303643c644d78c3e3c2213dc30104f50f2e25883ca89ab105c76c44d3879a3aba260c04f1d49126624f8f42892b126c78f41ed81023a2a0ddc1ed037511be0178cc688d3019c634446785562c92209c4db082511966da85c283ff03440ff41e783ce3b0a004c2830011116e301906288af176c1ab8c3e88ab0cac2468f288883107c30385a50881103627c8bfe88030d742c343d79cde070c6f743cb82520cf422843af8a763be42c1439d8c263c0a1cdc1a30d7102de30980b6872f0d64315842908e50dfe182874486fb168c7a443738b361ea21b6c11308910dae3158478869f36a40938da684fb0c1404b827c869714f41a3c3371e4d0c865a38cf2862b14ec112431388f203bc556430d85360bec16042df95520b120e6c70f0e121d9438b81cd0a4506b614f81ac85bb12344e742d782ae380c0998af517210b5671785c485a30a743a342cf8a5e17cc7e385c4856b1854247810f056a18540878ec6856b17f4781428b9aca1722143c73b0bcd09b61ac8fee84d3182415582a92239099e3bc8ff102b23dd212dcdf704b31dc43648709120e0bca125c30505fe2a3a124c6132229091e61d8ccc803f007c0188134848b04b408e8a848487137c1d783c6848309fc0278f7b1bce39da11fc47b070e0f7c1d342278656216a10bc0f521d9084e14f8b6d14f5082678082310ac5074617f8f0f03a1081e07881b6840b014c89442019a360edc62f41f189523a8a0f4c03504c90796018801d047506a61308284834b0fe42f240d5825a03520c6cb030591060e195855282f314ec2ce8b1882eb150c00f82b482db385c764416582ae129407e824d1d920404218835b08f10406080813380b2013c0cb4101806e046468e40fd853e076a072c359201d03561178f24816f043478140b38066008409940af814a268c0858afc814b0434087896680ef21ac03b84910926) (q (ReplayFast.packedGroup 6 0xbf417f895a80d71824302860b20021622032c4b10256369c6ee90111f4a376c305806500d501c653b830512e501ae1e58da9065e091a032c2a31bb501862a0820b0abd01165a189e8802731540e281cb037e3112007d0c90cda2c52004c4db09c610e2003c04f000a1674752828300ce013c105806b1b7600141b7800f1c1615c42b4856d0b3a08f409182c300120f040c7816700f60e042d080131d4a09bc16680b50162001c0a38061008a35846a78c850ce20192022c07101da38a40a286851a8e31d4337804480e33424681809d18a5018605a80b1051201c4040808708b20182043c85d19f502060768e29028a1a14337885d18da011469c407180e238a434686dd00ca217469e407190ba3402032c0ab1d523522030c1870295004e16680b50162082c1e080130512217403040139a1635cc0098d5c80c3350c67f8d3b002703b40a2400f800a36ec105804f00ce382c2ce823d079a00246dd8167001e382c166820b00ca01ac02780050b3a08f408c830702460c2c0da8ea505060e042788ed903d60dbc09f800707aa0f1c18b80610026034c06c8c5a80cb07ac22e8c0b07b101866388d53076e3512007c00500d636ec027820b00ce15c42ce8569047a048c16183c102020ec4007804f000e0024035818f1b76059c002838106de15c42b4820b0b3a08f409182c31dba01941e880d103c6051c06c8071002701840a680810cfe32e436e8013069234141da8c4a810302040438c4c829b020c71d414780d6082c02780050b3a08f416185690ae2051a068c0d11a26051e047860d06460132068c3b507663162032c3b100ca3454690860d02e20802032c1e300ca31c473f8c7d18f611640a3860d01da2f04627406583c6020406880651a9635141ed814c80cb02041d883b700ca35646a9860d02e313441f48b2e801f04041d8800506de0e046dd8167031e01ac0048007009e082c2b8859d0ad215b411e812305863b740078d751ae635746928d4d18fe183422c81e3062203441db81df1ad20f242688b2e801f05c4143800f1a9e0ee464242879a8e0ee463a41719a2e0ee46324101820200141c0858f00d636ec03d8007009e082c0338e0b06fa16742d0856d052a08f442e8283060e048c7c283cd078e0d941a6828713390406002836f0702163c0358dbb031e0024003804f0416019c2e6837d0ae216742d085691d4a08f409182c302e23e147058283020200bc061824310a2173c427410186160c1c11e85cd027e07fc08082410c760f4c28584e506ca0d344ce85cf13350f0604581ef0482081a0b8c0051b76168403d885c828f2c8c0a34005809e0f04752828f009e0f047528dbb00d6082c003817102460464095818f1b4201ec0818009027e08740338e0b0c5a0c1c18583f30186000475985df000a0ffc2018893107e0b6c44b44038002173c44d8861107a183c30c82ff1abe394443984f117a90ffe3de85cf0f7d0fce01b83f301960d4c80243f3950a00dc1a983850b060f3e1f285de8783001c7ed418f80d6063c6dd43838c5e11e42c5860b00ed07863088613178d02160428081010e31ba03fc32b07810196188806480ef2e5c5e7407580ee01d2035c20b009e01ac2ce807e815b2fd45fe8bfb1fee2fb204ec45909a501ae003820b00d50026003820b1b76002404e818900d701ac0b8406580ca0f6c723409d8706082c003800902e236ec02780671c1637d404e836906a636a40458089011e00041e380ad188233143438cbc813b19cc04e8ea501160234044808f000233a41378ce71882331466e8ccb03c232f21c1c3cf0416001c0048171070636ec03d80671c1615fc1c283e5041621741e68eb4879f082c003800902e236ec0c7806a8707001c02783c3051e3a92155c3dd08a100266dd807b07060dbc1c08007009e082c03385710b4616742b4856d047a33b47058d1d02560024278906b1db20aac1f98cdf19a633441e783cd0156336472283b30dda0ffc06c8cc087e70a7c1f9888b04822bca1f9c4f1034e0d3c18580cb07a705241f942ab89e20aac28d851885570aac66f4009809e1674752828300110ea617f85bc8013382c105804f0b3a08f41c08dbb000e019c00483cd078d0026105804f000e36ec2c783810ae216842d1859d0ad215b4752823d19da382c68e81030256002403383a9079b023c0a4834e8753382c6768dbb0702001c05683178ada3b94105804f0b3a08f46fa8571053e15a403d836f0702163c10e8067060e0c2c18b81ff04822e640654009853e37d4027821d00ce3b643068bc104fe002417c8f8509ca2004056831703fe0d941a689971abe26521b2cbab0ade2ea21a6c34d16ea1b2c5bb434d85fe393a18bc7b1109a213c41982db85fe1f82155c51d1981091e2158c1a848318340fec43703f907fe0f8843121b907f621a8036838312345194171809e08f429d8e3c82930c8c5b640f786a603dc01b40ad9876091c61e83b919ad001e6dd8067009e082c705837b000e0004056833115ea3fac67683790d0606520a2c1490289054e241848d147102b6033804f06f60d8c00380011c1602742bb862d041608f468e82c30bc90276316820b20b2160c11e8545069d026676c84db0a29001e1ba809d000e33b4670407f847a01ae6d3824e80870fc428a400780fe082c02780671c1634740568331066e) (ReplayFast.packedGroup 6 0x12841ac85e5118e000421d865a8c83139c2dec4050c5e15c42c8860f0b1e29441ac8583118e124c2de8a330852126c2758473128213c46fd8717105619022dec5710b2229442c784050c62160c463849306b210ec2de894103f60ba47a9829f0f4e186479084f111ad16f62b885910b1e10143188583118e0d641748f530b7a369a2c1c3590c5e055c25481f121ce162c217905d0b0516fe2718a32880b15c42c88a3f080a1644273830709ca136c4a08a15144a292417f842709c628cc2418dc680d307cc03444058cd615c42c88a3f0ae2164452885bf1466183c27c864109ba101452445bf890e186c2b885910c62183c2df8f5302d2369a335c5710b2218c45288941147e19ac463866d14660ba454f8f528cdb121c30d863108420ba47a9829f1b4e3a7c081871909f2110c29186f302de3f7a335c4870c3615c42c886310c1e37d47a985bf09d628ca2dfc4210b7e19061838a148b7f0bec14d81008ae315c42df85e509420d6427185bf118619040de86310002196e1748f53053e05b46d387a7003e05660ac83828c8315c4273893c8c77140c7c845e58002163c1ac90e70a0e141406581b900f62fca2e1c11f006d02de21080b68b7f28ec2df860f127a170c522842709fe0c1c0b88a108b87136c2b844d584ee13522dfc4e70ae315c452645bd853e00042c7812d048a08942bbc24d174115c652b8571000215dc14f8df51186124c6d38a9f0206091430c8a2f0b7e28ec5ae8a4509ea16f42d245bf89f23ebc2dec6f50a4115de31885771ea60ba44614577860e18c4000858f14223d4c2bb862d05f618642b58a3b02ae0d642548df90b1611d403d81eb0b0515ae27c860f0ad515de2468487145e15f451d4571860e15dc52b893d149a29543078a1105fe1d7c5ed882b0c6618dc0008571053e05b42a785cf0a423c8c51d84f1148a0d645ae8f2107b515c650886310ae2153c51d45ab8c5a16145d0857f86ae177a2bbc6310002163c5268a57127a28442a1854f14760d645d0824d0ae20a7c0b680768ae301bc461856f8afa13da2a7c6330c6e183c2a7446788ce2ca22b5c71d0a41153e27c882b0a41147e18580ca8a3b0a7c6d3851b83960b12112c2170449146621883d88a2703c409a450f874a0052280c3f91fe5096617f8a7d09ea068c12c44f38c1e2ce43a282491b96154418644d39f363cbc0df8fb0898f0c145f744c182460b2c147865b033511c609182cb051e196c0c8446f85fa2fba236c3a50b8511760d1845c859f094416744658b9e1d0222ec75f0d8e397a22cc5dd0195112e2ee900507ce3b9221bc2191b7910ae38f87051131106e21483d8880b109c0b8440383e611f21ffc01f059108660db820703ca3c9200cc01904310e0e00c83828483006412040f7803203da0fec01903f901de00c8076879b00641e642ab80320aaa0ffc01903fd0f7600c83dc87e70064232439980320e621f4c0190ad50b5e00c82d6869f00641a7428b80320a2a134c01904d1059600c8164831b00640c642098032082210bc019042d0f6e00c8a8487b3006454b424580320912133c01904cd084e00c821287ab006459343d380323c021e8c0191d990f2600c863a8783006474e43b9803236a21dbc01915450ed600c8b5e8767006459041ad803206b21b2c0191d790d3600c8b0286930064575434180322bd2191c01908090c5e00c906c862300641a042f78032413a144c0191fd50a1e00c846e848f00647b842018032106a0f5c0191965078e00c8e9a83ab00646e441cd8032368a0e5c0190a1d071e00c846c838700646cc40cb8032032a0dcc0191b0900de00c8036836b0064215418f80322ed20c3c0c71f6105ce21084831d3d051e2c8832b028e04e20afc32b08aa051e2f985f50b56154a09cccab212503b612885c481b313cc06c8fb11bda1bcc0e1870281b3071c0e6913081a700c443240d1812e0752063c1031bcd031600c8d64817706bc56a40b585ee06e2058c019025a2c3a039c24d121d01be52c82e913d501b6077815e80d320dc0af4019a0420062033c135058d009e6088181198900960b9816f182d006601387f50efe072c03787e500da009c3bf80c7018a01a403381870032363428987dd09f201ca00cc0250032034409c406f80de1f642568027030e1dfa037c027004a01b400c843b016101b6013818f0fe9009e3fa80270b1e051c3f280d90fba121c30d86390ea21bd40368103016a04ac037406d8fea009c0a387e501b21f7424381b500d2019c6e2402988420e72013c7f51b2e02ec23f802901a603b425487d90fba1e8c210861b004e01b47a7829480db183c0368067051e427c3e187d5163a077e10e827c804f034c3d1860f0032009c3f481df0fde0a3c3e1823b060a0b2c0818f0283bf164431c8d870ea2040c2df8de70fa1072e17387cc838b13e483841b58b1e1f9403480670fb21f7430d86390ea21bd46ca4029828e00a20c7c77f031e0b9c6d387cc831f1e143e4418780d2019c02f417185fe0e6a0a6c2ff098d052e25a8df0828f12dc6cb40d380d2019c0694145897e0e9a014c02900da01a403784a9203641aa080c54f1bbd03b6258812b20210366034806709520662069c1230321034624d84ad00dd02d63ee812f0fb102c627381348157120c80f409d92aa29bc182896a810f25641818a728103)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf62049c36d0b561ac41b680930b3e12c42c783c70d6208e4307884905ca27b449689e1012e1d9463386e70aa20efc1ca84dd13cd167e011858f14f2183c3a282e50dee27ac49689e10072025c03f89e507ea18ac1ac84a914c22fcc035831b0ccd0db604985b7004618dc268860f0d621d1437b87230472008c2c7836d0d4212c41e3892f13ba27fc4fa8221012e319a1e3d0610d3d0db6011836d207a25fc630897486db008c4ee89ff13ea0cac1b64093812626642ed868909d21aaa049c58f0526103c011863109d21a44049847f0c960d642e14093804613a434883c709ca024a1e3c59f12b9024e01186b10c1e13a435087450dee024c194836d13b9024e01186b1133217342db860f0b1e1d7c38284e90d22176c344840f0c62024c1e38e59071e0e241ac84bc8d630c04182892c8d570b944f182e506120f82348c4e5004618c435086a30bc61a42351c301060a2572350c02313ed1a464cc85db0d121a441948249020607cc84646918c1e16dc3af87051332176c34485cd081e008c04986908b6f008c50040938722024c2db4691878e197470781f3032116de3d985b704a62cd22f8c5cd1e45179626885ab85ca2a022b0c5bf058d134684789dc88d7186432640d792820c144ec4087810e035c182896e88cf025c0898002888b377c124842102262b3a200c4010be110161ca804887df0c14180895e87d7293c509893f04b2291a1f4c2ff05fa24aa1f0c9ed138e333c4ef43af87b616121bac30903a90dc6011835d858a0b2c093835c86bf0b9c461435d8002163c035834f86b60d3219ac3330ab90a46079813481af0acc180808680d3108424180691bbe14bc86b40698c1e26ca01dcaf713da0e5458d40238076138c19a8405007601a42c79027046a08b435480d70522070429d855d0c5a1a9414f80010482008a06bc6ab01ad0a4603484050b1e14ec7648235045a18b401d855d096e1aa4352811915f1035e2c7835901ae416420485de8383036c514848b1175036e2418491117901a631b862d052210147ed805d00020cc41a0853b066a036c03482410512163c35284051fb6008e2028331065200041a084050a7618b41ea834f01e603ec01188bb117e22f481c84ff0eda1bca034c0011fb60cc402e834121b614ec316858f00c2070417083eb00d1036e148803b096e00042028fdb066201741a0853b0c5a0cd42c780db0d420e6206dc0011fb60cc402e834121b614ec316858f046e018403980db0382403c584835d0aea0e9c2688ed8869f14ec31680010b1e0d6403b824d201d0a46202858f204d070612685aa827f070452840bd817a0a5207bc9ef05d2231a075c58f0ac900ee2028d31007500f617489e0807718b419a84050b1e03ac19f813f007638941b186a5017e416477d85de8077101419a803b01ae04fc00080eb067e0cc41a0853b0c5a119c31684050a7603ac19f80010662093401b80f31b4e101419a803b01ae18c409f84bd0b1e0e34316853b01d60cfc000833106820934120815307aa00dc07d80f301ee0b3401e413f866a101401d80d702a603ac29d862d0b1e04fc352855e827f101429d858f0c5a0a442c280eb066a00ec19f800106620d048078575083e17341af83450652035c170813f0c66066c08184450c990a46126862d080a14ec075833f0662000401b80f301ff053c84640eb880a163c81740d78a7618b4000858f06b2403c126800505121aac1d78f20800b00142b0403d8a1605dc34888dd1a1a338c60e8d71007a035c35140db8a7618b4030807307de403a01dc4050a7618b419a82cd0c6200042c7834f01d62e742af855d04660dd486d83991a620d9c1f4833106e2107482c900f0482036c05e8f5f0522396c35580f501f603fc57c80750bca301401d40eb880a0cd431880ea869f0f841f2905881d7436c29d862d0002163c813855d1a620d9c352833f06620dc482c900f06820f9412685df083a1aa412082370d5611ac148886f05660d3c07980750bca03fc6868d27197603ac60e46af89422e92356ca0905fa273a355c53d15a500ee6408c1d19c600ec68646a98002163c14483d30ab917662ec900287d718bc000858f0a7a3b0456983990c1a0cfc5848e771e960fac2e24593891a164a12bc33b0962095a19ac33508091a9e5bd848716f91a961b18007201d1a860a782e1000e03cc0cb4685a216269219ac4570d09095e2c783350002157430385410555014602881968487090c12b83c6869f08b41a7469f9fd22eec1c7469d8656092234bc00707151a56181811307391a4e01a802104751a463478cba8cdb183c38e8a6a8437086c2e34405880a19b4348468b8d160c0417d89ca8d23163c20282930be2176c000851e8cdb0004336468f91ba0ba4007468b93be0bf44e3468980020752343c0bd017e1442342c0010d0911ae05e846a8d0b0c2c0ea4683871a44341498e248cff175c2f846718926121c45e466d86161062231c63100df01bc46144458ee21dcc37a8701088a118c5144005800a0e2220cc40b0832032a335cd6f0ee1196e27c860f1ca11906194901e82a7054c32046598cb22ef2320ca29090e28b22f2cc8b180a2372143c021050d170e1c6910d1c4914a629485f08b7f04c42e145bd8bb60d5c2c345718bb63b12202c5710b2216f42df85710b2219042de84050c62) (ReplayFast.packedGroup 6 0x1a8435989e48d5710bc3564087810a00fc31880870c83436c7a940878da602142228637010e24b22dec73513d1021e30787450dee008c2c789e913c6278404389c70d423f6c32089e4810f0fe404344458d9202160428303004643f2042c08521b61ae2042c6b90da6008c2c782e50c62183c4fe89f5125e178c4fb83f905d21dac0428695116a13c420f84a9134d0d9e2de848d092623aa043c60f21a23fca034c591004627fa01dc6b121b60d9c01f86b107ea163c03484dd0076021c27186a30dc227b4371830512d225847438966810f00fc307858f0ebe2f6c383808705ca27b43518f6d13ca13fc4f34087807e163c351802313f227ec4fa81b1140100ee01f806909ba0d9c1fa860f010e1aac5398af712de00ec697406986ce111420b840900d21bac00086ed128a0bf41b283ee8ddb000418282ff06ca298a375c02306063c6a034c60f0da601a43af8bdb13da186479c40698b1e00fc35880690d470f3c412406985ca008c30c86d30d62163c351897700d225e2351c0230c32163c3518b4916aa120c04246e9822604ba222c6d30d620d9c1fa803f0b1e0f3c22288250dc227b4371830512d21acc4b246e394d21acc53646e186060c044a789570d6624ea222c4450dbb1b4c36dc2e513da1874351c60f0ebe2f6c79c4445807e0f3c36986b106ce0fd4011858f0db6111418186a3128d1b6e4f68ad10d6620945674445807e0f3c36986b107ea008c2c78825088a1b6c4be89790d66260236dc60f0eca1bec0898085025e12345a84445968a2d243598b40810b183c2228085065244b236bc6d70db30b944f746d7a1f62b5a36ac6a10046163c1728619125e27e44fb830300d11b4e01f86ab13dd1b4617f845c8d6b008c5014367807e1ac4011858f079e2e7429d83668d631ac435a86c9807e18c47a946ad86b218ac35646b98d621ad62c8802311491ace2e787688d6300fc31886ab1ea51ab67ea89a708fa12a45a946ab804600fc87d46a1973a1a7e12780e48d13066c077819886cf093c1b385868cdb126c78e4667891a121c5d9465986d2001c2c34625845e049c792451b8542146c6f3403f851e00fa2f6cbd70cb116f64778491168916e630482a3054a16de1448f268b57230c17389fe8b3f24bc18289c88b171ac42cf44379b5e0a8421b413d827a0b1a2a8c3e9142113ce49883051395130616380f9867a0cbc1a6403f807e13ac07c447182aa07c207cc03f09ce03e2233c60b054a2ab2200c2c5059604b41a6427981620b220d5c1f703e611d207cc401007e03a401180011c1a03e422b83c322421a241988f8f03561a2c31b866d08020004011803f01d2383407c84570d12163c1e1912106623e3c13c81ab845a071c05881aa84f314ec1b3912107860cfc11b80610bda161a07cc03f01d2008c13c868b01f2119c35682e709e5119e2a882fd0b5509e601f840104f203a4011846701f33cec23884c1095203e2233c60f0eca1bec23382e7117613ce45888b7199e2312233c0230b6e1a8423385b884f3100401f80e9004618dc13c85b70b561a842dc89dd13fe13cc15e86248af70d3405882c6880313b401f427985ca0f844f142038002163c1ac842f095201ac886836d03e10126000858f00d60b1416381e500b23a941ed8588807f00fc22b83c306620cfc02491210652374c011858f0d12382c07284010b9a1864116830900020d3435486310c6e0ee416381030406105413c86ad08921bd453542798c1e3932101c2930b1e12f42bd85ed0b85013616282c703ca1e9201fc023009201342de803f07d224c201fc04d0406183c3af86c7127e24ac01f89308407008c497404d8092008c0268203060a0bfc4e5858b0ccd080e024804d09d2080c01182790ccd1a465c1848b11f509e60328023043a162c307874b0d6e09e44e584dd08ba234a13cc60f04fa09e4348825314451a4617388f48ccf00042c782c505960a8c03583530b7d01360248023009a0c1417f89cb0b7b0a84162858b8002163c70585bd06e90ffe15183fe809b080c024804d082a183c38e8771004600042c7858b1c1616f40ea81f70a5a11fc535458b8c3a008c2c782c50c16181430490011f8e1612026c049004600042c7804d03ca382c2de81d503e6199c011804d1c1600042c785bd03aa07cc2c5866c8ccf17b484185d10b0e0b1c1b48059033204d2026c0230c6200042c782c50596182c3028609054601ac800835906a617441a6804d0bda016c09384bd071d162e2c7847f02a618ac1ac858b0b11080e024820300ca1544182860f0e3a1c5c27180230c6e22d44fe8dfb09ba2b322d5c02313e5080e02482030b6e15442dc86a1060a183c3b286fb004616ac10e866688cf119c333c62513fd16e601189f48b57008c2c782cb058a040c035812f06b227e2233c023043a0b2c4fa89ff13fa040c2dc42039332137c2a885cd060a183c38e877109ca008c566902481270c1417f8a62810b044c18187450d2a372c88b40498126374c86d8457078644845ab8329067e3fa419082371cee080c042802300920e4e46789c6809315342f0804881cb18ac07240498046165439484670c1e0b944f6892d0f8e27844f180970092000c1c9810702221952233c92f13ba27dc23389f48127024c2a882e5138d167e4958303138d154601189c8812718dc049436d82a2)) (q (ReplayFast.packedGroup 6 0xc46308888685eb0e0432c415f891a057a139c48704e50abe2438dc08503078418842578b3a2092072c59d01c907be17e83ee80e7151c03940b583de02d2127c3190899078629f83348343183c0f0414385ea050a041c083034105963158164844b0a7c3d342099fca0822101c3b3080106ce342848d090e26820c7c18f05fe194a0c7c98705fa2532088c111060a0bf44c7417985fe251a088ca8d05fe255a071c9a9025e26ba06cc017133604e44d4404f8c561824027834c81770c6c02dc05b0685019e31583590852126c556404f86b61632024c5cf0df900fe2e68fa880770d64315842906263c7200bc04f0092163c01180010a763d3c81383990076005c0d782af05f20a0405d85e4802f00fc2c78049009e3d3c00b806713de0bec50a40678b1e008c02780491e9e1a8401d84e721b63f6c27083291a62005c03380e305f6284c5078a071416036450640e393ca27b44f489e113ce03661ca873680cf278c17d8a088093005c024803b156a1a2a024c023009e0124042811100ce139c00b806701d2008c06c82e711620bf445b40d993e60bf44e440678046013c0248085002e040406c84e3049e192407181b300cd038e00b81010046013c024808501b2138c12786490612081c16340d9802e0404011804f00920214000858f0c6234c4127869f097a192406c81b3051200dc1a9838b070a038c71240d98046167c17380d882e724d418289ce82030fa427940d98382183c45e88bb117e227c06c88c080d30bec17488cc809f00fc31880690d6a15ac034803f009e008c0bc83be80d301a4273804e80d31644027803f004600ec2168068809f00fc02786b500d2013e318803f004605cc0c782250202013c2b54101802e00fc000803b00ca2944080820301ae04fc51982ff142a36bc6f3851b043a040c0e788e714920e7c5124225831e00fc52b418f807e18c42b5859102e6005c0118a4d14aa013c2c880230002163c49e82ff060a28444eb82a10c4a01941638a2f0a36040c08c818f0b9e0f647a68a3a82e700fc011835f077d005e00b817304ae111200bc31f0076095c0b9858f0736089400b80230c62183c86d89fd0bc627d41fc876b09e218cc1ae865b13f10d7686d89f5140212a407286a1134e38bc07489c9031e10bc4f983ad13f6094c1ca8d3e863f095c0b982250a060d7212bc17304ae08920b9c5370b1e008c00b8225007e132c27180490c1e27dc0428745063e05cc4fc44cb8046005c26880230996005c11290db0092163c7a783670736183c3a2875f0e0a27dc4fe88b5140227d44e48085153a07ec49780e902e627cc4fc8253104a17342708d8f13f514de00b802309a1132e112839b002e008c30784eb13fa24bc45a849303f6436c54e89f4844b008c1cd859113fe005e112803f0c6215ac00b80650a6d10d62e784d686bf16441af40178dba132c29b8539002d0e7e2a28353065a10d41cf40938942024a265c2250736164401f8023085b0b9c0bc88c2844b34c4112424f845a0ffa030c061049d08961cd86db00460124042842d044a3cec00b42258c1e1d1429d800105ce22ec16382c502e608b411288bc885b10b427184cb0a0614de30e839b0c1e1d7c5ed82e71e722312265c35d0c1e1d14011800105ce22ec024808502e60b1416388bd045a04d410b84a106b203bc1b5439b807e1ad429b84cb073600fc31885390ad70b947a945398046013e091858f1e760b2c035808506b2013c02a8bb88a6f00fc36c84cb0736140e0918f3b05960a8c15282350d51132e265839b002e0e6c032803a8997138c1cd844589ce0d72216c4e7007510160fb830e877f280c17388c6863f128441283590d463d7c2e1428385063d520c7c035063e063a1cdc03f0046280c173803f118d0e5e21384ff07350dc624d839686bb008c01f803b02f2005a101c503137d05e625b80010b1e05e40cc816302aa06e435741798002163c03c8085058e0b14003817900f60d4c0e5829482f3161c77c83cf1db1058e0b181f30331005e011803b002e01240428111858e0b1408c822d0d510216000858f0109041e30e89f8809308d40bc40178076008c000858f002e16445268a2f020e18ac1ac8371009201ac114822f058e063c08c83d8820f008c2c889ff0c3a12342b58a3a802f00ec01f813f1282005c1ac858f004601ac315860f0e8a0004519804906ba0b1c74f822f0452046421183db0482292200bc03f085a040435a861d1466005c51f4101807e296a042c06b06a60d3200bc60f0e8a1bdc01f842102e604bc14b81070222364c08085390a6e224444785950e56005a01dc44513da021401f80230c62163c7a990db125a138c01d830513c627844e386a113ca3f6c241832909b602ac4f386f9072a1b9426581c9077d00ee222892d00462a0c2228631007e3d4c86d89ed010a00ec011860f0b1e278c4f086ad13ca1a8448f8203138e0ca420289e68d5b183c3a286f721a202aa320c4f11db1111604284e3088a0c04181803f0046163c281893d0daa24aa281c5911281111622284e30109111617280850076008c307858f125e27dc08987450dee04bc4fc8637123e0ca41244093885e140c4d340878126251417e895e810b021469886c90d7234c4042c085007e18c43208085125a1114043808513da1b4c011858f060a27a44f089c707f2) (ReplayFast.packedGroup 6 0x1bd481c8449014a02aa3d8c68b16711e9e4f489e30d16412a37ec6310bc51b2653282fd15b51a7636589ec8c670c1414789c686ef0dec1bb819b0d121cb2295c52b12c9158e4b1882b15b9150617289f88a7f43d44f444d187361244268830306022532268ca67060a258a1cdc39b06060c04450439b91960c1445142f1872217347884279867e09e2151c59d227909e676482a319de0bc4304853f0a8209e2178c5631d9233bc151833104050a8e7648daf19de18c407c83371e6503e607c839b058a0b2c30582970c120a8c23e81030202183c1788663002e18cc31b859109a21b244fb869d13e91b2632386cd1e1a393412885cd0b89198e59c847f1c9e13c44d3447d85960194098847c85e304043078a1113fe275c49e85ab0c8e3e3422e8f870efa1b341788a55148a1734128866289a3005c2c786ed142903e616280f907361ec40d085ff01020a8c14b86470eca1b3437d87b70596040c3d387af0efa1be437e87bb1f0e3c342e68e5104a22bcc33184d10d923d1c2108711088d1e9e0d087650df61e9a3ddcb59167e2d345e28b688f6f2e2c5c08b8516f20cac2108fce8f630e6c07c84e301021ec43dac61114b11ec62ff864b89ba2bcc72843a589122f9a07cc2c50546182430c864b01f20b2c3be87af0b6e04047368017074a2c5a3d7c445080a446a3d6c5d70f57168464c40f98c960b1430580f88c970e6c3d685ab0f560b2c081812f8c1e1d1437b812f05ce16544fb864b222627e2097c8bb025e22f23d6c6190c1e0b1427187ab05961c740988751010a1e3c31c47ab891601c417f875c87370b1430482a505460e6a3d3c943148228d47ee88c88b0f175c5b58ef31c5e11ec2c342b7856e3ed23d2c32b10c1089e000889710a2089c43147a394a623242478a3483fb07f41094701834e1c041ce8e6d0c36215a3ccc875025e218a102ce5904091e56015802f08711e4e24f8f1c8f1f19c44648a410912294a3c6c943144e025c4ed4789918e0fe445c40d193aa24ec50f830501a11e160298f248eff2e9c5f6839517f5169646088bb0b4a22fa3bec119024e00da215c42b1f69086615082f906120862369ca151412284450786d3140d1de679d812305960a942f5828380aa0a0a3b7c48d11751db624988f68ed7275c4e689cf066627423b4ca09141e1154503473b8e7627ea2e0c49111f50b262e089c080b7016c3c382c88b832fd45f68bc70b8224923b1c2ff0ec324f449d893502be24ca3a6ca15140625045288a57118e0bfc249874c8ebb0b9c44f417992760bfc507407180e20bf40bc475b9456412c521473784a20e4474146918e6e1a42083c61b020d0ffe1328f7907fd1d5652683ef14751d3630e82e71cda16444634743884629c2245c9f305ce22da1aec35d0926122a394c72917451d063258e6d0e820bfc4ba4741827239b417f897681f303e460d401180220b1411485608e7727e450189f507f20aba39bc493090e23e2245c48b13591cd65ec8bbe8e572f8c5fb848117910f4e11683d28ce319c451c848b118116de0a98a531482120451a43d387a616da394c481173502ae48980ab12151c4e2c78ec1002d1c465e1832b17451c16098841a8e070984103470190f6219c0d380288dfb26ac4d88f4713751306308876e88a3126c21484c108a11be65f08bc71e8e2fd2378c3a70b91014e7e58053035107a606281e9006d11b62b5808d018a11b401b46ef922a2cca353c6a7090612345c146ed8bae1bae2a190808dc70cac1d6c3ad0305119e302835908cd1b86315849b06b2119c26146dd865e16fa36dc9270b9e24a2301c4a11f7518062a18f790b9113465e484d117010c9e3018601064d1b6630482c6887b1d2c1248ddf0e4a10f20f4c1e90d3d1b561e783888da716440af46c9970a2e4c55946b98c224412358c56d0b891ab65fb84f917c51aa63e98bcb17fa2eac34e8ac9060a27120d3c1a710ce222c240887a8d43366c1c345cb87ce172a1c6c0cb03720d5c1c644038c0a182c0fb84028d3f0e842e4469786a20e2a148c1b505210c6e1a9831b0d2e1622329c30505fa229a23ec2c505963b2418c849b1d6d11ce3eb87eb0fda239c3ed4401880208a4117857a84973acc32940818102092c4c94111822239b2170c29f0522132c170418b88fa062c239468586b601aa32dc62b07b6163232cc0bf0529194e2a1864996ca171e28c80368987150c261459585ce27d22a8c1230335044608886230aa115e618484368ac30d342b043a5874a13ba2b5c5c50b8e023c06243eb90f218f2013c3eb140100960128026872f0bfc1cb45398066008409a453785fe2332281ce5301950ea630983a889e718242a285470ac113461298aa689970b1416380591b3d0b862bc82e0889b24fc17f8a12888b02f4187442d87a60d047fe43ef8c36121c73643e9890639b21d9c553075b17e42234333890604e2104c08d01120a120c6cfe504620634093811904120ccc1a7418d84620b240c68609220506361188fe50592063430490a0827b3b5c09e438f8b3a1a7a156c29716cd0816102838e824b04945b182ad07b90cfe1188fe5202a0b14198833f06990ab6156825d040f0be41848206873f12dc0ca439b8512158a1afc5a70ef90d76455848711510d3e1a682c4866b14ec261431f8b3a1a8206cc0d913790c66302834f08cd))) (q (q (ReplayFast.packedGroup 6 0x641fe892d13c60bfc18289df138e1f744f6853113ba18741fc85cf1d0e1acc6e185b313ce279427886aa809703e40254183851e162a07cc28f01f1012e00c83fd0c6624b200cc01300323b24011804b0352287a025c01300323b240c1804b0046057c1c982e90c1e2ce438e83ef0e7a0e6c26a85bb0afa28fa1cdc0230b76231a1c9c02316720fbc249839b1165012e00980191d92008c30789e912760ba459c87450e461bdc0258a2d072628e41838a0f072e137452143938afa230210ac60f0ec228c469988ad0081060e147801900263b24011909b042a060c0d4c9e105d22ce445c848d090e28642be8a1a83070064011909b00263b2410a815f16720fbc23f849307260e6c0c185a10afa0f1c4e881a9126d060e00980191d92008c84d821502be2ce41f7849307260e6c23f89cf0ec216840c1439b93c615f44f24393916222cc338880b0d4642ba10ac60f008a275450f893b00821f841288b6b149d006600c80f90e9a08521b4c3bf00ca2d2a10ac215003209d607c828f0c1e186459c871d2096124c39e826d0b7622e40328a1884db0efc0328a32842b004c00c82c50c162a4c03286311672198c2db4019802614fc199826d0dae16440af80190666004c29f83f90c1e2ce41f78fa708fe17342e785e504ea0b944fb89f9042a280213ac5e513c627944f6821588523eec26187dd0cea0544158401986661b5c29f83f90b22183c59c87450eca0fbc7d3847f0e461b9c2e685cf072616440af85e5042a0b9481187cf13ee24bc4fc8a01065234cc3158018842b0fe42f2860f125a1f2c4f189e513da3fcc699842906b23eec261854306520e441e590ff02a208541db82b084db0a3c19980130a7e183c38e87650dce09b42c780170c6e19fc77985d704ea0fd41c886eb077a274404b893684db0ccc009853f02be2ce41f7847f0b420f1c1c9836905ca09b21b4c5e50f96278c4f2842906b23eec1e5806b02a2106a199c9e105ca27d212dc28f0dad07be18581ee83070f1c0d44019872200620bfc18502fe075a0a3c2211a6d012e246832b030624ec2fc8664807b0ba43c2401389c600f4025830700463b2484d84f704b61fa40098a3b145e120c59c4013a136012c764803d04b60c1c3f480130412058a009d09b00963b2401e825b060e1fa40118b390096008c764803d09ee426c31a876b044212dc18387e90c1e051c3a286b91b9617ec1608103087e0e7c0cd89351db63b74009425b89ee0c1c011824715c62c344b58b010c320bfc1f4424789ee0c1c01182470a56186c188848309b62bf456e896309fe096a188c60f0c721d442b18cab0fd9091e27b802316721bfc0b1c30b1c9e06e432041478c322fac3b5403da136012c76484630046183c01e82e91172227c18187650e8a1bec39184e317a60cac08983ac807b012c764909b08c600f427188b317a612444f7814713c100f6025828f1d92426c011846302c6138c30c8bd301b600f459c40db81b62f4a0b1c02309c62f4c30c846302c6134401ec39b027200f20b1cb3908fe10542d083590d05012e84d804b02c6106407c874d0b55058e02582472136237c097c5910dad012e271812f2136012c18882c51b5e12dc30586050c120c3c0b1900103ee14b41b483810b110c4646f810786220b9408389f513f20ccc4fb431193c6278486f8ac50271012e02582c51b5e0d64201830e8097426c46f831100960ff618190fc809704bc84d88df0622091c252835903560ff409782470dae1a74025830e87fb0ff432c81b90f3e066c344872d070d0c4612386d7025e129484d85530a060b944fa89f706560c445008359009615ce0d5830e8a07426c123812f0aa60a3436b84a513c62784195831113da0d64759804b0356140a2a9c55305ca27d44e48fc513ed154e4f189e10656129430787650e8a136c37d872306b2154c6d585f9207a111c081819503360544869865d00f231241bb834300d61462097d09b0bca16ac16282cb1b5e040c24587bf09c618c430c812f05fe1d743a043d18faa41ea136c92f0353088404b8c6a8097014c7e581a90096066a123c28f01f21eac2ed85e50b42105488d84b709b615cc149830f07a2091c136851481f318c46778daf01f11bb66f48778810b0a7c042451b9e56146a351c5a10dd91a7e2a4869e803300643c945d58606175228cc02f0a3112162ce86a2816f121405b407f8c2601fa352c37b0d49103630f840c84b70bfc12d47ed92c220ac56d47e986060bec49847e594da29940af8a668fbb3f2c00e802109ba1f6430491091e251f6600a867d074d1f5618182fb13191e1618182fb114d1aae1c886aa8e9b426c3e98591002e3b243c286b5051e1d323e9cec908311ad6307828f09b61ad44a08a150da229223e8ca3d1abe28c23e6ca4f1446057c51847c9933a20ac5bb47c79dfa0c2422c441985960b14093808487ff2dac33f858709ba1064270830907fd1f0e4eb859113b1115622a832b008a15623dfc4a108cd1ef64f5830113ad15ce0fb852c83b712642b981da8ef717343bd42ab8852127c15545d98a7a17242ec863e89ab13dc0a94295852a136c26a47bba15e27b23dbc6191cda19a657286cb0acd190e05e8f1683df13742c94087810e07bc18186688b2710a424f862f02ae190a224c60f0c323932055c59317a502965e98fc30ea2) (ReplayFast.packedGroup 6 0x13c06880490b220a3c51240498a9a041c00980d1043a013c02483bb143e019430c8a19091a18e43a887210dea0a3c2aa904b0bf20e6c063844281a31534083804f002606a42c8801701a228920d4c54d020e013c02483bb1266019430c8a1f1432412c18289cc82d305a45438305130905a617e82ff1295034667781a916d63bcc1d183751ef5013e02780170b220004024810700260344114822f051e29441368543010a19241638169147d0346083804f0b22005c000858f01a210ec03283ff04d903460278637020e01242c88013043a183c0688a330656035c21e40d18026079400b800109de0a2c7bd8b6a809f01240838013043a013c0328a9301a206dc14783bf07f21c2c54c41b7802608bc114806515260a3c1df821504ea0b9c3ae878105fe1584245854909ba06da13ac619116a124c13a42158c3239b4370867081a3041c02780650092004c10e827b077e0854068859f05ce1d7418288b084f71864549860f07f209ec173875d11620c147f98e6d065211fc01d867084f7167c30c8e6d1b560fbc23f8493065200ec476421589ba06a2027c3bd020e0124009821d009e0344182821504f6057c14787cd14660fe4385427b820e004c024804f01a20ef418282150c32087414787cd1c82294210ac9d502be273a068c013043a0f1c13d404f820e004c068822f009e0a847958f1304c2379c07885130396081c062850e809f0854083804901a2004c114822f051e08741cd815f0c3218c4307875f0e9639b435c8bdb0d8e197c2db852f009e1da41678f0c809f20bc1b481a50496173416a804e842b041c02480d100260a3c10e8a93042a0e6c15082610a36379c2a4850f040d08566d5832b145903462d683bd020e012430783ad080614bc10a82a11bce098c08182f9033a03440af81731f6e273a068c60f13aa03441828f0e877b01243b042158c32041c0248013043a183c0808765077a36ac373832b0ed209b44e78761145a3e1c2e682148807004c08381e519de0124318821d0aaa1ae439281010eae0a846f382631f86016410385b7085e0f621d6c1070026079467780490c6213bc145810116721a8c2db428b8542379c13180590516133c17c404980920eb400b85910f5a28921d6c049020e004c1dd83ad051e09fc26d840314461b2c51244039f0a17342358013043a183c3b887750e42197c2aa90cf0a5e06dc3e443ad8f5e0c2426d83ad086d0eee2ca88b88093041c009821d0092005c2c8854307761ad426d81b6877716441dd89410c1e09f43e143bb802e163c20a867e8093138c024439f84fa22c2024c39f0806041c20c804904da1b2c51840498026087419585590e3e1c9c3908bdb0dce1cf417380491bd6136c2788ed907ea0eec2f48a49072a296a024c3bf0092231220cc1070026100c1cf8419092208bc11482e709a222ec49a87db05fe0ee41468a090a921f1a268c21d0656156438f8bdb0c3a09fc261c0f90c99124667781e50d2604041508de7009a01641dc8643041d1066083839f0026087430783c70832136c6d58543065606dc49a8a2b08fb1b445044419802608743078ea1126a09f44e741b785423c4c3ec8309006606da201c39f020e004c3d683c7051e079408082a106123c5c6de43c785ce004c10e83c700ca1f8446243c7802608743f08dab065628c21cfc39f00260f1c271821d0806136c20c832b16961b2c5a444198ab21c7c393872117b61b9c39e8df709e23b641fa85e907762d841ca8b6e880718641df89f7065604e4248855911e21c8402443e9806614621e3c39f020e004c1e3859f043a186413f8f850b9a19343b887750e42197c2ac90cf06560da21e3c013043a138c1decdab065627da1dbcde704c60a84103439f802608743d6827b051e167a038c39f00e10eb63d7839f84c60862083c333020e16441d68013073e43ea1d6c107002618c47a9839f851e08e213ac63904b71d5c32f85ba820f09d4009821d020e096c18182e504f71f84500425b820e27b4009821d1f6a1c84024825a820f09d4009821d0c1e041c18182e51a6e36ac35c874508fe0ca419585fb1b960b04081827b13ee137478e81a90e7614fa13dc4e313ed041e30c8013020e09ec11c90690a7e0a3c36b83f9073e26d46e184870b9a279406786750562130a1cfc4f109f20dc44f2427b93c6057c29f410789c6004c13d85431d6641a42f281071c1633cc2528195051a055422c8e0884f708e4009425b8026096c11c4275a1fa24b20d4c5a10b0d060e195844681f317347c2404b8a860f5200cc09704f5004e84d801900963b2400989eb060624f2009d09b0032012c76484630026008c3aa8a4d0046186482581ef145d012e00c80132136237c2d58daf01f21f4c032839b2136006446f85ab0fa6004c13a8a4c803300640258ec90306278418189328307060c02580231d920064009909b0352162c1cf83030fd20ae44a087610fba0fe4385893e873f3b2449682ff060e277a0c1c04b1d92060c00c41a9a17627a2025c0190026426c025839f035216541998daf0736019445c439f809600642c886d70e9a035a1c9c97d05fe2cca0d4c1a91b5e012c00c801302f2057c13685bb0e7e1d4c1c9439b8ec20bfc3694393802636bc0bc909b1f4a3f0c24984870726019423e88bc87271d8c50441a9802614fc0af804b0dae)) (q (ReplayFast.packedGroup 6 0xa2e099800f027208567648229045e369c10b815b0376047410941bb9d9208a41178da7042e0a7c1ac8023044a132c7908fbb09e208520adc3590c5a126c2148371023e137423c868702b6366c7128511070e0cbc6d64139826604e401181b782f20c1c27680af8c3202ac0578e6d057224b417f89de82f302ac0dd4139832e04cc007854d0046087430c817917a602ac7e181390ea21c8437a830705aa13b4057c0ab1f861d4439085550bf2186431187bb0a861d3c5ed87090dea2f4c26f8d370886117c15d81a9015d05e63c5807120d206dc336833d0682106a007c1791d9204cc011830702f2065c14584ed001e0a2e33881bb9f861d4437a872117a6186409c82d5051627820cbc4e909d6004a0bcc1330c5a065c14f8da703760b6c08e8b290ad2183420f84ed0206008c31880751f861d6438d87510dea110c0bc42db853e18b40dfc4cb044a41fc07a85690c1906ee0cb8133043a08a46d38a9f0ce2008c18381bb1d6606fc69b41bb853e0a1c2df4197843a04cc01186190ce23f0c3a887210dea065c5e98cab05aa0c1c27681ba85ab2f4c50f904b0aaa17e422182bb13c106de2758748832f04cc011867109ba1a3c57d4133832e0d64254815721ce3d0421784330862116c0d5824d026606dc10481ff064601e419c8386836f004c183809f1b5a416a099c1331b5a14420cbc1971d9206dc27484ed03970c1c011800f8376137c0a98b390572003c57d41b7832e004c2758039802637d40118153036e0a2c7e187510e9e072c37a8bdb195600e47318aec85170ae459c41b78026054c69b86190516188c15d89ed09c206da145c1531f861d4439085550bf21bd422181cb82a63f0c3ac871b02f106de0a98fc30ea21c842aa85f90a5e15643ac871b0e9e2f6c38486f51a6e06dc1958443143e0aec0d48aee836f054c0bc4197804608740cb828b1bea01946d38103036e3cac75980e2836f369c08180651bea087401181cb060e0b54071c1b30c323f0c31187510e421bd42aa80e30bf2110c0db41bf889a186431141b38d4e06cc16d81be85ab09fc34f428b832e13a4276826d843a008c18381bb82a609b42a184df02a634dc22f8fc30ea21d3c390870917b615542fc81a90745065e0cb828b02a60c1c090cdf50a9a0874011809f047a186470386230b9a19d43e6409f813e048403c81bb03210a2e0cb8275843a008c183854d02a60e6c69b419789d61534032878b09ba0c1c2a6806500e241a4258824f04ea001c748819684eb12c413a8079033509d62a6806500e241a4258862d004608f41a083db041a183413a827b0b9a16341b7819a84f711ac22487750ace119457242759f0a17242ee8b2e849f12c4316812907ba0d041ed824d20fe0c2c34083c906ae16341f28387049e0bda136cd3704ea2b920e7c821091a20620bac027009e05d4376826d09ce073a136c04f004e09b40ba86ed0b1e000400b828f07fd09b601384e7009e009c0ba826d0b221bb41df426d809e05d401386ed039f009c27583bb1526057c2d741bf8cce1cd20bcca2d146628a40e28a18825f0e8419685490789013e0138179025e013c2c7801709c2161a097c12f02f3009c273802702ea13ac0bc41878e8a2af435c41798a7e29fc0af833282eb13b401340c786ae0e1a038c03521dd01263b685c116f900e65858aff00722bc2013c0270c6e005c2c88001009205e40ba826d1406031c21d8070818f150c4a084e5018e2942038c4e50b22184406b8bef0e8a1d9438b86f70e1e137c0384179804e164436b8175804e0124027c5b1002d009e02484e9037e18c4027827b004e16dc1a6817905ce0da40ba848d145624d412c8187141105d6308854d1276290c3688175141d05e613d8027069a013c0df8179091a25dc14582ff0dde061e1508daf1bce1ce41034179809e09ec0138367069a18c42db81bf0a9a0a2c1c98175854215e431283e90a35009e0df827b009e18647e187510eae1d6437a87090e3605d401386231cda08746d78101051e119403840279462291c52781cf004d05d613d8374809f06fc308854d04f6013c1a683b702ea061c0bc83a3091a11f449a41878c321d6c89d893b08ba283a0bac27b0dfa013a0b9c6470d9a068c179404f837e09ec02486191f861d443a787590dea1c245ed871b06ea013c73682d5030e1f6c5168173126a3c8c1eb85cd02ea28a20c3c3ad030d0b5649c83a3098e0a846f3870305a90eb67d8842302061b640d443a392720bfc50641879486061c0bc40719466292452884d31281013e13d83751f861d440df804900e227dc30c8e6d1f861d6438d87510e121bd402783ad0746098434f851a87473f0c3a887090dea0ef417f83a316610ef64bd84f515f50eb65ad81870725013e5498acd125e37ec02743759f861d4438486f5037e186453f853f1cda0dd4172892d13ce0e8e7d886571f350dd61fe89dc86d31dbc549434d94fe123429f42d593a627544e7892b04b2073c4e5404f952622fc2d288bb009e227a038c54d00e22fba167c1a31f350a2e30c86310bc639b213dc4e5009109d630c8fc31cda1d5c2328566842b11fc57d41bf89be0122063c4df020e031c52441758c560d6481f867502ea0d3412541b797de0bfc5bf41a99e461dec7f641078cfa03461468364818f096450a404f9f3606fc79740498a9a) (ReplayFast.packedGroup 6 0xe402d804909ce0132034c039001e153427381348093138c01cc0391d921534007816d060e386c0f2805b0c6201a4080879700ea012417e84490b9a0d6432d4101801e016c01c816d1d9208742a68693060e08ec10880691b4e040c14f861109d6040424981850ce224ec50781d1076a290a080c0230c22044435c81010bf622ac47d81731239044632985371141040601186110d7217e426e8ffd06ba1ccc34888dd02e101a601c8ec90a9a003c0b6823b04220c1c70d821d1b4e040c02d80231f861d4439086f50aaa17e40348443139e11bc5044069853e18b47b540398202016c05583070072040400780230c321e9a01cc05b001e008c183803900d22ce2080c00f09d6049a02dc00f00b637d418381110202058a088c05b001e15347648e1b01fa1a4c6d3811900ca04ac21c816d060e37d410e80230222012c0d94111843a008c02581108257016c6fa800f0a9a3b2470d830701fa008c26f812a8223153430c8110825701940a98fc316721d440c78cab02d1016e007854d00b604ac09ac23909ca004a095c05b0256003c0118135060e021c0ad85bd02bf18443af870717de1dc431a80450eb60af43f08dab0d7210fc29785f9146206a4516415b801e054c183808702ae18bc23f8f9d08ed051e11080e2826b003c02d80230b162ce2093c54d024d04ae2a6800f00b6049e11c824a80b7139c007802300b611fc275815302ae0c1c0ca8103008a16f2077c15703e207fc126845a808b153434580e3008a088416e40e38c22061a02dc00f004613ac7e187510e421bd459c805b01b213b43f240d98046003c7e187510e421bd430c8b3900b60bf4183854d15ba13b422a86c880b70c0402d89ce81770c1c3d840af9f861d3c036cbdb1cc5016e15c82bb1fe900f683f80ef165100e61808146801f00e401e806d0056003c27384e30449003e03680c3011e00bc015808d007a00e4764821d1b4e0164081829f001e008c2a684e3051e139402d84db1d6a15ac057892105ea247a057c0c3018202bc04c83f5017617a439e87211f6a1e942ac40bb90c62a44113406d807a139406c806d007a00e40078ec91b76369c02c829f0a9a18b405d84e705c20e2418581b881b3008c00780391d9200f410e84b706160a340dc80cb1db20fb427883850652049c2ac406d89c600f601c8ec91b4e0164011803d01b200ac036813509da1f9c3ed815f0fad01b6011800f00723b246d38059007a036405c8e250186023c015808d051e08a410e8eb50ad6056c30c80c10ce201b431180250f39036606c84ed007200f407181bb007a038c01c80d902563b2410e8da70206008c31880750c32188c3e8412b89da04aa06cc039001e00f476482291b4e016414f80e301b204742bd82150c6212f40bcc62d07b60c6a06cc023007200f40718619001e3b2410e8da700b2153411285131d4e04ac10a86310a9a01d425e862301b239b41028d0f0392320a095cda7044a03d429c8ec900b2012a071c039007a3b241148da700b20a7c54f82870ac100f600780391d92160c1478da7023204ac6fa821d00b200f4046808f01863ad42b580e2807b00e46d38119025637d47648229043a016401e827f01c603141e685c881c7040c011830701c502be4218d5f108900f608c8059053e085c1ec4039815e139c01c8179001e02bc011830709ca1534009803d00e236ec06d8787124105e627180af8072072c057802309da05e20e5c4eb015f00e40e58023015e05e20e5c00f051e00e407b854d048e092c316802300e21d2413f81cb08fe429c3dd84dd09d2093a123c28f007203dc01186711f86429c3ab87bb0cbe433c2e68f8504fe065a057c307015d08fe2f98f4483973c74214805d0b3500e601c81cb0243139409041cb8c5a00e4007830b060e008c2a6821d0f16138c1e4844b09ca139c27b82470fd22ce43f08dab146210fc3e8412189ce004a01cc00f0b0604840e584ed09d60a3c01c4121801e160c0e584eb02a60c1c27684eb0241072e0078583051e08fc13381cb0025099e11f828f04da09d2127c54308961bc211fc23f049713a4009423f8c5a1374258800f051e008c2a6906900e21e2c183828d049e06540cd82d91d8a01e41d7844b0b9a09ea0edc023167106660038df8824f186438f8bdb0c9d003e0cc800f024e139c27181bf8c5a369c14f81be829305247724199851e003c2728199001e15342508023024e0d6431d80f709c6139c009821d00e21e1c6dd8387047e0fd420b81db0e161eea0edc54310ba17220ccc127001e0c1c01184e301b6139c272803d8c320c4401e8b38824f003c0938157094a076c76480fd000e06620edc00f024e04e6273856e824f003c011854d02720a7c6d38ec9020604ac10e828f0616136c31680c701861e5404c83f50c1a14bc7d187270e421bec39e85e90f31031e316830b096e13946d381190256049c764829f0a3a0f6c1e481b906a63b6405d83f1018e001c2c64139801e1534185862d09ca139c25b801320d201c43c584e3079206e41bb800908d2031a099c49b09ba10a414f82c500b2158436e826706a21a1c1c18e250d4101460ab849f0932076c1ad82a906820aac1ee8050801f0a3c2a68133001e0d6409c829f1d92369c10e822f0452040c125815b051600ac11284ed01723894061802f068610741c3847f08e5)))) (q (q (q (ReplayFast.packedGroup 6 0x26e028800b053e007c6d3854d048a2d74764816d1d4a1a4c1838e09013619642ef409b8bba13b41d3860080a3002c6d3801f023a2a7c0ad816d1d920a7c00784bd00ea014411484010c5a07f40bc8b290a162bcc2b68007029235ec60e86db0302349a028c00b0a9a18b4096401f82b6002c764821d1b4e05b414f800f003e163c4a18051044a132c29c80f520fe012c18380070616297450b853105fe1304194809b06b23c840f1838881373b2414f84cb20fe001c3168da702da12f4170838a80a318b42c78da702da0a7c08f8051165209340da821280a313cc6d3813306b215da00fc00b02b6003c028801f0016369c0b68051060e089407a8539053e132c0ad8ec9043a003c04d8fbb06b2012c23f8f2109e204244e289c30b9e19447da410985fe2e2447e8b8d056e37ea04dc07501360bfc4dd88af135605a44d8409b80ea2e2447e8b8102d22e1200fc29f1b4e007c0818ec9043a05b45f786b90e2e14bc2fc807700ea0e744888bc313560e945db40518016026c028410582b6003c071c94305fe285a04dc16d1d9208a40da8da7023e084a034c8c914a6250c1d28a4080a3002c6d3811f1d9205b414f854d04763a941088ffd0c5a2ca2005c15b001e1fe400540198152066a005c15b001e27c400584e70032002c271815b001e0c1c308810109ee139426d84070c8e1d1435f86f700a2285c4a180691469014615e8a350306289a023d11b0a520a4c0f5403989c613da005c15b020a002c00c80470072003c0ad861114a62904275816b146900e61838019001600e4023c58f0b0500e6007815b00a2137401c400b82b6003c4f8800b02b6003c023830b051e0c1c14981d51556036404d8bef0d721dc4270812081370f0410d83df0aad011e005801902b6003c147804680a318444a18a1714820e5c525404780a20c1c0d98aab008e1f8407186a31386044c5e4404783662aac02385a1030d0146183843b1556153411c81670136114c0ab80511e16127c6648d3502fa33e40f3868d0d9e125a04dc1b31556184435c85f30c95002e007815b13e20c1c00584eb001e056c51a8a1705f6044419584ed144d002e183800a808f1ae43f085f913861cac34a8bc88073250c0b98a350b6e290408980288017056c007800b0032250c0ad800f0c2204043a286f714a628d40898f4709ee2902005c0470032056c007809b00160c1c080400b8c221f845f780e30d7236ac3b2873d0ee2040c29785f30bf20ca4387879309ba002c183879309ba2bcc01c8146801726ec4d889c3136e002c3bd8d7e80731e4c26e8af30eca1c3c08485bb09d200e2084cb8902e22fa204dc15b02ce003c16682b914be0bb44a186c30d8a19bc0b786110c8e1a6c38e873d14a61fdc3f9822304de3cd42f385bb07ee0fec2e98e4b013607e40cf81d2808f011c0ad8105801e27c2023c1050032056c0078135001e056c5558167059a038c35c8dab008e14cc29a82ed0fe61fdc51a86c3021219520d9cc51157106160898a3482f72a9c089895a820b003c0ad89f1060e13ac007815b01b200640b382cd0209051e5c789c502e22fc2082caab05da1fcc3fb89db12861b0c55f80e30d72011c08285330a6a195200cc15b001e27c40bd815b001e06140a384e711920a3c0d9830714ba006450b41b3851e0c1c2c781868217136c525401993b6094c110894302160c3435e86b7003206ca0c3c62d16d63644266414782f60a3c0c2800f02b6138c4648a35021e276c09a8146830b05ec0ad800f030a0a3c4648a5313b6061c51a418582b605ec007828f1192294c4ed81bb021607ec2ea809709d2289a0bdc15b001e05ec4f841698842187c27c816882f706140ad800f0c2223240bd84e71286042c18184e3146a02dc3a28a410dee06dc223842306b218ec52541b7865606ce2728a2682f7056c00788c914a605ec51a848f036505ee0ad800f14a6297c464861102f6072427581b706e1072e1fc8f348393056c0078303037713ac4a141b789d2250c2788a2703f614920c2c18508fe056c00789f1036e28d425088c9021e29041838a1705f600a20dbc4ad030b11fc0ad800f030a28d44f888c9036705bc08782fb073a0924211832b1496065e26f8a26830f088418082b4830b126c0bdc15b001e27c45208a53060e285c17d861f09f219120b9c2fb02df0c1c50b416b960a0aec79f416982d205ec0b78fe11e8d05a621085231bda1c640b5827082c73d1c6f083a482bf184421e412d853e3b246d3812d023a3a94594415b8b461ea2065c54308b2032c2e5858c826b0c1c06c412b83463992093caf3197504862f985312166193a088c6111b561d1415e87230dee0eca080c67915d20c0c4c940d981b229d417e8ae881b30c0417d8a8e80d3044c186405b88421a52022c66b09ad00e65cd8ba316f2267c6e78b9e801f15340078039005a006c11d8ec90242008c02d8045036d016e01c854d001e006c016823b032d011601c801b005a003c2a6823b024215340078039003600b411d8023060e3b2402d804500361534016823b00261e0c26f8b3902be073a022c05b001e00e42a6801b005a08ec76487c5060e008c7cb810301b201140e7405b8072030426e84eb0b2615340078039003600b411d8ec9060e008c3ef87830c222ce4024c487107221fc1cb87b88073003c2a68069053e) (ReplayFast.packedGroup 6 0xf2201ec009007a008c57d403d85922e2a014c00b000a0a7c6d380bd06b240840b68ec90c5e00247218e1b009a181c87f84e70b1217342c788c314b21e6c703400580160a7c764816d1b4e00f408c80050b420a3c1e9804a800b002c0b68da7007a04641ed8ec90c5a00a4116859d0512071c7608353201e19cc1e780048053002400590211b4e040c01e8065005100f60058da71d920a7c01e803f027a01ca01fc00b053e369c01e824d1d92001c037811d01620d4c01f859d051219cc76086d4807f18b4005829f1b4e00f4126816d00de09141209021153e00fc05881030012139c028858f0ada13b43068149083e01d46a08a2e80eb1dfc056406f80160a7c6d3803d049a18b4037853b019901be0058da702064084004802900160a7c6d3803d049a18b427980cc807f139c03a403988fe381a014ca59004628ec52c8d5f145d002e00580290072028401f84b7081214b41f683f10ce500fe005803900520c1c050862909c62cac09c80091476187c25b84e708120f4429684f11ca100a600584e700720024005814b00de0c1c2718029213636ec01f828d06160e3201fc0390012002c0a5806f1fb60ca4316828f08fe0284225803f0046043c07b403f81be04041248a348053002c004814b0b3a01ba005c0290072002c01f8b9d04d214ec063403f8b3a002a014c039001600a401f853b1fb616741cc811701fd00fe01f8039001600a40de82cd013a18b429d909b1fb616746988399045608cc19886a504d212f403a80e70482183405980870a1603ec5208ce3183a187c71a88d6807f0dcc005c029001600e40048dd900de0c1c04f80ee801700a401c800909d64084147800b149a28ec01f861f09f213b452b807700463d4c29086f50e3a0aec37c4077801228ec03b83f9081901de0848ba6805300e401480ab005214ec052803921363f6c1198331068201da052c03900520294055c22b21350296055802906e614ec31680390b3a426c7ed826907321a94119832904820294079814f032102ce01183410482021c57d40a580ea12f4285812100460292055cd310051028618583c8813b049c52940878d1e2bca03cc4f51bc63ec2014c029001201e426e8df3013901e601480790012021c04ec4f700dd021e004830707a212ac6f88791145e11fc5228423073901e60148009093a07bc0374029801200a451d8009149a008c18383d107dd00a609980091be211fc25784bb0f2228bc18383d1005228ea023cf2f1bc23ec201fc5ed09022f1a01cc03f00f204e401f803900f2139c27280130472011c14a403f80f2139c004803908c600fc03c858b0046021c59c847f0b4e105414985c306160d540ea40878b16186401184e301b639b201fc03901ee186400484630046183c03c8307010e39b423f809d01420d6401f8672813b138c06d403980f2139c03c809d015600e409e82948157027403c80ab0942436c1ac859d0c76028420a848508122c248018ec081430394126859d06b2298488681590511011e2d3804680ab028400e8055050102ae05581350166232452080b7128502ce27180788157052c03c409d80f200240a58a5880f3027405580790012293405d8126815702740598079020a02ac05dc4a905ae426a055c023015602ea082c009145e123408240b380f2044424a909b0afa13ac0598059168e10b2084c0af1475027603c809d0212054c0ed409d9a6201e404e8153020b00240118104813b002401184eb013a1d52087d0a70f7501e68108a53204227c4096810f095237e403c80ee821f40844ed8301026e28d409988c9091e0ad40878249043a0ca41514137a04234c409940198cba0062096c12d026e04f614984570a3d04de810813380122962096d02114a640840048a592042436c6988b2b14be29044f889db0b6e289c27c83011fa5049e4f482e91181048606f8137024d0446004857d08c50426183868a820b1ef459c40d387ce0fca063c55d0abe017403b401f8a863644358400f8c2a0e5a005c6130c2a2c02004c00902b6003c3fc40098016153400f80d302ca002c069801f0a9a031c00f800b0a9a3b240b6869303ca0f6c00483d481eb3b241178da70452085c14f84cb0c05034e00f84e7003e002c2a68ec902da369c6dd84e3037e0c2c0dc85390c5a139417087870711033614f860d02da0a446d340cb89c6132a05bc0b7146902a62a480a8817b047c38240a98a1e1c0a01ec62d007901ce1478e1a803f007c005816d1d920a7c2a685a1051e012e11d8ea500e641fc1498570803f002c6d3816d1d92056c0078611003e37d403281190136012c2c78943146a0f6c054822903fa0c1c5258af3080e05c450b40a99bea01946d3810302da3b2414f86110a9a08ec7528073060e2e8404085750e8a107c06986f7073a137c0c18728813705b4077404b801e0b3400582b3003e059c17586c11b4e04646fa815b02da3b24025822903fa0c1c0828af31d92087430886b90be63942025cdf500ca3b2410e8da702da18442a6823b1d4a414405e8693060e04f404086b90fc236ac2f9804b0d5a3942025c6110ebe2f6c31681030a9a012c06580d3019a137c35480a90e22193472881ed09f6398c2e984fd10ee1b7a028cda7048a18b454f8ec9053e12f4096831b0801007e0058da7003e05b4764829f00a2091404d822900ed)) (q (ReplayFast.packedGroup 6 0x3dc000801114be007c0668a590c22281401085a1005100864ed830514a609640fd86471496137434d84df146a1e3408681d6803f29644ed86110002281401084e1142e139c52582fd0132294a008c0f70002059c02485e10022007c222802189d628d43fc8daf1bce139c0f2810300b2294c07487a320a203142e48f2d07223c1c525401f8022276c07b8a590c2200040b38049019a007c50b82a11b5e379c715804d00b24144103806709b601a47e48716803f276c1828a590c22000450282ef053a117452584db14a62c147c68f87148229742e686eb0a86007c704401181ee29643088001140a00840668011142e038c7c380ab0b9a173c3638a5d1e1a01762a180ec8023008406680f714b21fe4000816700920a846d78de71c5608bc02e84e30022019c52980a9148207ec06f8a5c80bb28142898f1305f2297412885cf00b900863fc81670092100427580350066008451a8095142e0a842738a530f4605a42e38a40812b059c02484eb146a1fe420080f714b2000450280fb14ba139c52987a302d229040978a270656025408240fb800228142758a3501ee296430886210a623ce43b882d10846041207bc16701ee167401440f794a6059c024833f01ee297c07d83b107f203fc4ed8109019a1e340fd83050eca3da434c817e8213059c024800119de080c1988fda820b138452540ff8c26059c07d83b100920cfc51a84eb067603343c68f3303f62a8460040fba1b6289a07bc1670092000419f8cef0b4e16e458e82c7043a08d41e9810313b6047408f80cd146a011c3098a4b04fa065a033c3590c56019c24d885481eb006c02f8dd501e60b9c52940f380022a4c49140ef80022a4a00dc05f000227f4018863d0c4e006a018c03100020294043c175010d039e2a180010c560d6403585891c160b1206fc48909f226e206dc459019d00c600d803101c9031e84d822d000e0a2434b81c68037375400080c700be17fc06584f90036122427580cd03f6235a00dc0cb0002006c00080db02d216ba06dc00102d22d32065c00113f1031e00088b480bf017c0148d9d1191017e01484e70002183c013805f010e13947a7827907760874063839f0eb9031e00080291169017e31880c7005300a4251805f009300042f2804880bf00a400084a100be0b1c16582a51b7605dc0f9815c80bf00a425084e701b636ec6dc80cb00bd036e250800108ce0b12014c0db1b3a000406f85e50051037e6ce80db000228146ce84e7019a0004307802713fe13947a7909b13ea077c4e440db89c6367417384e71482033451a8ee709fe042a066c0cd05ce250a066c001125d031e0008fb28017108c00540bd86761c4a05dc0010dad02e62e78de4816f00042f240b38b520faa058c04f1dbd00c684d820b00020e3a003d027000e0392015c033005600c41dc40ad8efa0b1a055c6110ebd013e000804f11bd02960008a0481431734236409f8b0a15fc2c4409d8b4e0d2c2ec8ec0808f07ec02340998c4244ea04ac09514f9021e00085aa80db293451d84f9010e24f404c809d118601b46fd409d81322934043893d14ae28ec73187730ea6187c3f5837d14b218e400b854f0a86041c5084099949a28ec23f8487203a2962043ca4d1476021c036c06d0e29021e52b8a4d147613e42768a2120e212042758a2e80ef260c0898b4c80eb290417289e480e707ec293406f82f629d2007c00f223d017631088d880b706cc6288970805f00bc342864880a3109c27f8ece808f123c023404b846209e2024ca05156e27c200dc01b06ce2d342478b68807f00040ba40398002009a007c4ed041a09942738039001e139c01c85a7011a0834760833100ba3d6414181dd016208da01cc0e904d500567898609002900a656c800105c62812012c3590c560c4a00dc36711e5003e131823880171d443a7870917b606a2004cde7041e08f2002c3f10cf50006005829f004a0b1400084b7000a066407e4005804a00040058da7020601946aa800501860304004800f1fca0a5420a80988003009400280c30002055c254835903e211d4217905a8003002c6d38103004a01946aa8df5000a3cac14f80010012069c0078fe51ec2107c7c9801b0e02063c7e186610881006e43d888b1e7e219a007c00110e2217c6af88948017002c007800500523f3406185df04ad003e002800b0052003c2738d311f9a0dcc183800100361f7c3348b3909061f6a00dc0c30bbe00ac00d813b0112022c416889b113a1f0443385cf04a900a600d802d051e1362007c00b06e6003c0028fcd018600bc2ef80291f2e13846458f6105a616742e8402980160dcc002800f034e0c1c7e680010f6e20b443d87c100b6219a007c005060e002c7e6800109ba13ac007860f0fbe186c28680491cda38142b385cf15c9003e420882d10f61f040078884804b00140058001018202e4015801b0a760dcc7128029053e167401f80e521020d6419a8b5d0b9a08942738e5b05b2009423a80390f4100fe002800b06e600a414f8f6100160dcc0028029005600fc11284e10f2900fe698800a807b184c72640298f961e0417487f8801700243f58005800a002c014853b035a3b22014c0050016026c014800b000a0a7c6d380bd06b240840b68ec911ca18bc11484010c9200dc10b80f509960c2c1838e6b17a213c423f803d0a12) (ReplayFast.packedGroup 6 0x9c52540399596290a015c5a706be103c1a3833703c214f47188242804f02cc08880390c1e000401389fb141a1f8c4e98a45053a0b9c13c8235045a3e340118a47005607a2059c013043a044430780b3024a00040138a451272274c50e84490082173412882530c7e291a092c0391419006e173801a8223012c0008027148900e601c8a4504f2087402582a10c1e24e44e98de7040e094486d8041143902ce0598a45022200e45254111874602cc092893906fa044409340b3824a04b4098804b046204cc17f80b3136d04ce0598b86826304c44a882ff151504c617e8305131104b649c81271e2a0492093c30513a5049649c830313cd043651b8a43021a28aa090cf850a863e6208fce2f1f090476195815e821b04340b141198b9e1dcc32640d181a2150c33e41178dd2027206ec28301ba3e3c2b240ad8c1215140564111a03a12bc6d78de70542035c11782f903b2144a087cf81069e08a41dc410b9cd21312084c0ff00020a3c88d84db03ee10141db8436820b169c000801d19de030458e40ff89da1bb207dc0db061d0256000809516d1007600e802a81ef00044fd40f580022aba070c31d064a1632065c04f140902d60c289f0811b02744f1407580ea032a03ec2e5125901ee008809a80e30fe40318efb0652163c3b382f11f4d014e159803a80930024516403b80760b8c1738011203a11fc02484af1bb2278c0b489e4809300ec17182e7002200dc4f4403b82ce01240b385a3003500de25a901c805b023404780c3191900266ec802d00120122016c00119de00b41148037065e16fc228402d806e0cf4197800119de0d240008cef006e0cbc2df8009005a126c09880e1058900de000803b00130d6403884e90936002433684dd006e014c08d842909c60f2c275800100f605548698189071617bc7c580c307c60c3c0c5832701e901ee27480710936138c23a83e3051e3e2a038c42909d2126c004866d09ba00dc0298001070e01ec03e847508f2181419381250809014e83a847b210e0eac1c3906b017e01f201bc4e909ba014c01a803680a7002421483cb183602d400082ab063e00242148c1b00e2014a05ac02d1f9a03fa029c0090cda046c2148c1b079613ac274800100a60824051825f05560ac447f40378a9603ea004c06500120cbc19d8429079613ac24d84e909ba113c01b802d01fd00de08280a304be02d401b815103262f3407b4105847a084407dc25f01f503d601b83171ec50026197849b06b206ac004844f08520f2c27584e9000208240518e6102860c3c12e8677006d002624d835903560cec21483cb09d6000422784dd01ea41ac8698009061d03d626e84e3093606ac21483cb09d6000428880c31ca6114411e906901e903fe11e820881f717142c085c881ef0d8c1bc885481eb442410740f39ea2065206fc0df000203cc243853e81e7000406f854113c9037e06f806502a5037e318878f09c60702002c0c307b6001206bcf7b04c61ce205ec00f1569021e00080868173408402440b7851e01a2055d02101372324011803f1185008e01180318a2e167407a4023a042232484d8001016e08b4011838f1179008e86d88c11192008c3078781213602ac194855b0662026c37b80b70062080c025875d06fe22c2055c8c91172114c460861b0f1e1c4c31c87590e360f0c0e280688047008c19d84dd017a22fc157827309d20fd43c483451529026e46088bb084241ba034c01f01be0004501801f13de01a417188c709664072034c01f01be0df40008a03017228cc00f89ef14a2231c6e68dd9147d007e00f902114bd007e00080690566007a034c069147e02e452884870c6213e43f880ab004e231c52b8279045a08d41dc83310e262bea034c631056602e43f880690156231c032809b027e05d452b82791b0208b411a80d707720cc43898b3880d30acc000801f82ea295c13c8d81003e01a2030c56d00c1011e0868046806300c407a40ed81762cb2070c29f0631030611a83d28077126c01d40b989ce02e446380c109724072060c0c101bf02ec52f40c18172231c4a08065146613943098a250182297c009821d04fa2764025803f14ad030605c88c7096e136c524806514662504255862902c20b7c51f82951406181427f827f058e05341038a1481734084055c16700d2297a04ec00121ed00860108efa812b000429f405f8c2a0c043b2400f8a7a003c270809c8047008c25784b11191008e258805f004601a600083be80cf0ec400940238962019c01180bd09d6009c4614067807e126c25880671ba6245a033c06708fe02ba033c4b1095a12bc079405f895a12bc25880f3096211fc30c806700d218e43a78bdb012a017c055843521b62412055c49b096213a4480405f812a0cec02f4095807e019c25884e9120501a62588591017a230a033c4ad093612c423f806700d21644461406987f226d426e88dc80cf11fc1fc849b09620cec38989b5017213e448c805f8b3a3b02003c4db000d00a60008fa4800f001c2d3911b00bd001e0148067000e09dc0f54067800e141c10085990a0e073407086ae800f019c2d38415000e1aba033c0c301821452014c5a7193100867bd863e803f3cec0918de7000233bc2dc84448023004452f828f02ce03dc024801f0042285c1508daf1bce013402c84dd20a20862010c1670092))) (q (q (ReplayFast.packedGroup 6 0x14674385e1084e187c09787710e5e1d1c15685b4805b178400b8f13005a01263048106802f027402281150c2206741478001002e00ec068801b0a6213b400d84f50016188414c801f1d0e173c3ff84110ee2031438480092262033200fc0c1072a3b3c028842301ce002400f401780020a3c0d7819d0116035400b84ed09ea006c0058a7d0ee21c248988e6f01520e542648dbf225e012406f4045824e13ac27384ed051e2b0c00d809f0c2e3f6c1948307063e03dc022839501de042c327409f95860a3c84d83070b3a14ec705809e808b030405d80cd018a173c02240a9818a0024066404789d213b479582a1013a02e401184f5008e026c6d7810f1bce063410e80a90206030c08a801b04a2173c215853110a63d342c780330b06012a061c30905f203c475540038642044400140bf819202fc06180d281e70cfc01d403789c6139c01b80b5006e040c00c8da71bce12dc07940b5816a02e206dc4bf0a21009e217802680a3187c02840d19d660342065c001019502b62a380ac814f102c09240899d66036a02ac08900a90116240804480ab0154053413387f206946e1823f0e7901ce0398de11ad504c626d8026825f030426b84350b9a033c00d412d851e0362092c5db0aad0436582804a820b1374082400b8016043208bc00b0f6904560058a58816b002c05a40a580160292037c00b00dd01de00580768223002c3c640e38016038a06cc00b01b1016e005805a8203002c080410980161c42082c00b15e50206005808081ef002c08a40ef801625b2076c00b1059039e0058be481bf002c5ee40d780162c4a066c00b172903160058b9a8183002c5d540bb80162e8a05cc00b128502be0058ae88157002c56c40a180162d3204ec00b14a5025e00587f8812b002c3f9408d80162a9a043c00b158101f60058bf880f7002c5b4406d80162dca033c00b142d01860058a26809f002c559404b80162902021c00b14e900fe00589da8077002c4f8403380162812018c00b1305008e0058a34803f002c5e540118016004200dc00b14b90066005807a802f0314083401380660304349400f871e082c072400b802e007c005803101dd002e00f801b001e006400b8013001618c40328295145a16dc51c89d51abe040c59c8de705fa283a00fc019002e004c005803f010e0a545264019802e003c01f8019010e04245264019802e003c082800701dd005e00b80190037003c13c822d046a0004677858f0e260cc41dc801b0045006600c8517003e004c30c800b0c1e18e43a9837f015e274200cc5170032007e00980de8033005c0008631001e002c6778279046a08b400c83310e26004c00f89f9126e274417380ab167237a417e8a0a803f000400b8631001e33bc13c8235045a00641988713015d00662bd83b9019a008a00bc00f007e021c00b80ff1279005e01f800b002628ec4eb860f060a2c12009c00f002e004c2c780e68027004c00c800f007e021c0328a2f091a3f0c3a8800113fe187400589d70c1e412c7e482fd127a37a4508401780260064007803f010e0194517848d0016275c00089ff0a2e183c00b8a551f86333c3a88a111f9203a449e4019800200640074013801e0004009801984f208b41c740138016003c000803f010e293427284e70212136c222801301ae0862005c00f000200fc02580870fd60074087801909520d4400f800b149a139427380f7002606ac13f82a10825007e00780190b1e039c00b400b801e012c01f808700ca28bc246800100320a3c00f87eb021e00d44ff861d1f02007431c87570cbe429c52a80c5025e002c51080270142069200cc00f009600fc00c828f00d90066007804b007e28ec0438065145e007400089ff0c1e139427384b70212004c49e885904fe136c0ca802702060b0c3688d5f040e0442007c0010c1e00ec00781bd00320b94459807d0026018403389e9096e013c7cf827f051a138c26d80270da2277c1b28309081214b4278850500862b1c31f801715f5019e03086310002013c033831f00e9019e00c82e50c62019c076807d00020ccc1fc84870819018600c82e500fa003c0de8013043a0004030407da1b6013a033c00f037a019c015804e80cf00641728001001e06f4009828f043a018630789c704fa0cca00cc04f000201844e4800f13ba0c0c05c86310c1e01f404681130e8a1bdc08b80750952006486d89f4803306f41d88067012e0064190800280fb000400789dd06061864318860f09ba138c013913b01290186698860f001e00044ee830321b618c43a286f7037a004c1158117071e01d2007c001001e24bc00780010c62013c4ee861909ce13ac04e80950bc6018431c904b0602272414784ed00d2096c199400f85ca01f4275812509ce27a430e804f011a16f4030863904b602ec14780bd001e0f82030c0170e260ca4030812789c2009a092c00109da0cca049c093004d047e26e8026822328542c88a10821b2dcc5b88e87167d03de254857281eb137c0134061966e40e41c886f31e222f6c2f8403980c2047a013c0271bb2009c01b802706fa02ac51b8027203a12bc23f80f7007228ac3a1814108c1009e525800102ea009c52289fb01ea0b9c4f38023009637a4082844481672f1479e8e62804f02cc525802701ea279a059d01d095e12d41be84a7127204340554027a042) (ReplayFast.packedGroup 6 0xac08a8029006e02cc04e402b801603ca014c023084200040198621001a0184003801303061bcc37d86f717b61d9401280e309ce398c04e40258232006c13084c2803b1d2c3a287250dee1b8a009c6130045003607a84e5002613b403380b90046068c17f809d09ea0032009c007001600ec272804701e9002e009806700160c0c014400b8016185400e800100560984012807701f218847264025803a185432386bf014a0a64160821d004900ae30a86470d7e1c743b8801d000e006c0268041004a0874160811300450076016801d00161854159805b010e000c798802a805b008c009806704de00b4159800300e900b600e8421001602742408695017100760058027000200b400986150e3a1dc40338007012e00cc146830901f6188400e402d8002004c00385e100660b8c033809b00060a52009c00b0172004c17d86150ebe1b1c095813080270bec30a801300021d7c363871d0ee2001c03d86210059004e021861505f61d7c363871d0ee20a6c018808d00023e34009801a80630004003800b00720bec30a8055006100e630a80070002011400d85cf00710116003800102260ea4021800b0a2e01c401f402da2023c3479c802c8087002c30a82fb000e191c35f87650df61d7c363871d0ee20acc022821d008601841fc8049022a02e410f8223016a008c04a807f0306032c04885f5084a397c88084fb0ba6020a024c2fb001618540038049050a028c02b80eb0395012630a82fb0ebe1b1c1288b3a8087002c05c861505f61d7c3838023059e03d201ccf87006500ae00582b3011a01bc7a3804e8053002c05c401d9e72006a005c01d0016139c30a809d00ce0bec00080330132049a00ec017000e17840008444802700e4050400780d2004c147802900b6001c00e821d16561aec0224029800e007410e801300d20a3c11c8b47017a13b42d3812d01ba17ac081802a800f004c034828f0052001c00b805a800f004c034828f0052000c06b801d165608e40038b0513d100a600980af00d20a3c021801d16563de45b5801b00023f04055401da13601a4147801d0006004c01d803f060202c4029802b0136040c00084a90b2e0c3a00ec013007601a4147803f060200740038037009100760258013007601a4147803f06022cac582809c802701a402c801d00260b2c0818023013a3cfc025401380d20a3c0008cef002600a4116823507720062014c06900b2007414781a1004600fc04e804b1e7e2c1408182fd1bce019a00ec019051e000c00e84a900ba169c01480c680bb12a402e835903550176147805d00060c3a02ecec91c3603f202cc06900b20a3c05282cd0f5e006202cc007051e0a846d78de700b241440f28309082500b6016801a80ab18843af8e4d0d8e17342e78f0d00ba006a024c0b10055011600080b50091010600580b88057185432386bf00020122012c3090049009e18180b8804b36bc05b803b004a006c00580b90c2a0c0c38e87711e720c1c0224025851a0222001c017000a009c15980b5004e0acc02d80010c2a00940158005004e010415985a70526426c02a80028057009c0028001008201ac159805b0c2a00ac012c0b100490106034800100da009c159805b0c2a001401f805f0e8a1bec6e5807d0082006c024821d044204540318329175a008a03ec131007e01b40138071003601062e7804080e30acc02d861500e20874110811500c60ca405c809d0a0203d403040718c2a0092036c027000a01ae15980b4809b17dc79c40418082011631080328083009c159805b0c2a3932013c03b0542009c18a80450385009e020803b054223fc3158045004e18342a3804d0efa379a013c433004e01ac6d7404d80760a84002804c808300ec150862b0a862d94306802704c60a84020406b854236f41848eaa804b1aec0244005800a126c2148fbb06e207d4271811f014e036a004c061007e09f405c400589c610a4000862b0012126c012812902360dc400280010012126c214802508e20dc406d811e80a300fc18280b880930b0414c8032802b036400a805a80131274004801880830c2475582f8801300240208f9309363c7419e800108520d647dd806b06d9010624d811f08523c7419e84e300020d84872836b0c5611c40a880db000b400400240399e1a4404016c25101f1007e3a580710dca087469987370081005e276801f09ce00b4000812709d6008c00a803900d2027403083f9002e03942db402d80162ad200fc00b017a00562768015022a139c01682210602007c03084eb004616dc08e40459e5603b2016c03b1bd2006200fc1270016139c0748001003e13b4717862b0a8604842e485dd1e96400200fc00b09ce03a4000801f003237a427685431c1217340588115101a163c04e806900c213d4099401f8c56150c2768b6b1de6175c0938e2f01c2051405f90fe802f13d48688b3c802b00fc005c4e7024e005c00580151e26023c024400b851e006c276800b00fa007c183806c803f03041ca84f5008a045429886110c42007c2fe8fed0e1e1ddc53e400b89da005c0228115005a006c2e7800b01760e546e88a9b0f66037c39880090e461bdc0848a2d18c22eb410e8103057e3c9401d400b8036173c02281150a62184427a8e8700a2031400480cd0846002c1288b10801713d42f082f9052e0a9c46a86210015)) (q (ReplayFast.packedGroup 4 0x40078003000a1d7c383801301ce002c0d880c08027185400180050bfe173c082870c8013003c034800309d2001c00b8003001234c408b400980c2002402d803f0e3a1dc40018005013a02e400f804b086a006a004c0b10011003e1478007001e005466d801180060014086809c801f374c001400d86060102005c11f0005001e00180650031000e0008033000e000c177800d0016020400781a100a9003e00182ef000e167400785cd0b9e008400d400f801e17fc008400f801e426a008c003001a00fc01182fd0079002e00580ff0031000e001801700cd000e0118067001a001c2f0800300320a542db804b0016379c0818421073a0034028400b801600ea006c00b0076003419f8114801b00a400080330c4200340308023000e004c1958011013a00dc273809301721b445d680670de61bdc5ed80248023008c00680610656001c1fc8011003a026c247807900e6049c05c401d8022008c00680610656001c1fc80290002025c009800b007602b4087802b005a00bc6d787d301c60072017c2c311fd00b6005803b1f02008c00680610656379c16582c701c608740428daa805700d47c084a90aa2048c017838106f632c2008c023001a0184195800707f2002c01d81030022026c1658f81058e0874042887c8053003403080230096) (q (ReplayFast.packedGroup 1 0x13ac0804001800613a4003803b002e009c0058009019e173400180070076185400280010bfe3932005c00b000e0024006803a8017006c003803b0c2a) (ReplayFast.packedGroup 0 0x810800309c6000c6988001000e336c0088003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30468 : (runProg 6 (evenMask 217) (s30468,get4 s30468 0) p30468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h54 h63 h64 h80 h84 h94 h96 h100 h110 h115 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u46 := (R u110 Z2348 110)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u95 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96) u128 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u87 := (R u95 (R u88 (R u71 Z1163 71) 88) 95)
  have u24 := (R u88 Z1182 88)
  have u31 := (R u95 Z1553 95)
  have good : Claims4 f s30468 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4216,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z783 u32 32),(R (R Z5098 u20 20) u84 84),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z2053 u36 36),(R Z6041 u80 80),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4628,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z5218,Z1108,Z1108⟩,⟨Z2243,Z7031,Z2243,Z2243⟩,Z3413⟩,⟨⟨Z436,Z4850,Z436,Z436⟩,⟨(R u62 Z1518 62),Z5376,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2423,Z7339,Z2423,Z2423⟩,Z3719⟩,⟨⟨(R u28 Z563 28),Z4962,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u100 Z1863 100),Z5549,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u115 Z2659 115),(R (R Z3980 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4288,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R (R Z5142 u20 20) u84 84),Z882,Z882⟩,⟨(R u57 Z2086 57),Z6885,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z294,Z4734,Z294,Z294⟩,⟨(R u121 Z1268 121),Z5271,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2273 100),(R Z7075 u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3472⟩,⟨⟨Z477,Z4883,Z477,Z477⟩,⟨(R u65 Z1701 65),Z5399,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7480 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3776⟩,⟨⟨Z605,Z5012,Z605,Z605⟩,⟨Z1903,Z5734,Z1903,Z1903⟩,(R u115 (R u100 Z2698 100) 115),Z4044⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4416,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z916 u84 84),(R (R Z5163 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z2157 u46 46),Z6915,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R u71 Z324 71),(R (R Z4761 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1313,Z5296,Z1313,Z1313⟩,⟨Z2310,(R Z7198 u80 80),Z2310,Z2310⟩,Z3581⟩,⟨⟨Z503,(R (R Z4918 u20 20) u84 84),Z503,Z503⟩,⟨Z1757,Z5464,Z1757,Z1757⟩,⟨(R u121 Z2542 121),Z7675,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3829⟩,⟨⟨Z654,Z5045,Z654,Z654⟩,⟨(R (R Z1950 u46 46) u54 54),Z5771,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2764,Z4116⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4576,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,Z5193,Z1058,Z1058⟩,⟨Z2212,(R Z6942 u80 80),Z2212,Z2212⟩,Z3337⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4791,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R Z1391 u92 92),Z5333,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7285,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3663⟩,⟨⟨Z543,Z4941,Z543,Z543⟩,⟨(R u100 Z1847 100),Z5485,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2610 u122 122),Z7829,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3874⟩,⟨⟨(R u7 Z707 7),(R (R Z5077 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2010 71),Z5805,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2878,(R (R Z4158 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4240,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z5105 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z2061 100),Z6744,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4660,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),Z5225,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2249,(R Z7038 u80 80),Z2249,Z2249⟩,Z3427⟩,⟨⟨Z450,Z4859,Z450,Z450⟩,⟨(R u96 (R u95 Z1582 95) 96),Z5382,(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,⟨Z2438,Z7382,Z2438,Z2438⟩,Z3735⟩,⟨⟨Z574,Z4971,Z574,Z574⟩,⟨(R u100 Z1867 100),Z5570,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u115 Z2663 115),Z3990⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4304,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,(R (R Z5148 u20 20) u84 84),Z895,Z895⟩,⟨(R u121 Z2112 121),Z6889,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3048 121)⟩,⟨⟨Z298,Z4742,Z298,Z298⟩,⟨(R u121 Z1276 121),Z5277,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z2277 100),(R Z7080 u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3501⟩,⟨⟨Z481,Z4901,Z481,Z481⟩,⟨Z1712,Z5412,Z1712,Z1712⟩,⟨(R u110 Z2482 110),(R Z7484 u80 80),(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3794⟩,⟨⟨Z625,Z5017,Z625,Z625⟩,⟨Z1920,Z5748,Z1920,Z1920⟩,(R u100 Z2706 100),Z4058⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4526,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z942 u20 20) u51 51),(R (R Z5169 u20 20) u84 84),(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨(R Z2162 u46 46),Z6924,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u63 Z3228 63)⟩,⟨⟨(R u71 Z331 71),(R (R Z4766 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5310,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7213,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3591⟩,⟨⟨Z517,Z4923,Z517,Z517⟩,⟨(R (R Z1788 u36 36) u51 51),Z5469,(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,⟨(R u121 Z2550 121),Z7804,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3837⟩,⟨⟨Z660,(R (R Z5058 u20 20) u84 84),Z660,Z660⟩,⟨Z1977,Z5784,Z1977,Z1977⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4126 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4590,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u87 87),Z5199,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2224,Z6956,Z2224,Z2224⟩,Z3355⟩,⟨⟨(R u1 Z389 1),Z4797,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1410 28),Z5338,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z7293 u80 80),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3689⟩,⟨⟨Z547,Z4945,Z547,Z547⟩,⟨(R u100 Z1851 100),Z5492,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u115 Z2643 115),Z7836,(R u115 Z2643 115),(R u115 Z2643 115)⟩,Z3878⟩,⟨⟨(R u7 Z720 7),(R (R Z5081 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2018 71),Z5821,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R Z4166 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4256,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R (R Z5109 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z2069 100),Z6762,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z262,Z4683,Z262,Z262⟩,⟨(R u88 Z1224 88),Z5258,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2258,Z7061,Z2258,Z2258⟩,Z3445⟩,⟨⟨Z458,Z4866,Z458,Z458⟩,⟨(R u1 Z1663 1),Z5387,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2451 u127 127),(R Z7428 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3754⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4976,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1871,Z5708,Z1871,Z1871⟩,Z2677,Z4010⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4362,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,(R (R Z5153 u20 20) u84 84),Z908,Z908⟩,⟨(R u121 Z2123 121),Z6896,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3071⟩,⟨⟨(R u7 Z314 7),(R (R Z4751 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1282,Z5282,Z1282,Z1282⟩,⟨(R u100 Z2283 100),Z7147,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3517⟩,⟨⟨Z486,(R (R Z4907 u20 20) u84 84),Z486,Z486⟩,⟨(R u100 Z1741 100),Z5423,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2512 57),Z7554,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3805⟩,⟨⟨Z635,Z5027,Z635,Z635⟩,⟨Z1924,Z5755,Z1924,Z1924⟩,Z2735,Z4080⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4544,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z5175 u20 20) u84 84),Z1023,Z1023⟩,⟨(R Z2186 u122 122),Z6928,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4774,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1349 28),Z5320,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2332,Z7268,Z2332,Z2332⟩,Z3620⟩,⟨⟨Z523,Z4929,Z523,Z523⟩,⟨(R u100 Z1793 100),Z5474,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2576,Z7817,Z2576,Z2576⟩,Z3859⟩,⟨⟨(R Z675 u46 46),(R (R Z5064 u20 20) u84 84),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u7 Z1987 7),Z5792,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u63 Z2833 63),(R (R Z4134 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4600,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1081,Z5204,Z1081,Z1081⟩,⟨Z2234,Z7017,Z2234,Z2234⟩,Z3376⟩,⟨⟨(R u65 Z418 65),Z4809,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5366,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2401,(R Z7301 u80 80),Z2401,Z2401⟩,Z3696⟩,⟨⟨Z553,Z4950,Z553,Z553⟩,⟨(R u100 Z1855 100),Z5504,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u115 Z2648 115),Z7843,(R u115 Z2648 115),(R u115 Z2648 115)⟩,Z3882⟩,⟨⟨(R u71 Z746 71),(R (R Z5086 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2023 71),Z5835,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z2925 u118 118) u128 128),(R (R Z4180 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4276,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R (R Z5138 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z2075 100),Z6823,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z268,Z4714,Z268,Z268⟩,⟨(R u57 Z1239 57),Z5262,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2267 u36 36),Z7065,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3456⟩,⟨⟨Z469,Z4872,Z469,Z469⟩,⟨(R u65 Z1694 65),Z5393,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,(R Z7472 u80 80),Z2459,Z2459⟩,Z3760⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z5006,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨Z1894,Z5718,Z1894,Z1894⟩,(R u115 Z2693 115),Z4024⟩⟩,⟨⟨⟨Z35,Z4396,Z35,Z35⟩,⟨(R Z912 u84 84),(R (R Z5158 u20 20) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z2131,Z6900,Z2131,Z2131⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z318 71),(R (R Z4757 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z1299 28),Z5288,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2287,Z7161,Z2287,Z2287⟩,Z3534⟩,⟨⟨Z490,(R (R Z4913 u20 20) u84 84),Z490,Z490⟩,⟨(R u100 Z1751 100),Z5457,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2525 57),Z7660,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3824⟩,⟨⟨Z649,Z5038,Z649,Z649⟩,⟨Z1937,Z5761,Z1937,Z1937⟩,(R (R Z2744 u54 54) u61 61),Z4096⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4560,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,(R (R Z5181 u20 20) u84 84),Z1046,Z1046⟩,⟨Z2198,(R Z6938 u80 80),Z2198,Z2198⟩,Z3325⟩,⟨⟨(R u7 Z343 7),Z4781,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u95 Z1384 95),Z5325,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R Z2347 u125 125),Z7279,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3647⟩,⟨⟨Z535,Z4934,Z535,Z535⟩,⟨(R u115 (R u100 Z1799 100) 115),Z5479,(R u115 (R u100 Z1799 100) 115),(R u115 (R u100 Z1799 100) 115)⟩,⟨(R Z2586 u54 54),Z7824,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3863⟩,⟨⟨(R u110 Z685 110),(R (R Z5070 u20 20) u84 84),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u7 Z1995 7),Z5798,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2854,(R (R Z4150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4614,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1098 u24 24) u54 54),Z5211,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2239,Z7025,Z2239,Z2239⟩,Z3385⟩,⟨⟨(R u65 Z427 65),Z4817,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5371,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u63 Z2407 63),Z7318,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3712⟩,⟨⟨Z557,Z4957,Z557,Z557⟩,⟨(R u100 Z1859 100),Z5540,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u115 Z2655 115),Z7849,(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z3958⟩,⟨⟨Z762,(R (R Z5093 u20 20) u84 84),Z762,Z762⟩,⟨Z2044,Z5850,Z2044,Z2044⟩,(R u57 Z2945 57),(R (R Z4184 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4220,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R (R Z5099 u20 20) u84 84),Z811,Z811⟩,⟨(R Z2055 u36 36),Z6713,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4636,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 Z1114 88),Z5219,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2245,Z7032,Z2245,Z2245⟩,Z3422⟩,⟨⟨Z440,Z4853,Z440,Z440⟩,⟨(R u62 Z1519 62),Z5378,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2428,Z7376,Z2428,Z2428⟩,Z3722⟩,⟨⟨Z564,Z4964,Z564,Z564⟩,⟨(R u100 Z1864 100),Z5552,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u115 Z2660 115),Z3984⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4292,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z884,(R (R Z5144 u20 20) u84 84),Z884,Z884⟩,⟨(R u57 Z2089 57),(R Z6886 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3034 57)⟩,⟨⟨Z295,Z4735,Z295,Z295⟩,⟨(R u121 Z1270 121),Z5273,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2274,(R Z7076 u80 80),Z2274,Z2274⟩,Z3491⟩,⟨⟨Z478,Z4887,Z478,Z478⟩,⟨(R u65 Z1703 65),Z5401,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7481 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3778⟩,⟨⟨Z609,Z5013,Z609,Z609⟩,⟨Z1911,Z5736,Z1911,Z1911⟩,(R u115 (R u100 Z2700 100) 115),(R (R Z4050 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4516,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R (R Z5165 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2159 u46 46),(R Z6917 u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z326 71),(R (R Z4762 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1322,Z5299,Z1322,Z1322⟩,⟨Z2313,(R Z7199 u80 80),Z2313,Z2313⟩,Z3582⟩,⟨⟨Z506,(R (R Z4919 u20 20) u84 84),Z506,Z506⟩,⟨Z1763,Z5465,Z1763,Z1763⟩,⟨(R u121 (R u115 Z2544 115) 121),Z7678,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,Z3830⟩,⟨⟨Z655,Z5052,Z655,Z655⟩,⟨(R u110 Z1952 110),Z5772,(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4580,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1067,Z5194,Z1067,Z1067⟩,⟨Z2213,(R Z6944 u80 80),Z2213,Z2213⟩,Z3351⟩,⟨⟨(R u71 Z367 71),Z4793,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1397 28),Z5334,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7287,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3670⟩,⟨⟨Z544,Z4942,Z544,Z544⟩,⟨(R u100 Z1848 100),Z5486,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7832,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3875⟩,⟨⟨(R u7 Z710 7),(R (R Z5078 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2012 71),Z5812,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2884,(R (R Z4160 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4246,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R Z5106 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z2062 100),(R Z6749 u80 80),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4668,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z5227,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2252,Z7050,Z2252,Z2252⟩,Z3428⟩,⟨⟨Z452,Z4860,Z452,Z452⟩,⟨(R u96 (R u95 Z1585 95) 96),Z5383,(R u96 (R u95 Z1585 95) 96),(R u96 (R u95 Z1585 95) 96)⟩,⟨(R Z2448 u127 127),Z7391,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3737⟩,⟨⟨Z576,Z4972,Z576,Z576⟩,⟨(R u100 Z1868 100),Z5575,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u115 Z2664 115),Z3992⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4306,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z897,(R (R Z5149 u20 20) u84 84),Z897,Z897⟩,⟨(R u121 Z2117 121),Z6893,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 (R u115 Z3058 115) 121)⟩,⟨⟨(R u7 Z304 7),Z4744,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),Z5278,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2278,(R Z7081 u80 80),Z2278,Z2278⟩,Z3503⟩,⟨⟨Z482,(R (R Z4904 u20 20) u84 84),Z482,Z482⟩,⟨Z1729,Z5413,Z1729,Z1729⟩,⟨Z2485,(R Z7488 u80 80),Z2485,Z2485⟩,Z3799⟩,⟨⟨Z626,Z5019,Z626,Z626⟩,⟨Z1921,Z5750,Z1921,Z1921⟩,(R u100 Z2709 100),Z4060⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4528,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z943 u51 51),(R (R Z5170 u20 20) u84 84),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u110 Z2169 110),Z6925,(R u110 Z2169 110),(R u110 Z2169 110)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4768,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5316,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7236,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3595⟩,⟨⟨Z518,Z4926,Z518,Z518⟩,⟨(R (R Z1789 u36 36) u51 51),Z5470,(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,⟨(R u121 Z2551 121),Z7808,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3840⟩,⟨⟨Z663,(R (R Z5059 u20 20) u84 84),Z663,Z663⟩,⟨(R u7 Z1981 7),Z5786,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2771 u125 125),(R (R Z4128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4594,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1074,Z5200,Z1074,Z1074⟩,⟨Z2226,Z6957,Z2226,Z2226⟩,Z3357⟩,⟨⟨(R u1 Z392 1),Z4803,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u28 Z1417 28) u32 32),Z5363,(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7295 u80 80),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3690⟩,⟨⟨(R u28 Z549 28),Z4946,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u100 Z1852 100),Z5495,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u115 Z2645 115),Z7837,(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3879⟩,⟨⟨(R u7 Z723 7),(R (R Z5082 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2019 71),Z5824,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u88 Z2911 88),(R (R Z4168 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4260,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R Z5111 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2070,(R Z6789 u80 80),Z2070,Z2070⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z265,Z4684,Z265,Z265⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5259,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2261,Z7062,Z2261,Z2261⟩,Z3446⟩,⟨⟨Z459,Z4868,Z459,Z459⟩,⟨(R u1 Z1666 1),Z5388,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2452 u127 127),(R Z7462 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3756⟩,⟨⟨(R Z594 u80 80),Z4977,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1877,Z5713,Z1877,Z1877⟩,(R (R Z2687 u36 36) u51 51),Z4012⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R (R Z5154 u20 20) u84 84),Z909,Z909⟩,⟨(R u121 Z2125 121),Z6897,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u28 Z3080 28)⟩,⟨⟨(R u7 Z315 7),(R (R Z4752 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1288,Z5283,Z1288,Z1288⟩,⟨Z2284,Z7155,Z2284,Z2284⟩,Z3519⟩,⟨⟨Z487,(R (R Z4910 u20 20) u84 84),Z487,Z487⟩,⟨Z1744,Z5424,Z1744,Z1744⟩,⟨(R u57 Z2515 57),Z7558,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3806⟩,⟨⟨Z644,Z5029,Z644,Z644⟩,⟨Z1925,Z5757,Z1925,Z1925⟩,(R (R Z2740 u54 54) u61 61),Z4082⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4546,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R (R Z5176 u20 20) u84 84),Z1032,Z1032⟩,⟨Z2189,Z6931,Z2189,Z2189⟩,Z3318⟩,⟨⟨(R u7 Z338 7),Z4776,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u95 Z1378 95),Z5321,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2334,Z7274,Z2334,Z2334⟩,Z3642⟩,⟨⟨Z525,Z4930,Z525,Z525⟩,⟨(R u115 (R u100 Z1794 100) 115),Z5475,(R u115 (R u100 Z1794 100) 115),(R u115 (R u100 Z1794 100) 115)⟩,⟨(R Z2581 u54 54),Z7818,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3860⟩,⟨⟨(R Z676 u46 46),(R (R Z5065 u20 20) u84 84),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u7 Z1990 7),Z5793,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 Z2834 63),(R (R Z4136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4608,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1082,Z5205,Z1082,Z1082⟩,⟨Z2236,Z7020,Z2236,Z2236⟩,Z3380⟩,⟨⟨(R u65 Z421 65),Z4811,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5367,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2402,(R Z7303 u80 80),Z2402,Z2402⟩,Z3707⟩,⟨⟨(R u28 Z554 28),Z4952,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1856 100),Z5506,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u115 Z2649 115),Z7845,(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3883⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z5088 u20 20) u84 84),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z2024,Z5839,Z2024,Z2024⟩,(R u57 Z2939 57),(R (R Z4181 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4278,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R (R Z5139 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2076,Z6866,Z2076,Z2076⟩,(R u57 Z3021 57)⟩,⟨⟨Z270,Z4716,Z270,Z270⟩,⟨(R u57 Z1242 57),Z5264,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2270 100),Z7067,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3458⟩,⟨⟨Z470,Z4874,Z470,Z470⟩,⟨(R u65 Z1695 65),Z5394,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2461,(R Z7474 u80 80),Z2461,Z2461⟩,Z3762⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z5008,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1895,Z5723,Z1895,Z1895⟩,(R u115 Z2694 115),Z4028⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4400,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z913 u84 84),(R (R Z5159 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2136,Z6909,Z2136,Z2136⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R u71 Z319 71),(R (R Z4758 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1300 28),Z5290,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u100 Z2288 100),Z7167,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3566⟩,⟨⟨Z491,(R (R Z4914 u20 20) u84 84),Z491,Z491⟩,⟨(R u100 Z1752 100),Z5458,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 (R u115 Z2535 115) 121),Z7668,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,Z3826⟩,⟨⟨Z651,Z5040,Z651,Z651⟩,⟨(R (R Z1945 u46 46) u54 54),Z5766,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2757,Z4100⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4562,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1047,(R (R Z5187 u20 20) u84 84),Z1047,Z1047⟩,⟨Z2204,(R Z6939 u80 80),Z2204,Z2204⟩,Z3326⟩,⟨⟨(R u71 Z361 71),Z4782,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u95 Z1385 95),Z5329,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7280,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3649⟩,⟨⟨Z538,Z4935,Z538,Z538⟩,⟨(R u115 Z1805 115),Z5481,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨Z2602,Z7825,Z2602,Z2602⟩,Z3866⟩,⟨⟨(R u110 Z687 110),(R (R Z5071 u20 20) u84 84),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u7 Z1996 7),Z5799,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u115 Z2857 115),(R (R Z4152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4616,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1101 u54 54),Z5212,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2240,Z7027,Z2240,Z2240⟩,Z3386⟩,⟨⟨(R u65 Z428 65),Z4819,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1507 62),Z5373,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u63 Z2409 63),Z7336,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3713⟩,⟨⟨(R u28 Z558 28),Z4958,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u100 Z1860 100),Z5542,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u115 Z2656 115),Z7850,(R u115 Z2656 115),(R u115 Z2656 115)⟩,Z3974⟩,⟨⟨Z771,(R (R Z5094 u20 20) u84 84),Z771,Z771⟩,⟨Z2050,Z5858,Z2050,Z2050⟩,(R u57 Z2946 57),Z4192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4224,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z5100 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z2057 100),Z6731,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4644,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5220,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2246,Z7033,Z2246,Z2246⟩,Z3424⟩,⟨⟨Z446,Z4855,Z446,Z446⟩,⟨(R u62 Z1520 62),Z5379,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2432,Z7377,Z2432,Z2432⟩,Z3732⟩,⟨⟨(R u28 Z565 28),Z4968,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u100 Z1865 100),Z5557,(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u115 Z2661 115),Z3986⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4298,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z885 u20 20),(R (R Z5145 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u57 Z2091 57),Z6887,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 (R u115 Z3046 115) 121)⟩,⟨⟨Z296,Z4736,Z296,Z296⟩,⟨(R u121 Z1271 121),Z5274,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2275,(R Z7077 u80 80),Z2275,Z2275⟩,Z3493⟩,⟨⟨Z479,Z4892,Z479,Z479⟩,⟨(R u65 Z1704 65),Z5404,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7482 u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3780⟩,⟨⟨Z615,Z5014,Z615,Z615⟩,⟨Z1914,Z5739,Z1914,Z1914⟩,Z2703,(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4520,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z940 u20 20) u51 51),(R (R Z5166 u20 20) u84 84),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨Z2160,Z6918,Z2160,Z2160⟩,(R u62 Z3190 62)⟩,⟨⟨(R u71 Z327 71),(R (R Z4764 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5301,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7200 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3583⟩,⟨⟨Z514,Z4921,Z514,Z514⟩,⟨Z1765,Z5466,Z1765,Z1765⟩,⟨(R u121 (R u115 Z2547 115) 121),Z7798,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3833⟩,⟨⟨Z657,Z5054,Z657,Z657⟩,⟨(R u110 Z1955 110),Z5775,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4582,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u87 87),Z5197,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2216,(R Z6945 u80 80),Z2216,Z2216⟩,Z3352⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4795,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u28 Z1398 28),Z5336,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z7288,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3675⟩,⟨⟨Z545,Z4943,Z545,Z545⟩,⟨(R u100 Z1849 100),Z5488,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7834,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3876⟩,⟨⟨(R u7 Z714 7),(R (R Z5079 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2013 71),Z5814,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4162 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4248,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R (R Z5107 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z2067 100),Z6760,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4680,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u96 (R u88 Z1222 88) 96),Z5231,(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨Z2254,Z7054,Z2254,Z2254⟩,Z3430⟩,⟨⟨Z453,Z4861,Z453,Z453⟩,⟨(R u95 Z1591 95),Z5384,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2449,Z7392,Z2449,Z2449⟩,Z3738⟩,⟨⟨Z581,Z4973,Z581,Z581⟩,⟨(R u100 Z1869 100),Z5582,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u115 Z2665 115),Z3996⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4308,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z899,(R (R Z5150 u20 20) u84 84),Z899,Z899⟩,⟨(R u121 Z2119 121),Z6894,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 (R u115 Z3059 115) 121)⟩,⟨⟨(R u7 Z305 7),Z4745,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1279 121),Z5279,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2279 100),Z7112,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3505⟩,⟨⟨Z483,(R (R Z4905 u20 20) u84 84),Z483,Z483⟩,⟨(R u100 Z1739 100),Z5415,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2505 u80 80) u128 128),Z7506,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3801⟩,⟨⟨Z628,Z5022,Z628,Z628⟩,⟨Z1922,Z5753,Z1922,Z1922⟩,Z2719,Z4064⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4532,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u115 Z958 115),(R (R Z5172 u20 20) u84 84),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z2171,Z6926,Z2171,Z2171⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z334,Z4770,Z334,Z334⟩,⟨Z1341,Z5317,Z1341,Z1341⟩,⟨(R u110 Z2325 110),Z7266,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3596⟩,⟨⟨Z519,Z4927,Z519,Z519⟩,⟨(R (R Z1790 u36 36) u51 51),Z5471,(R (R Z1790 u36 36) u51 51),(R (R Z1790 u36 36) u51 51)⟩,⟨Z2560,Z7811,Z2560,Z2560⟩,Z3854⟩,⟨⟨Z664,(R (R Z5062 u20 20) u84 84),Z664,Z664⟩,⟨(R u7 Z1984 7),Z5789,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2825,(R (R Z4130 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4595,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1075 u87 87),Z5201,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2228,Z6975,Z2228,Z2228⟩,Z3359⟩,⟨⟨(R u1 Z398 1),Z4804,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5364,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z7299 u80 80),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3691⟩,⟨⟨Z551,Z4948,Z551,Z551⟩,⟨(R u100 Z1853 100),Z5497,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u115 Z2646 115),Z7838,(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z3880⟩,⟨⟨(R u71 Z742 71),(R (R Z5084 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2021 71),Z5826,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u88 Z2914 88),(R (R Z4176 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4272,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R Z5112 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z2073 100),(R Z6790 u80 80),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z266,Z4688,Z266,Z266⟩,⟨(R u88 (R (R Z1231 u84 84) u87 87) 88),Z5260,(R u88 (R (R Z1231 u84 84) u87 87) 88),(R u88 (R (R Z1231 u84 84) u87 87) 88)⟩,⟨(R Z2264 u36 36),Z7063,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3449⟩,⟨⟨Z461,Z4869,Z461,Z461⟩,⟨(R u1 Z1672 1),Z5390,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2453 u127 127),(R Z7463 u80 80),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3758⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5002,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1879,Z5715,Z1879,Z1879⟩,(R (R (R Z2689 u20 20) u36 36) u51 51),Z4014⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4384,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z910,(R (R Z5155 u20 20) u84 84),Z910,Z910⟩,⟨(R u121 Z2126 121),Z6898,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u28 Z3081 28)⟩,⟨⟨(R u7 Z316 7),(R (R Z4753 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z1291 28),Z5285,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u100 Z2285 100),Z7158,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3521⟩,⟨⟨Z488,(R (R Z4911 u20 20) u84 84),Z488,Z488⟩,⟨Z1746,Z5425,Z1746,Z1746⟩,⟨(R u57 Z2516 57),Z7562,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3808⟩,⟨⟨Z646,Z5032,Z646,Z646⟩,⟨Z1928,Z5758,Z1928,Z1928⟩,(R (R Z2741 u54 54) u61 61),Z4084⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4554,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,(R (R Z5179 u20 20) u84 84),Z1038,Z1038⟩,⟨Z2194,(R Z6932 u80 80),Z2194,Z2194⟩,Z3319⟩,⟨⟨(R u7 Z339 7),Z4777,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u95 Z1379 95),Z5323,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2336,Z7276,Z2336,Z2336⟩,Z3644⟩,⟨⟨Z526,Z4931,Z526,Z526⟩,⟨(R u100 Z1796 100),Z5477,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2582 u54 54),Z7820,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3861⟩,⟨⟨(R Z677 u46 46),(R (R Z5066 u20 20) u84 84),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u7 Z1992 7),Z5794,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2848 u51 51),(R (R Z4146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4612,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1084,Z5206,Z1084,Z1084⟩,⟨Z2237,Z7021,Z2237,Z2237⟩,Z3382⟩,⟨⟨(R u65 Z422 65),Z4815,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 Z1484 95),Z5369,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u63 Z2404 63),(R Z7305 u80 80),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3708⟩,⟨⟨Z555,Z4955,Z555,Z555⟩,⟨(R u100 Z1857 100),Z5538,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u115 Z2651 115),Z7847,(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z3884⟩,⟨⟨(R u71 Z749 71),(R (R Z5091 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2030,Z5841,Z2030,Z2030⟩,(R u57 Z2940 57),(R (R Z4182 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4280,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R (R Z5140 u20 20) u84 84),Z864,Z864⟩,⟨Z2080,Z6878,Z2080,Z2080⟩,(R u57 Z3022 57)⟩,⟨⟨Z271,Z4724,Z271,Z271⟩,⟨(R u57 Z1248 57),Z5266,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2271,(R Z7068 u80 80),Z2271,Z2271⟩,Z3469⟩,⟨⟨Z472,Z4876,Z472,Z472⟩,⟨(R u65 Z1698 65),Z5395,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,(R Z7476 u80 80),Z2463,Z2463⟩,Z3763⟩,⟨⟨Z599,Z5009,Z599,Z599⟩,⟨Z1897,Z5725,Z1897,Z1897⟩,(R u115 (R u100 Z2695 100) 115),Z4036⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4408,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z914 u84 84),(R (R Z5161 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2145,Z6911,Z2145,Z2145⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z320 71),(R (R Z4759 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1302 28),Z5292,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2291,Z7186,Z2291,Z2291⟩,Z3568⟩,⟨⟨Z492,(R (R Z4915 u20 20) u84 84),Z492,Z492⟩,⟨(R u100 Z1753 100),Z5460,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2538 121),Z7669,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3827⟩,⟨⟨Z652,Z5043,Z652,Z652⟩,⟨(R (R Z1948 u46 46) u54 54),Z5768,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2758,Z4108⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,(R (R Z5188 u20 20) u84 84),Z1054,Z1054⟩,⟨Z2207,(R Z6940 u80 80),Z2207,Z2207⟩,Z3328⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4788,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u95 Z1386 95),Z5330,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7281,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3651⟩,⟨⟨Z540,Z4937,Z540,Z540⟩,⟨(R u100 Z1845 100),Z5482,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7826,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3868⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5073 u20 20) u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u7 Z1997 7),Z5800,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u115 Z2863 115),(R (R Z4154 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4622,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1102 u24 24) u54 54),Z5215,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2241,Z7028,Z2241,Z2241⟩,Z3388⟩,⟨⟨(R u65 Z430 65),Z4824,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1509 62),Z5374,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2411 63),Z7337,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3716⟩,⟨⟨(R u28 Z560 28),Z4959,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u100 Z1861 100),Z5544,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u115 Z2657 115),Z7851,(R u115 Z2657 115),(R u115 Z2657 115)⟩,Z3976⟩,⟨⟨(R Z779 u32 32),(R (R Z5095 u20 20) u84 84),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z2051 u36 36),Z5860,(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R u57 Z2947 57),Z4200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4228,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R (R Z5104 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2059,(R Z6733 u80 80),Z2059,Z2059⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4658,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z5224,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,Z7036,Z2248,Z2248⟩,Z3425⟩,⟨⟨Z447,Z4857,Z447,Z447⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5380,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2434,Z7381,Z2434,Z2434⟩,Z3733⟩,⟨⟨(R u28 Z566 28),Z4969,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u100 Z1866 100),Z5564,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u115 Z2662 115),Z3988⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4300,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),(R (R Z5146 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u57 Z2095 57),Z6888,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3047 121)⟩,⟨⟨Z297,Z4737,Z297,Z297⟩,⟨(R u121 Z1274 121),Z5275,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z2276 100),(R Z7078 u80 80),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3498⟩,⟨⟨Z480,Z4899,Z480,Z480⟩,⟨Z1706,Z5406,Z1706,Z1706⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7483 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3782⟩,⟨⟨Z618,Z5015,Z618,Z618⟩,⟨Z1919,Z5741,Z1919,Z1919⟩,(R u100 Z2704 100),Z4056⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z941 u20 20) u51 51),(R (R Z5168 u20 20) u84 84),(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨(R Z2161 u46 46),Z6920,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z329 71),(R (R Z4765 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5308,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7212,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3589⟩,⟨⟨Z515,Z4922,Z515,Z515⟩,⟨(R Z1787 u36 36),Z5467,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z7802,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3835⟩,⟨⟨Z658,(R (R Z5057 u20 20) u84 84),Z658,Z658⟩,⟨(R Z1973 u118 118),Z5777,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4125 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4584,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u87 87),Z5198,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2219,Z6955,Z2219,Z2219⟩,Z3353⟩,⟨⟨Z387,Z4796,Z387,Z387⟩,⟨(R u28 Z1404 28),Z5337,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7292,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3677⟩,⟨⟨Z546,Z4944,Z546,Z546⟩,⟨(R u100 Z1850 100),Z5490,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u115 Z2642 115),Z7835,(R u115 Z2642 115),(R u115 Z2642 115)⟩,Z3877⟩,⟨⟨(R u7 Z716 7),(R (R Z5080 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2016 71),Z5819,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R Z4164 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4254,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R Z5108 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z2068 100),Z6761,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4681,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 (R u88 Z1223 88) 96),Z5233,(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2255,Z7056,Z2255,Z2255⟩,Z3443⟩,⟨⟨Z456,Z4862,Z456,Z456⟩,⟨(R (R u95 (R Z1605 u87 87) 95) u127 127),Z5386,(R (R u95 (R Z1605 u87 87) 95) u127 127),(R (R u95 (R Z1605 u87 87) 95) u127 127)⟩,⟨(R Z2450 u127 127),Z7393,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3739⟩,⟨⟨Z587,Z4975,Z587,Z587⟩,⟨(R u100 Z1870 100),Z5584,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z2666,Z4008⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4332,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,(R (R Z5151 u20 20) u84 84),Z907,Z907⟩,⟨(R u121 Z2121 121),Z6895,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z306 7),Z4749,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1280 121),Z5281,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2282 100),Z7146,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3506⟩,⟨⟨Z485,(R (R Z4906 u20 20) u84 84),Z485,Z485⟩,⟨(R u100 Z1740 100),Z5421,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2507,Z7543,Z2507,Z2507⟩,Z3803⟩,⟨⟨Z631,Z5025,Z631,Z631⟩,⟨Z1923,Z5754,Z1923,Z1923⟩,Z2731,Z4068⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4540,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5174 u20 20) u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u110 Z2180 110),Z6927,(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z335 7),Z4773,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1344 28),Z5318,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u110 Z2330 110),Z7267,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3613⟩,⟨⟨Z522,Z4928,Z522,Z522⟩,⟨(R Z1791 u51 51),Z5473,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z2563,Z7814,Z2563,Z2563⟩,Z3858⟩,⟨⟨Z669,(R (R Z5063 u20 20) u84 84),Z669,Z669⟩,⟨(R u7 Z1986 7),Z5790,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u63 Z2827 63),(R (R Z4132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4596,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,Z5202,Z1076,Z1076⟩,⟨Z2233,Z6976,Z2233,Z2233⟩,Z3373⟩,⟨⟨(R u65 Z415 65),Z4806,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,Z5365,Z1447,Z1447⟩,⟨(R u110 Z2396 110),(R Z7300 u80 80),(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3692⟩,⟨⟨(R u28 Z552 28),Z4949,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u100 Z1854 100),Z5503,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u115 Z2647 115),Z7840,(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z3881⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z5085 u20 20) u84 84),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u71 Z2022 71),Z5833,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u88 Z2923 88),(R (R Z4178 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4274,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R Z5113 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z2074 100),(R Z6791 u80 80),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3018⟩,⟨⟨Z267,Z4712,Z267,Z267⟩,⟨Z1235,Z5261,Z1235,Z1235⟩,⟨(R Z2266 u36 36),Z7064,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3454⟩,⟨⟨Z467,Z4870,Z467,Z467⟩,⟨(R u65 Z1692 65),Z5391,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R Z7467 u80 80),Z2454,Z2454⟩,Z3759⟩,⟨⟨(R Z596 u92 92),Z5003,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1893,Z5717,Z1893,Z1893⟩,(R (R (R Z2691 u20 20) u36 36) u51 51),Z4020⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4392,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z911 u84 84),(R (R Z5157 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u121 Z2128 121),Z6899,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u7 Z317 7),(R (R Z4754 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1293,Z5286,Z1293,Z1293⟩,⟨(R u100 Z2286 100),Z7160,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3531⟩,⟨⟨Z489,(R (R Z4912 u20 20) u84 84),Z489,Z489⟩,⟨(R u100 Z1750 100),Z5454,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2524 57),Z7627,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3823⟩,⟨⟨Z647,Z5034,Z647,Z647⟩,⟨Z1931,Z5759,Z1931,Z1931⟩,(R (R Z2743 u54 54) u61 61),Z4092⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4556,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,(R (R Z5180 u20 20) u84 84),Z1044,Z1044⟩,⟨Z2196,(R Z6934 u80 80),Z2196,Z2196⟩,Z3322⟩,⟨⟨(R u7 Z341 7),Z4780,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1381,Z5324,Z1381,Z1381⟩,⟨Z2339,Z7278,Z2339,Z2339⟩,Z3645⟩,⟨⟨Z529,Z4933,Z529,Z529⟩,⟨(R u115 (R u100 Z1797 100) 115),Z5478,(R u115 (R u100 Z1797 100) 115),(R u115 (R u100 Z1797 100) 115)⟩,⟨(R Z2585 u54 54),Z7821,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3862⟩,⟨⟨(R Z678 u46 46),(R (R Z5067 u20 20) u84 84),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u7 Z1993 7),Z5796,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u115 Z2852 115),(R (R Z4148 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4613,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1093,Z5208,Z1093,Z1093⟩,⟨Z2238,Z7024,Z2238,Z2238⟩,Z3384⟩,⟨⟨(R u65 Z424 65),Z4816,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 Z1487 95),Z5370,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2405,Z7308,Z2405,Z2405⟩,Z3710⟩,⟨⟨(R u28 Z556 28),Z4956,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u100 Z1858 100),Z5539,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u115 Z2652 115),Z7848,(R u115 Z2652 115),(R u115 Z2652 115)⟩,Z3885⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z5092 u20 20) u84 84),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z2038,Z5848,Z2038,Z2038⟩,(R u57 Z2941 57),(R (R Z4183 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4284,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,(R (R Z5141 u20 20) u84 84),Z873,Z873⟩,⟨Z2083,Z6884,Z2083,Z2083⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z290,(R (R Z4733 u20 20) u84 84),Z290,Z290⟩,⟨(R u121 Z1265 121),Z5270,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2272,(R Z7070 u80 80),Z2272,Z2272⟩,Z3471⟩,⟨⟨Z476,Z4877,Z476,Z476⟩,⟨(R u65 Z1700 65),Z5397,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,(R Z7477 u80 80),Z2472,Z2472⟩,Z3775⟩,⟨⟨Z602,Z5010,Z602,Z602⟩,⟨Z1902,Z5730,Z1902,Z1902⟩,(R u115 Z2697 115),Z4042⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4412,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z915,(R (R Z5162 u20 20) u84 84),Z915,Z915⟩,⟨Z2151,Z6912,Z2151,Z2151⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z322 71),(R (R Z4760 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1305,Z5294,Z1305,Z1305⟩,⟨Z2295,(R Z7197 u80 80),Z2295,Z2295⟩,Z3570⟩,⟨⟨Z493,(R (R Z4917 u20 20) u84 84),Z493,Z493⟩,⟨(R u100 Z1754 100),Z5462,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2541 121),Z7674,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3828⟩,⟨⟨Z653,Z5044,Z653,Z653⟩,⟨(R (R Z1949 u46 46) u54 54),Z5770,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2761,Z4112⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4568,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,(R (R Z5190 u20 20) u84 84),Z1056,Z1056⟩,⟨Z2210,(R Z6941 u80 80),Z2210,Z2210⟩,Z3335⟩,⟨⟨(R u71 Z364 71),Z4789,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1387,Z5331,Z1387,Z1387⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7283,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3661⟩,⟨⟨Z541,Z4938,Z541,Z541⟩,⟨(R u100 Z1846 100),Z5484,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7827,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3873⟩,⟨⟨Z705,(R (R Z5074 u20 20) u84 84),Z705,Z705⟩,⟨(R u71 Z2007 71),Z5803,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z2875 u87 87) u127 127),(R (R Z4156 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,Z4624,Z194,Z194⟩,⟨(R u88 Z1103 88),Z5216,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2242,Z7030,Z2242,Z2242⟩,Z3390⟩,⟨⟨(R u65 Z431 65),Z4849,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1510 62),Z5375,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2413 63),Z7338,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3718⟩,⟨⟨(R u28 Z562 28),Z4960,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u100 Z1862 100),Z5547,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u115 Z2658 115),(R (R Z3978 u20 20) u84 84)⟩,⟨⟨Z780,(R (R Z5096 u20 20) u84 84),Z780,Z780⟩,⟨(R Z2052 u36 36),Z5869,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R u57 Z2948 57) u61 61),Z4214⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30468 ok30468)
