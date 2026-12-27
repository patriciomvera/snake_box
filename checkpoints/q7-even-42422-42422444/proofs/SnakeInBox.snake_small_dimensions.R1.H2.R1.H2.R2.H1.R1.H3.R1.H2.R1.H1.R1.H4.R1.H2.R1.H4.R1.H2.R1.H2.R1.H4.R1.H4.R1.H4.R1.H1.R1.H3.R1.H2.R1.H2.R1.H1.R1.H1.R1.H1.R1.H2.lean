import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s25955 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105560632983563) (lf 7969903260431649685546) (lf 57349)) (node (lf 95119232770189) (lf 837764092583657516) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 954873080621727816) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 1130534361642156102) (lf 2056371) (lf 2056371))) (node (node (lf 7527046280383705464964) (lf 6641602571436743295004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387137825643986964) (lf 98964502659124) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002018649834406084) (lf 1008922873220038740) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326221) (lf 7010555458514021908492) (lf 3326221) (lf 3326221))) (node (node (lf 1261056277933637652) (lf 963856088204754972) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 864796144299262110) (lf 1008911876090232886) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1558297154224209946) (lf 1035953266137808996) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162439) (lf 1071957873766367252) (lf 3162439) (lf 3162439))) (node (node (lf 15235080355) (lf 8456159272) (lf 15235080355) (lf 15235080355)) (node (lf 963883583378350274) (lf 864793390150582330) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16040911075) (lf 1130507970409906202) (lf 16040911075) (lf 16040911075)) (node (lf 3391859) (lf 6789149501329412243482) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597603) (lf 963886874261880843) (lf 7305793459875714990136) (lf 1597603)) (node (lf 7449485359) (lf 7822284272944942678060) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 1035937872572366920) (lf 14966972619) (lf 14966972619)) (node (lf 8523800631) (lf 792710503452540940) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695903) (lf 8486313007608072929308) (lf 1695903) (lf 1695903)) (node (lf 3825655861) (lf 918833288486420532) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881991) (lf 117655261102166) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326235) (lf 936831191234035732) (lf 3326235) (lf 3326235))) (node (node (lf 837756402512576650) (lf 8486529180390187106332) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1597507) (lf 112158642372662) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424395685918) (lf 136347898544240) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178833) (lf 999917870841004052) (lf 3178833) (lf 3178833))) (node (node (lf 810742502000967812) (lf 112157702848552) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 119311039013063) (lf 102261695660090) (lf 119311039013063) (lf 119311039013063)) (node (lf 16644882632) (lf 138002668584992) (lf 16644882632) (lf 16644882632)) (node (lf 963856087935844363) (lf 936853181466918944) (lf 963856087935844363) (lf 963856087935844363)))) (node (node (node (lf 581639) (lf 123154631360608) (lf 7969930293024530235454) (lf 581639)) (node (lf 16040583343) (lf 954857687458938924) (lf 16040583343) (lf 16040583343)) (node (lf 114912858317001) (lf 112157702963276) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007261) (lf 7674521151578461880332) (lf 2007261) (lf 2007261))) (node (node (lf 1204243) (lf 85770363125788) (lf 1204243) (lf 1204243)) (node (lf 136902151184565) (lf 98963563429940) (lf 136902151184565) (lf 136902151184565)) (node (lf 1777753) (lf 1117010363385987158) (lf 1777753) (lf 1777753)) (node (lf 3440941) (lf 114354578259988) (lf 3440941) (lf 3440941))) (node (node (lf 2214846487) (lf 954857684640038952) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 117656200593462) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738332016672) (lf 137999044263956) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391835) (lf 7674593214670058078230) (lf 3391835) (lf 3391835))) (node (node (lf 31339370061863) (lf 125351037190184) (lf 31339370061863) (lf 31339370061863)) (node (lf 58829979623499) (lf 900825484630753344) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574767) (lf 1130514568285077542) (lf 69826572574767) (lf 69826572574767)) (node (lf 918828887084204043) (lf 7969786163542802956324) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 1155085) (lf 9329164400) (lf 1155085) (lf 1155085)) (node (lf 105564995944592) (lf 1026915281496997932) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107619411) (lf 8486466160781729382484) (lf 6107619411) (lf 6107619411)) (node (lf 925761) (lf 891789696731185164) (lf 925761) (lf 925761))) (node (node (lf 5838725143) (lf 900805694897848348) (lf 5838725143) (lf 5838725143)) (node (lf 1126004372998013082) (lf 900822184887795766) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 119311441764553) (lf 136347495776346) (lf 119311441764553) (lf 119311441764553)) (node (lf 3359031) (lf 882796790993436692) (lf 3359031) (lf 3359031))) (node (node (lf 6509830173) (lf 98963160465448) (lf 6509830173) (lf 6509830173)) (node (lf 125907840311429) (lf 126451354222646) (lf 125907840311429) (lf 125907840311429)) (node (lf 1035953273856082082) (lf 1130494776001740822) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539301) (lf 7969849206241004863510) (lf 3539301) (lf 3539301))) (node (node (lf 783720904639398026) (lf 126452293746728) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495239061920104516) (lf 1008911878103760960) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974899) (lf 1130514568956166192) (lf 974899) (lf 974899)) (node (lf 109955995058187) (lf 7010591501604692099110) (lf 109955995058187) (lf 109955995058187))))) (node (node (node (node (lf 286739) (lf 963880277192015879) (lf 7305739412282139934768) (lf 286739)) (node (lf 130304007577765) (lf 963864884029079596) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 963880279876485192) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 1130525565817438282) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647185) (lf 774704903854850076) (lf 647185) (lf 647185)) (node (lf 134152768102578) (lf 7379562419573154644020) (lf 134152768102578) (lf 134152768102578)) (node (lf 1098999269854716100) (lf 1035944470044786772) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3260687) (lf 7231952416195958210572) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 963856089681149980) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356228145) (lf 105560632983606) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101304989) (lf 1117018059967430756) (lf 15101304989) (lf 15101304989)) (node (lf 3293511) (lf 972881979022753812) (lf 3293511) (lf 3293511))) (node (node (lf 29140078370853) (lf 918839882200645672) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575865442498) (lf 900822188511789114) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911015) (lf 1130517866014703642) (lf 16040911015) (lf 16040911015)) (node (lf 3252619) (lf 972868784883023904) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 116556688949259) (lf 7969885253729721565240) (lf 2483134469)) (node (lf 4228243495) (lf 8486367059599694495788) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 109959619362888) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 891789696731086860) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 810733703289798684) (lf 2214731789) (lf 2214731789)) (node (lf 66524816023607) (lf 954862084163272756) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311441649815) (lf 8486511197877514797142) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178785) (lf 828746997589819412) (lf 3178785) (lf 3178785))) (node (node (lf 15944730714125) (lf 1035913683719208988) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 1035944469373550646) (lf 13356277955) (lf 13356277955)) (node (lf 123160269340878) (lf 1130488178260787212) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375445) (lf 828744798566613014) (lf 3375445) (lf 3375445))) (node (node (lf 1026919682631049348) (lf 1008922871206674472) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14564270279) (lf 1008908579568877626) (lf 14564270279) (lf 14564270279)) (node (lf 1630363545429098538) (lf 1130496975964553252) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 94560953106439) (lf 999906875724562464) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 1638532) (lf 125351439925259) (lf 7969930296323065118788) (lf 1638532)) (node (lf 62125695672361) (lf 963864885371519020) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912724066449) (lf 1008918474234003532) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523735135) (lf 6789095450437302304780) (lf 8523735135) (lf 8523735135))) (node (node (lf 10403111059) (lf 837755299711893532) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261812) (lf 1008905280094470196) (lf 136352328261812) (lf 136352328261812)) (node (lf 5973401685) (lf 1117010363788755030) (lf 5973401685) (lf 5973401685)) (node (lf 3178801) (lf 792723697592205332) (lf 3178801) (lf 3178801))) (node (node (lf 4228112411) (lf 1026915279751708712) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021381) (lf 7516930102) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709958095064) (lf 138000118136852) (lf 123709958095064) (lf 123709958095064)) (node (lf 3539291) (lf 6789194535126662774806) (lf 3539291) (lf 3539291))) (node (node (lf 1333096279248805926) (lf 136347495645224) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 99740291179273090748661770) (lf 954868681635692608) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040902862) (lf 1130500274902138922) (lf 16040902862) (lf 16040902862)) (node (lf 1116987274916986924) (lf 7969822192339821985828) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 42334217805837) (lf 774704900767809564) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959873587) (lf 94566456573996) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 963886876946251860) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 7453223273088327909388) (lf 3195139) (lf 3195139))) (node (node (lf 117658348609682) (lf 918820093004709916) (lf 117658348609682) (lf 117658348609682)) (node (lf 35738356244535) (lf 102260621656118) (lf 35738356244535) (lf 35738356244535)) (node (lf 136903762043081) (lf 136347898544218) (lf 136903762043081) (lf 136903762043081)) (node (lf 3359035) (lf 792726996127137812) (lf 3359035) (lf 3359035))) (node (node (lf 6510092321) (lf 105557411676200) (lf 6510092321) (lf 6510092321)) (node (lf 8412634141899923931268) (lf 8456585270) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603336999258325028) (lf 1130507970141470742) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457383) (lf 7674755344256643710998) (lf 3457383) (lf 3457383))) (node (node (lf 1417261) (lf 136347495825448) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1035933475868033088) (lf 114912724082829) (lf 114912724082829)) (node (lf 1666396739890462770) (lf 1130507972423172152) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 9328869430) (lf 7674674288259443916838) (lf 9328869430) (lf 9328869430))))) (node (node (node (node (lf 1138821) (lf 954875276826345483) (lf 7969930285327948841008) (lf 1138821)) (node (lf 1062946280693907620) (lf 1116987273641377836) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 1117002666804461640) (lf 6375989319) (lf 6375989319)) (node (lf 2007221) (lf 1130534362313244752) (lf 2007221) (lf 2007221))) (node (node (lf 1187979) (lf 774704905331245084) (lf 1187979) (lf 1187979)) (node (lf 34638441930775) (lf 864790092957876276) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775720983) (lf 116556689129556) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277079) (lf 7969849200743446724620) (lf 3277079) (lf 3277079))) (node (node (lf 87421711769747) (lf 85769021243420) (lf 87421711769747) (lf 87421711769747)) (node (lf 35737953509409) (lf 109958679560246) (lf 35737953509409) (lf 35737953509409)) (node (lf 1826911) (lf 1117019159479009382) (lf 1826911) (lf 1826911)) (node (lf 3490121) (lf 936857579513495572) (lf 3490121) (lf 3490121))) (node (node (lf 55528894275589) (lf 1035933474257109032) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852103) (lf 918836587021303866) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941383) (lf 137999715434528) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539321) (lf 972874282441244704) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1155205) (lf 117656200593419) (lf 7969930289725995352120) (lf 1155205)) (node (lf 11879702695) (lf 8265060173910305767468) (lf 11879702695) (lf 11879702695)) (node (lf 62127843418185) (lf 8412670172889455689804) (lf 62127843418185) (lf 62127843418185)) (node (lf 1693419988264353848) (lf 999876089398591500) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 5436088337) (lf 954848888547098652) (lf 5436088337) (lf 5436088337)) (node (lf 35737953542185) (lf 963869282344288308) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804653068487) (lf 8486529212276024311894) (lf 135804653068487) (lf 135804653068487)) (node (lf 3309863) (lf 936833390257324052) (lf 3309863) (lf 3309863))) (node (node (lf 1279039888305586188) (lf 1116978477548830748) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624729795) (lf 116556688949302) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926440472734) (lf 1130496974353940492) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490133) (lf 1071939182068498454) (lf 3490133) (lf 3490133))) (node (node (lf 88859811084653856798556166) (lf 1117009263874179112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 1035930175990972474) (lf 14564270277) (lf 14564270277)) (node (lf 15906676941) (lf 1130517866685792292) (lf 15906676941) (lf 15906676941)) (node (lf 112155286634507) (lf 1071975465952673824) (lf 112155286634507) (lf 112155286634507)))) (node (node (node (lf 106507) (lf 126452293746699) (lf 8781623070961850581072) (lf 106507)) (node (lf 91882494582086001678942224) (lf 1008900880974168108) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8265082710607389065360) (lf 1035940072937799756) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1040505) (lf 7453178237092054122508) (lf 1040505) (lf 1040505))) (node (node (lf 14161240211) (lf 864776896402423836) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629418) (lf 1035926877858742324) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120901719) (lf 123152819290202) (lf 8120901719) (lf 8120901719)) (node (lf 3309873) (lf 891802890870751252) (lf 3309873) (lf 3309873))) (node (node (lf 6375858207) (lf 1116987273641295912) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 123152416636982) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 138001863180308) (lf 6913040483) (lf 6913040483)) (node (lf 3408225) (lf 7674638250666331865110) (lf 3408225) (lf 3408225))) (node (node (lf 58827831894059) (lf 123152819290152) (lf 58827831894059) (lf 58827831894059)) (node (lf 113263389532298) (lf 1008911876090445888) (lf 113263389532298) (lf 113263389532298)) (node (lf 131407076245678) (lf 1130514568553513002) (lf 131407076245678) (lf 131407076245678)) (node (lf 98962086723595) (lf 7969885242734605287460) (lf 98962086723595) (lf 98962086723595)))) (node (node (node (lf 81000834017453136398098442) (lf 954848888546983964) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12550824099) (lf 900818886352879668) (lf 12550824099) (lf 12550824099)) (node (lf 963886882651390098) (lf 116555346821204) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3318163) (lf 7453232280287582666764) (lf 3318163) (lf 3318163))) (node (node (lf 3825393685) (lf 7896161312436369653788) (lf 3825393685) (lf 3825393685)) (node (lf 69823216705591) (lf 102261695397942) (lf 69823216705591) (lf 69823216705591)) (node (lf 136904298930377) (lf 1035951067114553440) (lf 136904298930377) (lf 136904298930377)) (node (lf 3506491) (lf 882802288551657492) (lf 3506491) (lf 3506491))) (node (node (lf 2885984291) (lf 117653515976744) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 7379562422871689527354) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676901) (lf 1130525562327777302) (lf 15906676901) (lf 15906676901)) (node (lf 3457387) (lf 8781623039076013375510) (lf 3457387) (lf 3457387))) (node (node (lf 26941055082509) (lf 6862999537914772619308) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 105561572900928) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007251) (lf 1130514569895690302) (lf 2007251) (lf 2007251)) (node (lf 864793387331960839) (lf 7969849215037097885734) (lf 864793387331960839) (lf 864793387331960839))))) (node (node (node (node (lf 1204363) (lf 112157300195339) (lf 7305766438277950718008) (lf 1204363)) (node (lf 1433647) (lf 8412553061706957799468) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 1008916276150272072) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 76967961591820) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302667) (lf 7822230220953321111580) (lf 1302667) (lf 1302667)) (node (lf 93696104703966975552176150) (lf 9150485879449511854132) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151126) (lf 1008923970718351446) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3522841) (lf 747680004065902612) (lf 3522841) (lf 3522841))) (node (node (lf 6862900449933387776138) (lf 8486511165991677591580) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953567416) (lf 1035940071326974006) (lf 12953567416) (lf 12953567416)) (node (lf 52232909938767) (lf 1117019159881777254) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375437) (lf 1071967769371164692) (lf 3375437) (lf 3375437))) (node (node (lf 99517413499013) (lf 105561572507688) (lf 99517413499013) (lf 99517413499013)) (node (lf 1477229061658452036) (lf 963872580879171642) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 16711999689) (lf 138001057775648) (lf 16711999689) (lf 16711999689)) (node (lf 3383707) (lf 936849882931986464) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 9329000538) (lf 7969876249829001691198) (lf 13221601413)) (node (lf 12819226795) (lf 8412670155297269645356) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 963882477557563468) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056379) (lf 6272568601973985820684) (lf 2056379) (lf 2056379))) (node (node (lf 14026940557) (lf 1035913683047727132) (lf 14026940557) (lf 14026940557)) (node (lf 8120639541) (lf 963869283820683316) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571222) (lf 1026938371241181270) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3457321) (lf 101158828113940) (lf 3457321) (lf 3457321))) (node (node (lf 120956816408716) (lf 94561624227880) (lf 120956816408716) (lf 120956816408716)) (node (lf 1613893) (lf 1035945568885194806) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 1130514566540247052) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424599) (lf 8191093041535610290198) (lf 3424599) (lf 3424599))) (node (node (lf 15436406946) (lf 117655261069352) (lf 15436406946) (lf 15436406946)) (node (lf 1712329) (lf 102263037968442) (lf 1712329) (lf 1712329)) (node (lf 1957999) (lf 1103483074916057126) (lf 1957999) (lf 1957999)) (node (lf 125351036780555) (lf 7453250307880231714852) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 1155211) (lf 9329164394) (lf 1155211) (lf 1155211)) (node (lf 864788446912544912) (lf 1008900881645305900) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229187940496) (lf 1117004866230616140) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 991345) (lf 792710503452639244) (lf 991345) (lf 991345))) (node (node (lf 5704687637) (lf 864776897878818844) (lf 5704687637) (lf 5704687637)) (node (lf 105015911276699) (lf 1116991671688364084) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385289) (lf 126450951569498) (lf 5973385289) (lf 5973385289)) (node (lf 3424565) (lf 1071946878649925652) (lf 3424565) (lf 3424565))) (node (node (lf 12819095703) (lf 900818886352863272) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 125351842578486) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 138004682096660) (lf 15369789635) (lf 15369789635)) (node (lf 3391845) (lf 7305739397988488773654) (lf 3391845) (lf 3391845))) (node (node (lf 90068884532267569981440010) (lf 125351842578472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 1116998268757950528) (lf 44535388921925) (lf 44535388921925)) (node (lf 7583965233) (lf 1130534359763107882) (lf 7583965233) (lf 7583965233)) (node (lf 98964502642699) (lf 8191327236412815376420) (lf 98964502642699) (lf 98964502642699)))) (node (node (node (lf 112710479093893) (lf 1035913683047612444) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638464533) (lf 98962086740020) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531272257522515988) (lf 8412724220483030745172) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3547567) (lf 7305676342096147333132) (lf 3547567) (lf 3547567))) (node (node (lf 3825475605) (lf 954848890023739420) (lf 3825475605) (lf 3825475605)) (node (lf 106115691405487) (lf 900825483422728246) (lf 106115691405487) (lf 106115691405487)) (node (lf 52232909840411) (lf 1117015860944175200) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 882806686598234132) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 126450682740776) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 864793389076840506) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 1130494776270176282) (lf 61029808136231) (lf 61029808136231)) (node (lf 3285391) (lf 882790193923620890) (lf 3285391) (lf 3285391))) (node (node (lf 1351106279510409228) (lf 7822230229749414133804) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707800064226900869260) (lf 7896161336625625464904) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023635) (lf 1130534361105285182) (lf 2023635) (lf 2023635)) (node (lf 102263910383674) (lf 8191327237512327004198) (lf 102263910383674) (lf 102263910383674)))))) (node (node (node (node (node (lf 155659) (lf 105561572507655) (lf 8191264189316566958122) (lf 155659)) (node (lf 130303739125925) (lf 864785690750533676) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465227) (lf 8265105225299742343240) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 1130517869235929162) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980976582794) (lf 6862963500321660567580) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1387139475112755220) (lf 7084387492795500675124) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1098999269854716114) (lf 1026937270790029396) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3162383) (lf 7453277316283856453644) (lf 3162383) (lf 3162383))) (node (node (lf 1261056277933719572) (lf 8265105201110486532124) (lf 1261056277933719572) (lf 1261056277933719572)) (node (lf 105565935485086) (lf 1026926274868150326) (lf 105565935485086) (lf 105565935485086)) (node (lf 1558295504352788506) (lf 1035953267077333092) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211591) (lf 882809985133166612) (lf 3211591) (lf 3211591))) (node (node (lf 12013887651) (lf 864793387331960872) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177416278210) (lf 864793390553235514) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 15504007367) (lf 1130511268944838682) (lf 15504007367) (lf 15504007367)) (node (lf 3424627) (lf 972867685371379744) (lf 3424627) (lf 3424627)))) (node (node (node (lf 873787397950750852) (lf 116554273030155) (lf 7453367412465659838520) (lf 873787397950750852)) (node (lf 3154468903) (lf 7896071249239915102252) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 1035937872975020104) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 828739301008375820) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695919) (lf 810733701947621404) (lf 1695919) (lf 1695919)) (node (lf 66524279136309) (lf 954862083089530932) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653084887) (lf 1117010363385856086) (lf 135804653084887) (lf 135804653084887)) (node (lf 3440925) (lf 972859988789870612) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 9150611967044938924060) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 963886874261880886) (lf 4765294659) (lf 4765294659)) (node (lf 105785658223678075989245982) (lf 134699569807372) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211601) (lf 1071975465952673812) (lf 3211601) (lf 3211601))) (node (node (lf 1026919682631049378) (lf 112158642372648) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14027399367) (lf 102262098313274) (lf 14027399367) (lf 14027399367)) (node (lf 16644866248) (lf 138003608223776) (lf 16644866248) (lf 16644866248)) (node (lf 85767946993675) (lf 972881979022753824) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 1179780) (lf 1117015860944044043) (lf 8191291221909447508030) (lf 1179780)) (node (lf 8781505959783715651750) (lf 963864884297777196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573325) (lf 1117004865827717196) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941725) (lf 7969669056758351577100) (lf 1941725) (lf 1941725))) (node (node (lf 1812111379) (lf 7084387479601361141788) (lf 1812111379) (lf 1812111379)) (node (lf 12886417588) (lf 1116991671688183860) (lf 12886417588) (lf 12886417588)) (node (lf 53332287348821) (lf 117656200757334) (lf 53332287348821) (lf 53332287348821)) (node (lf 3457325) (lf 118753161642004) (lf 3457325) (lf 3457325))) (node (node (lf 4228128799) (lf 963864884028997672) (lf 4228128799) (lf 4228128799)) (node (lf 42336097181701) (lf 123151745499190) (lf 42336097181701) (lf 42336097181701)) (node (lf 123710025212113) (lf 16844587028) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440987) (lf 7969741119849947774998) (lf 3440987) (lf 3440987))) (node (node (lf 31339370061861) (lf 126450683035688) (lf 31339370061861) (lf 31339370061861)) (node (lf 58829979639883) (lf 900825486107148352) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324327) (lf 1130517866820010022) (lf 69826438324327) (lf 69826438324327)) (node (lf 1026915279751708683) (lf 7010591500505180471332) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 24740152582149) (lf 136347898544135) (lf 24740152582149) (lf 24740152582149)) (node (lf 1466419) (lf 1035922479812231212) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 963886875604074580) (lf 6107586627) (lf 6107586627)) (node (lf 794689) (lf 936825693675978764) (lf 794689) (lf 794689))) (node (node (lf 5838921751) (lf 8265060165114212745244) (lf 5838921751) (lf 5838921751)) (node (lf 1126002723126591642) (lf 918836583665713206) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136903762043093) (lf 8456585306) (lf 136903762043093) (lf 136903762043093)) (node (lf 3408183) (lf 891803990382395412) (lf 3408183) (lf 3408183))) (node (node (lf 53328528777233) (lf 98963563118632) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377182341) (lf 126452293746742) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 1130496975025029142) (lf 1876069) (lf 1876069)) (node (lf 3359079) (lf 8781505945485701529622) (lf 3359079) (lf 3359079))) (node (node (lf 837765199746654346) (lf 7517061160) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12248998395249496195084) (lf 1026926275673751616) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 811091) (lf 1130517867491098672) (lf 811091) (lf 811091)) (node (lf 112159514787894) (lf 7231952430489609371686) (lf 112159514787894) (lf 112159514787894))))) (node (node (node (node (lf 548883) (lf 109957203165195) (lf 7969822198936891752496) (lf 548883)) (node (lf 130304007577741) (lf 1026915279751790636) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 1008916274136957000) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 1130534361910591562) (lf 2040053) (lf 2040053))) (node (node (lf 385035) (lf 8264916049926136627228) (lf 385035) (lf 385035)) (node (lf 134152566751396) (lf 8265006135112823734324) (lf 134152566751396) (lf 134152566751396)) (node (lf 1761367) (lf 1035944470984310868) (lf 1761367) (lf 1761367)) (node (lf 3293455) (lf 7453313345080875483148) (lf 3293455) (lf 3293455))) (node (node (lf 85231410240267290920763402) (lf 9150548916650155622428) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356228129) (lf 1116998268757737526) (lf 35738356228129) (lf 35738356228129)) (node (lf 14832804045) (lf 125352782200932) (lf 14832804045) (lf 14832804045)) (node (lf 3342663) (lf 909834881834975252) (lf 3342663) (lf 3342663))) (node (node (lf 55528357437477) (lf 963875879145439272) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 918836584605384762) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 1130522264061280282) (lf 16577781959) (lf 16577781959)) (node (lf 3375481) (lf 882802288551657504) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630618117) (lf 117653784674315) (lf 8191246182614638837816) (lf 4630618117)) (node (lf 7449468967) (lf 9150449846254446313516) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 1117002666804641864) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130775) (lf 909804095509004300) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473613) (lf 837755296490635292) (lf 3288473613) (lf 3288473613)) (node (lf 3825655849) (lf 954862084565925940) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631495) (lf 1008923971389489238) (lf 122609976631495) (lf 122609976631495)) (node (lf 3277089) (lf 855768595756695572) (lf 3277089) (lf 3277089))) (node (node (lf 18143888187405) (lf 1035913684658733084) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 116555346772022) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926440472734) (lf 137998104789004) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391829) (lf 855766396733489174) (lf 3391829) (lf 3391829))) (node (node (lf 56627600613411) (lf 1026937269984591912) (lf 56627600613411) (lf 56627600613411)) (node (lf 1646791) (lf 1026922977138868282) (lf 1646791) (lf 1646791)) (node (lf 1630363545428901930) (lf 1130507971080994852) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 94560953106443) (lf 936859778536783904) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 1638544) (lf 125351842578443) (lf 7969930297422576746566) (lf 1638544)) (node (lf 62126769446957) (lf 963864885774172204) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556881) (lf 1008918475173527628) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735103) (lf 7010456379322219577356) (lf 8523735103) (lf 8523735103))) (node (node (lf 12013723795) (lf 837755300114546716) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 1008905281033994292) (lf 1531963) (lf 1531963)) (node (lf 53332287348809) (lf 1026943867054456922) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211569) (lf 828752495148040212) (lf 3211569) (lf 3211569))) (node (node (lf 6375596059) (lf 1035922479140667432) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 136347495645238) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709958095056) (lf 134702522892308) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277151) (lf 7010555464011580047382) (lf 3277151) (lf 3277151))) (node (node (lf 1333096279248805924) (lf 8456454184) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 99740291233317385788735498) (lf 954868682575216704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040902830) (lf 1130507971483648042) (lf 16040902830) (lf 16040902830)) (node (lf 94566456066059) (lf 7969849213937586257956) (lf 94566456066059) (lf 94566456066059)))) (node (node (node (lf 80999653353768227677749252) (lf 810733698323644444) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550840499) (lf 1116987273641852972) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 1008922871206723668) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 7969732107153134878732) (lf 3227907) (lf 3227907))) (node (node (lf 14362534034) (lf 918820093407363100) (lf 14362534034) (lf 14362534034)) (node (lf 69823350956091) (lf 1008908577555300406) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709622493385) (lf 8486529217773582450784) (lf 123709622493385) (lf 123709622493385)) (node (lf 3391803) (lf 936842186350477332) (lf 3391803) (lf 3391803))) (node (node (lf 87046201075363972919820304) (lf 109955995058216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670172895966150788) (lf 136347495825462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603336999258325028) (lf 1130512368188047382) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359083) (lf 8191264178321450680342) (lf 3359083) (lf 3359083))) (node (node (lf 26941055131685) (lf 8456634408) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 105560633327680) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023669) (lf 1130522266074546232) (lf 2023669) (lf 2023669)) (node (lf 123151745204235) (lf 7969822193439333613606) (lf 123151745204235) (lf 123151745204235))))) (node (node (node (node (lf 1204357) (lf 112156226453515) (lf 8191327243009885143088) (lf 1204357)) (node (lf 1062946280693907596) (lf 94566456148012) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 109959619231816) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 1130534363252768862) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 810733698457960476) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 7822320306140008218676) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 1117009263874408532) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293463) (lf 7969903243938975268876) (lf 3293463) (lf 3293463))) (node (node (lf 102815008792731) (lf 85769423896604) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362477601) (lf 1117002666804314166) (lf 4362477601) (lf 4362477601)) (node (lf 53332690034775) (lf 126452293779558) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195211) (lf 972886377069330452) (lf 3195211) (lf 3195211))) (node (node (lf 99517413499043) (lf 105560230330408) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852101) (lf 954865382698156090) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870067985174806694) (lf 137999849668640) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3187075) (lf 855785088431357984) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1351813) (lf 123151745499147) (lf 8781623057767711047736) (lf 1351813)) (node (lf 12819243183) (lf 918828889500385324) (lf 12819243183) (lf 12819243183)) (node (lf 44535388905489) (lf 954875278705459276) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712130745) (lf 1071933684510261260) (lf 16712130745) (lf 16712130745))) (node (node (lf 5436219409) (lf 963856087936057372) (lf 5436219409) (lf 5436219409)) (node (lf 4362543157) (lf 8412679166894570913844) (lf 4362543157) (lf 4362543157)) (node (lf 122609976533143) (lf 1026938369899003990) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326247) (lf 972862187813158932) (lf 3326247) (lf 3326247))) (node (node (lf 10537353356) (lf 85770363600924) (lf 10537353356) (lf 10537353356)) (node (lf 14161600707) (lf 117653784674358) (lf 14161600707) (lf 14161600707)) (node (lf 122609909481630) (lf 1130500272888872972) (lf 122609909481630) (lf 122609909481630)) (node (lf 3539285) (lf 6272631657866327261206) (lf 3539285) (lf 3539285))) (node (node (lf 88859811120685952352403462) (lf 116556688949288) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646789) (lf 1035930176393625658) (lf 1646789) (lf 1646789)) (node (lf 15906676909) (lf 1130534359360454692) (lf 15906676909) (lf 15906676909)) (node (lf 116553870016519) (lf 6789149506826970382372) (lf 116553870016519) (lf 116553870016519)))) (node (node (node (lf 221195) (lf 7517061131) (lf 221195) (lf 221195)) (node (lf 91882494649641645491191824) (lf 94565516918828) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 941365585509941392) (lf 112158642618444) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1040497) (lf 7674539165976971395084) (lf 1040497) (lf 1040497))) (node (node (lf 945853788618670227) (lf 8412580074508629049372) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1414164371814629402) (lf 1035926878798266420) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287332425) (lf 123153758814298) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326257) (lf 936838887815544852) (lf 3326257) (lf 3326257))) (node (node (lf 10671579287) (lf 94566456066088) (lf 10671579287) (lf 10671579287)) (node (lf 117111747322053) (lf 123152819290166) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181475939) (lf 138002668584980) (lf 7181475939) (lf 7181475939)) (node (lf 3440993) (lf 7969786155846221561878) (lf 3440993) (lf 3440993))) (node (node (lf 58827831861283) (lf 123153758814248) (lf 58827831861283) (lf 58827831861283)) (node (lf 112163810721930) (lf 1026926274868363328) (lf 112163810721930) (lf 112163810721930)) (node (lf 7584211025) (lf 1130517867088445482) (lf 7584211025) (lf 7584211025)) (node (lf 1026919677798285323) (lf 8191246171619522560036) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 86321394720901) (lf 85767947091996) (lf 86321394720901) (lf 86321394720901)) (node (lf 12550824083) (lf 918833285130797108) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 116555749474388) (lf 46734814781461) (lf 46734814781461)) (node (lf 3350935) (lf 7969741114352389636108) (lf 3350935) (lf 3350935))) (node (node (lf 5972877333) (lf 954848888949997596) (lf 5972877333) (lf 5972877333)) (node (lf 96111964126363120197550110) (lf 102262098051126) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008925627905638600) (lf 1035951068054077536) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3522875) (lf 936845484885409812) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 6040240168) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 7527136375461634375738) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369543845) (lf 1130534358420930582) (lf 15369543845) (lf 15369543845)) (node (lf 3506539) (lf 747682203089240090) (lf 3506539) (lf 3506539))) (node (node (lf 1351106279510458404) (lf 7084360466799689891884) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886822541) (lf 1116998269160849472) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 1130517868430622782) (lf 2007219) (lf 2007219)) (node (lf 954865381221548043) (lf 7969876236634862157862) (lf 954865381221548043) (lf 954865381221548043))))) (node (node (node (node (lf 1335435) (lf 112157702848523) (lf 7674701319752812838968) (lf 1335435)) (node (lf 3288719403) (lf 837764095804915756) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 1026930673720262728) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 738667307118788620) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433739) (lf 7896017197248293535772) (lf 1433739) (lf 1433739)) (node (lf 1515577) (lf 900818889976905780) (lf 1515577) (lf 1515577)) (node (lf 103367511405016791359471638) (lf 1026938369496268886) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195163) (lf 792716001010696212) (lf 3195163) (lf 3195163))) (node (node (lf 711654513434574986) (lf 1008892085954936860) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953567408) (lf 112157300195382) (lf 12953567408) (lf 12953567408)) (node (lf 69825364451415) (lf 136347495825514) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440973) (lf 972891874627551252) (lf 3440973) (lf 3440973))) (node (node (lf 125906229502117) (lf 109957203165224) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125765) (lf 963872581952913466) (lf 119310502125765) (lf 119310502125765)) (node (lf 16711983305) (lf 138001460477984) (lf 16711983305) (lf 16711983305)) (node (lf 85765531074571) (lf 972878680487821344) (lf 85765531074571) (lf 85765531074571)))) (node (node (node (lf 13221798021) (lf 7516930059) (lf 7674737351848366751806) (lf 13221798021)) (node (lf 16040452267) (lf 954857686116761644) (lf 16040452267) (lf 16040452267)) (node (lf 101553901283135817486237712) (lf 9150548943038434689100) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056429) (lf 6493929530858903093260) (lf 2056429) (lf 2056429))) (node (node (lf 1450129) (lf 85769020948508) (lf 1450129) (lf 1450129)) (node (lf 4362543145) (lf 963869284760207412) (lf 4362543145) (lf 4362543145)) (node (lf 9076770979996205891734) (lf 1035945569556414550) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195179) (lf 104457765650452) (lf 3195179) (lf 3195179))) (node (node (lf 14765236364) (lf 837764092583575592) (lf 14765236364) (lf 14765236364)) (node (lf 42336097181763) (lf 117654858416182) (lf 42336097181763) (lf 42336097181763)) (node (lf 6510338129) (lf 1130525561656688652) (lf 6510338129) (lf 6510338129)) (node (lf 3473751) (lf 6789149499130388987926) (lf 3473751) (lf 3473751))) (node (node (lf 15436464295) (lf 1117010363385823272) (lf 15436464295) (lf 15436464295)) (node (lf 1777865) (lf 1116994970223247418) (lf 1777865) (lf 1777865)) (node (lf 62129856929895) (lf 1130504672680280102) (lf 62129856929895) (lf 62129856929895)) (node (lf 9329000488) (lf 7969759141945038684196) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 1269899) (lf 136347495825419) (lf 1269899) (lf 1269899)) (node (lf 105564995961004) (lf 1008900882047959084) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728595) (lf 963886874530332756) (lf 1728595) (lf 1728595)) (node (lf 991329) (lf 828739301008474124) (lf 991329) (lf 991329))) (node (node (lf 46732801187861) (lf 864776898818342940) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 98964503134260) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901717) (lf 126451354222682) (lf 8120901717) (lf 8120901717)) (node (lf 3473717) (lf 792724797103849492) (lf 3473717) (lf 3473717))) (node (node (lf 14966579351) (lf 954862082686615592) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 1117018059967332406) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 1130488178931875862) (lf 15369789603) (lf 15369789603)) (node (lf 3424613) (lf 7674674279463350894614) (lf 3424613) (lf 3424613))) (node (node (lf 102816082665643) (lf 125352782102568) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921869) (lf 105561572720704) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792661942320) (lf 1130504673351368752) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 102258474139655) (lf 8781623046772594769956) (lf 102258474139655) (lf 102258474139655)))) (node (node (node (lf 112711552966797) (lf 85769020833820) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387139475112869924) (lf 1026919677798301748) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531270608053633044) (lf 8486511196778003169364) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178765) (lf 7453250294686092181516) (lf 3178765) (lf 3178765))) (node (node (lf 5972959253) (lf 954848890426392604) (lf 5972959253) (lf 5972959253)) (node (lf 106115691405471) (lf 954868679756480566) (lf 106115691405471) (lf 106115691405471)) (node (lf 50033349713947) (lf 123153758945376) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178821) (lf 891813885987192852) (lf 3178821) (lf 3178821))) (node (node (lf 15235063971) (lf 7113981992) (lf 15235063971) (lf 15235063971)) (node (lf 118211393167559) (lf 8265006138411358617658) (lf 118211393167559) (lf 118211393167559)) (node (lf 13208400242012121219142) (lf 1130496975293464602) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457393) (lf 891797393312579610) (lf 3457393) (lf 3457393))) (node (node (lf 97318390292645) (lf 7896017206044386557996) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 8265096218100487585864) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023603) (lf 1130514570432561222) (lf 2023603) (lf 2023603)) (node (lf 102262098051083) (lf 7010555475006696325162) (lf 102262098051083) (lf 102262098051083)))))) (node (node (node (node (node (lf 286731) (lf 105561572507659) (lf 7010591507102250238000) (lf 286731)) (node (lf 130303739125901) (lf 918828887084285996) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 963880278534307912) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 1103500669518282826) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980775231620) (lf 7822194192156302082076) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973740197) (lf 837768493851426868) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098997070630109380) (lf 9150611997831264501844) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3211535) (lf 7969786150348663422988) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 8412679153700431380508) (lf 1269787) (lf 1269787)) (node (lf 105015844126878) (lf 1035933474257109046) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101305045) (lf 125351842627684) (lf 15101305045) (lf 15101305045)) (node (lf 3227975) (lf 891817184522125332) (lf 3227975) (lf 3227975))) (node (node (lf 15235113123) (lf 102261695397928) (lf 15235113123) (lf 15235113123)) (node (lf 1035945575462789314) (lf 9150449853951027707962) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577847527) (lf 1130512368456482842) (lf 16577847527) (lf 16577847527)) (node (lf 3506547) (lf 828753594659684384) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1089541) (lf 1026937269984591883) (lf 7674728341350577111096) (lf 1089541)) (node (lf 4228243499) (lf 864785692495446060) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 1035937873914544200) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 855760899175251980) (lf 7986798647) (lf 7986798647))) (node (node (lf 927837191354318986) (lf 810733702350274588) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 35737953558569) (lf 8412670159695316156468) (lf 35737953558569) (lf 35737953558569)) (node (lf 122610110881943) (lf 117656200626262) (lf 122610110881943) (lf 122610110881943)) (node (lf 3490077) (lf 999881586956746772) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236565) (lf 1026906485403975708) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 116554273030198) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162959) (lf 137998104690700) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244369) (lf 6051225692985136201750) (lf 3244369) (lf 3244369))) (node (node (lf 1026915284114751620) (lf 963886874261880872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399367) (lf 102263037837370) (lf 14027399367) (lf 14027399367)) (node (lf 61030076604459) (lf 138004682096672) (lf 61030076604459) (lf 61030076604459)) (node (lf 85769020735495) (lf 999903577189629984) (lf 85769020735495) (lf 85769020735495)))) (node (node (node (lf 13422952580) (lf 123153758814215) (lf 8191327250706466537534) (lf 13422952580)) (node (lf 1450033) (lf 8265105209906579554348) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 112158642487372) (lf 123709085573321) (lf 123709085573321)) (node (lf 137455329968348) (lf 6125012663782550487052) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 3422724115) (lf 7527109337371195686940) (lf 3422724115) (lf 3422724115)) (node (lf 16644513972) (lf 98964502954036) (lf 16644513972) (lf 16644513972)) (node (lf 48934106603593) (lf 1117010363386036310) (lf 48934106603593) (lf 48934106603593)) (node (lf 3506477) (lf 747687700647411732) (lf 3506477) (lf 3506477))) (node (node (lf 6375612447) (lf 94564040146984) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 126450683035702) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025179345) (lf 137999715434516) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473755) (lf 6494019608349008805910) (lf 3473755) (lf 3473755))) (node (node (lf 10920724719606218145828) (lf 7114276904) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 58829979607107) (lf 900825487046672448) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324303) (lf 1130525563401519142) (lf 69826438324303) (lf 69826438324303)) (node (lf 94565113888779) (lf 7231952429390097743908) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 42333143965709) (lf 136347898544139) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691421747) (lf 94565517049900) (lf 3691421747) (lf 3691421747)) (node (lf 6107586579) (lf 963886876006727764) (lf 6107586579) (lf 6107586579)) (node (lf 3162371) (lf 972854491231813644) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546408279781031942) (lf 8412634117704157593628) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9224227823600260169882) (lf 954865381221548086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622509769) (lf 136347495825498) (lf 123709622509769) (lf 123709622509769)) (node (lf 3424567) (lf 936839987327189012) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293661) (lf 98964502642728) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172896167502018) (lf 7517061174) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 195719848542276) (lf 1130500273559961622) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408231) (lf 7453367393773962166294) (lf 3408231) (lf 3408231))) (node (node (lf 837764100167843978) (lf 136347495776296) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1495239061920104460) (lf 1026926276613275712) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 811059) (lf 1130525564072607792) (lf 811059) (lf 811059)) (node (lf 116553870131211) (lf 7305739406784581795878) (lf 116553870131211) (lf 116553870131211))))) (node (node (node (node (lf 548899) (lf 1008916274136809479) (lf 7305766433879904206896) (lf 548899)) (node (lf 130303739076749) (lf 94565113970732) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 109958277054536) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 1130522267685158992) (lf 2007269) (lf 2007269))) (node (node (lf 647179) (lf 8412490002516081475612) (lf 647179) (lf 647179)) (node (lf 134152768102564) (lf 8412580087702768582708) (lf 134152768102564) (lf 134152768102564)) (node (lf 48934106587207) (lf 116555749605460) (lf 48934106587207) (lf 48934106587207)) (node (lf 3326223) (lf 7969822179145682452492) (lf 3326223) (lf 3326223))) (node (node (lf 85232590831888008332066826) (lf 1008892084881145884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 105561572507702) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832803997) (lf 1117018060370149476) (lf 14832803997) (lf 14832803997)) (node (lf 3424585) (lf 936856480001851412) (lf 3424585) (lf 3424585))) (node (node (lf 55528894308389) (lf 1008911876090232872) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453701) (lf 8486421110491804434490) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 1130525562596212762) (lf 15503777959) (lf 15503777959)) (node (lf 3408249) (lf 891809487940616224) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630683653) (lf 1008923970718318603) (lf 8781541992974418231352) (lf 4630683653)) (node (lf 7449600047) (lf 864785694911365164) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 109959619412040) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 936825693675880460) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957261) (lf 864776894657511452) (lf 5435957261) (lf 5435957261)) (node (lf 66524279136297) (lf 9150539922645040398388) (lf 66524279136297) (lf 66524279136297)) (node (lf 122609976631447) (lf 1008923971792142422) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227943) (lf 882790193923571732) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305635348) (lf 85769424027676) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161584323) (lf 116555749425206) (lf 14161584323) (lf 14161584323)) (node (lf 123160269340830) (lf 1130493675819008012) (lf 123160269340830) (lf 123160269340830)) (node (lf 3424597) (lf 936831191234117654) (lf 3424597) (lf 3424597))) (node (node (lf 56628540153895) (lf 1035944469373550632) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 9150611983537613340730) (lf 14027399365) (lf 14027399365)) (node (lf 1630361895557480490) (lf 1130511269615927332) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 94567328481320) (lf 972891874627551264) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 13422952580) (lf 125352782102539) (lf 7969930299621600002122) (lf 13422952580)) (node (lf 62126769446953) (lf 9150548925446248644652) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085524113) (lf 9150611993433217990732) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523604031) (lf 7231817308207136849932) (lf 8523604031) (lf 8523604031))) (node (node (lf 14161207443) (lf 837755301054070812) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115755) (lf 1026919678603984948) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288983) (lf 1035951066443415642) (lf 6510288983) (lf 6510288983)) (node (lf 3244337) (lf 855774093314916372) (lf 3244337) (lf 3244337))) (node (node (lf 4228112407) (lf 94565113888808) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 8456454198) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709958062288) (lf 138001057775636) (lf 123709958062288) (lf 123709958062288)) (node (lf 3318163) (lf 7231916392896497319958) (lf 3318163) (lf 3318163))) (node (node (lf 1400875) (lf 1026943867054456872) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 963875880890449984) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040706222) (lf 1130511270018580522) (lf 16040706222) (lf 16040706222)) (node (lf 954862082686615563) (lf 7969876235535350530084) (lf 954862082686615563) (lf 954862082686615563)))) (node (node (node (lf 81000833945388945089052676) (lf 85765531172892) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170915) (lf 94566456623148) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 1026937269984641108) (lf 14430134467) (lf 14430134467)) (node (lf 3260675) (lf 8191093036038052151308) (lf 3260675) (lf 3260675))) (node (node (lf 14362591383) (lf 9150503880653881835548) (lf 14362591383) (lf 14362591383)) (node (lf 69823350956087) (lf 1026922976333217846) (lf 69823350956087) (lf 69823350956087)) (node (lf 136904298930389) (lf 1026943867859796064) (lf 136904298930389) (lf 136904298930389)) (node (lf 3440955) (lf 1071950177184858132) (lf 3440955) (lf 3440955))) (node (node (lf 1335331) (lf 112155286749224) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167501956) (lf 8456634422) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 195719848296484) (lf 1130514567211335702) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391851) (lf 7969930271034297679894) (lf 3391851) (lf 3391851))) (node (node (lf 26941055131661) (lf 136347898544168) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 105561572851776) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056437) (lf 1130534360702631992) (lf 2056437) (lf 2056437)) (node (lf 9329000502) (lf 8191183122324250886182) (lf 9329000502) (lf 9329000502))))) (node (node (node (node (lf 1335429) (lf 112159514902604) (lf 8781623053369664536624) (lf 1335429)) (node (lf 1062944631225090188) (lf 7084387488397454164012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 8486511190180933402696) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 675616911396077580) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433745) (lf 7379508363183486566428) (lf 1433745) (lf 1433745)) (node (lf 93696104730989123407855654) (lf 900818887560986676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232641372183) (lf 116556689178708) (lf 52232641372183) (lf 52232641372183)) (node (lf 3408153) (lf 8191264172823892541452) (lf 3408153) (lf 3408153))) (node (node (lf 102814874558611) (lf 85770363420700) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389105) (lf 109959619084342) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701915) (lf 1117019159479058534) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260747) (lf 999907975236206612) (lf 3260747) (lf 3260747))) (node (node (lf 125905692565667) (lf 105560632983592) (lf 125905692565667) (lf 125905692565667)) (node (lf 1477229061188665412) (lf 954865383100809274) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 16711999717) (lf 138000118136864) (lf 16711999717) (lf 16711999717)) (node (lf 3219847) (lf 882806686598234144) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1613957) (lf 125351037190155) (lf 7305793463174249873470) (lf 1613957)) (node (lf 16040468655) (lf 7896161321232462676012) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 9150539935839179931724) (lf 62128917192781) (lf 62128917192781)) (node (lf 16711884985) (lf 6051207673089068548108) (lf 16711884985) (lf 16711884985))) (node (node (lf 1187981) (lf 1008892084880850972) (lf 1187981) (lf 1187981)) (node (lf 3825639465) (lf 8486466143189543338036) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571270) (lf 1026938370301657174) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3375401) (lf 90162369658900) (lf 3375401) (lf 3375401))) (node (node (lf 14765236378) (lf 1116978477951549468) (lf 14765236378) (lf 14765236378)) (node (lf 15235342531) (lf 1008923970718318646) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 1130507969470382092) (lf 1843297) (lf 1843297)) (node (lf 3359063) (lf 6493992586751244533782) (lf 3359063) (lf 3359063))) (node (node (lf 11678310562) (lf 117653784674344) (lf 11678310562) (lf 11678310562)) (node (lf 14564335817) (lf 1035930177333149754) (lf 14564335817) (lf 14564335817)) (node (lf 15906480301) (lf 1130496976098770982) (lf 15906480301) (lf 15906480301)) (node (lf 116553870016523) (lf 7969741127546529169444) (lf 116553870016523) (lf 116553870016523)))) (node (node (node (lf 352267) (lf 136348770959466) (lf 352267) (lf 352267)) (node (lf 91882494649641645491159056) (lf 1116987273641672748) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1008921229322190992) (lf 1117004865827897420) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1040481) (lf 7969687071156861091852) (lf 1040481) (lf 1040481))) (node (node (lf 3557007381) (lf 8486367050803601473564) (lf 3557007381) (lf 3557007381)) (node (lf 1414162721943142426) (lf 98963563561012) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510288981) (lf 125351842578522) (lf 6510288981) (lf 6510288981)) (node (lf 3375413) (lf 972867685371379732) (lf 3375413) (lf 3375413))) (node (node (lf 12819095707) (lf 98959670804520) (lf 12819095707) (lf 12819095707)) (node (lf 125907840344261) (lf 123153758814262) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181492323) (lf 138003205521428) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 7010591492808599076886) (lf 3514795) (lf 3514795))) (node (node (lf 90067113590792198824411146) (lf 1035953265466703912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113263322349706) (lf 105560230543424) (lf 113263322349706) (lf 113263322349706)) (node (lf 7584210993) (lf 1130522265135022122) (lf 7584210993) (lf 7584210993)) (node (lf 98963563118603) (lf 7969930278730879074340) (lf 98963563118603) (lf 98963563118603)))) (node (node (node (lf 95118293082253) (lf 1008892084880736284) (lf 95118293082253) (lf 95118293082253)) (node (lf 837768498751226002) (lf 954862082686631988) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48933972254741) (lf 1117009263874228308) (lf 48933972254741) (lf 48933972254741)) (node (lf 3482023) (lf 7010528436916257636364) (lf 3482023) (lf 3482023))) (node (node (lf 3825475607) (lf 8412670146501176623132) (lf 3825475607) (lf 3825475607)) (node (lf 96114251527134608856825886) (lf 1116994970222805046) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1117012018962530504) (lf 123152819372128) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3277119) (lf 972874282441244692) (lf 3277119) (lf 3277119))) (node (node (lf 11208532131) (lf 123151745204264) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 7822284280641524072506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074083391570215076) (lf 137999044313114) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539307) (lf 828746997589868570) (lf 3539307) (lf 3539307))) (node (node (lf 1351106279510458380) (lf 7379508371979579588652) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8707854109071898132676) (lf 918844282663174216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056439) (lf 1130522266477199422) (lf 2056439) (lf 2056439)) (node (lf 963872580610506763) (lf 7969885243834116915238) (lf 963872580610506763) (lf 963872580610506763))))) (node (node (node (node (lf 1335443) (lf 1117004867103031372) (lf 7969849224932702535736) (lf 1335443)) (node (lf 3288719399) (lf 837764097147093036) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 9150611991234194735176) (lf 16040730831) (lf 16040730831)) (node (lf 8523800679) (lf 747674506507747340) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695883) (lf 810733700873879580) (lf 1695883) (lf 1695883)) (node (lf 35737953558581) (lf 7822338320538517733428) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110882003) (lf 1035945568885227606) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244315) (lf 828744798566531092) (lf 3244315) (lf 3244315))) (node (node (lf 837756402579759242) (lf 9150593952646429409308) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115624272048) (lf 112157702848566) (lf 106115624272048) (lf 106115624272048)) (node (lf 52232909938719) (lf 8456634474) (lf 52232909938719) (lf 52232909938719)) (node (lf 3457357) (lf 999913472794427412) (lf 3457357) (lf 3457357))) (node (node (lf 125905692565637) (lf 109958679560232) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 963872583295090746) (lf 13490512069) (lf 13490512069)) (node (lf 16644882660) (lf 138001997414432) (lf 16644882660) (lf 16644882660)) (node (lf 864776894657298439) (lf 999900278654697504) (lf 864776894657298439) (lf 864776894657298439)))) (node (node (node (lf 188423) (lf 136348770959450) (lf 7969885257028256448574) (lf 188423)) (node (lf 12819226791) (lf 954857686519414828) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298487312) (lf 963882478899740748) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056413) (lf 7231799293808627335180) (lf 2056413) (lf 2056413))) (node (node (lf 1712273) (lf 85769423601692) (lf 1712273) (lf 1712273)) (node (lf 66524816023593) (lf 1008905279020679220) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798002144061472918) (lf 1035945570495938646) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260715) (lf 107756703186964) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 864785690750451752) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 117655261069366) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332689952801) (lf 1130534357749841932) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490135) (lf 7231871356900223533078) (lf 3490135) (lf 3490135))) (node (node (lf 126455515504802) (lf 117656200593448) (lf 126455515504802) (lf 126455515504802)) (node (lf 1663051) (lf 102263038017594) (lf 1663051) (lf 1663051)) (node (lf 69826572574827) (lf 1130507971215212582) (lf 69826572574827) (lf 69826572574827)) (node (lf 7516520459) (lf 6789194542823244169252) (lf 7516520459) (lf 7516520459)))) (node (node (node (lf 1400971) (lf 136348770959472) (lf 1400971) (lf 1400971)) (node (lf 97318457409680) (lf 1008900882987483180) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839167571) (lf 8265105231896812109908) (lf 5839167571) (lf 5839167571)) (node (lf 991297) (lf 855760899175350284) (lf 991297) (lf 991297))) (node (node (lf 1237015) (lf 7822320292945868685340) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 1116991672091082804) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288969) (lf 126452293746778) (lf 6510288969) (lf 6510288969)) (node (lf 3506485) (lf 828753594659684372) (lf 3506485) (lf 3506485))) (node (node (lf 14966841503) (lf 963869282075574312) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 125352782102582) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 137998775877654) (lf 15504007363) (lf 15504007363)) (node (lf 3457381) (lf 7969822184643240591382) (lf 3457381) (lf 3457381))) (node (node (lf 102815948431523) (lf 126450951569448) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 8412724209487914467392) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 1130507971886301232) (lf 974947) (lf 974947)) (node (lf 102258474139659) (lf 6789167522324991524902) (lf 102258474139659) (lf 102258474139659)))) (node (node (node (lf 6346382602072256233604) (lf 85769423487004) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387139475112869908) (lf 98963160481844) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531272257522401300) (lf 1008922872280514644) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195149) (lf 7674611223571009454092) (lf 3195149) (lf 3195149))) (node (node (lf 5973155873) (lf 9150539909450900865052) (lf 5973155873) (lf 5973155873)) (node (lf 105565935583406) (lf 963875879145439286) (lf 105565935583406) (lf 105565935583406)) (node (lf 1558297154224275530) (lf 1117015861346893920) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195205) (lf 936849882931986452) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 7516635176) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 8412580091001303466042) (lf 127008023060679) (lf 127008023060679)) (node (lf 13208400242012121219110) (lf 1130500273828397082) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3482023) (lf 936833390257373210) (lf 3482023) (lf 3482023))) (node (node (lf 97318390292621) (lf 810742498443296812) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 954873079682203720) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056419) (lf 1130517868967493702) (lf 2056419) (lf 2056419)) (node (lf 1116994971498381370) (lf 7453277332776530870314) (lf 1116994971498381370) (lf 1116994971498381370)))))) (node (node (node (node (node (lf 548875) (lf 954873077803057163) (lf 7231952435987167510576) (lf 548875)) (node (lf 97318390243469) (lf 954857684640120876) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 963880278936961096) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 1130522267282505802) (lf 1728691) (lf 1728691))) (node (node (lf 139275) (lf 7895981168451274506268) (lf 139275) (lf 139275)) (node (lf 1098979476296319140) (lf 837768495193604148) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1098999269653364932) (lf 1026937271729553492) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3244303) (lf 7010591487311040937996) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 8486466129995403804700) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 105560230330422) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 125352782151780) (lf 15101305037) (lf 15101305037)) (node (lf 3260743) (lf 936853181466918932) (lf 3260743) (lf 3260743))) (node (node (lf 1351717) (lf 900825483422728232) (lf 1351717) (lf 1351717)) (node (lf 1035945575865450695) (lf 864793391492759610) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16040911047) (lf 1130514567479771162) (lf 16040911047) (lf 16040911047)) (node (lf 3539315) (lf 936839987327189024) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1409392645) (lf 116555749425163) (lf 8781532985775163473976) (lf 1409392645)) (node (lf 7449468971) (lf 8412580083304722071596) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 109958679838792) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 882782497342128140) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 9150395794262824747036) (lf 1187857) (lf 1187857)) (node (lf 4362543159) (lf 8486457135990288580660) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415303) (lf 8412724221582542372950) (lf 135804250415303) (lf 135804250415303)) (node (lf 3522845) (lf 747682203089190932) (lf 3522845) (lf 3522845))) (node (node (lf 18143888236557) (lf 1035913683316555804) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 1026937269984591926) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162911) (lf 1130485979237498892) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342673) (lf 747680004065984534) (lf 3342673) (lf 3342673))) (node (node (lf 1026919682161262724) (lf 116554273030184) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564270279) (lf 1008908578226700346) (lf 14564270279) (lf 14564270279)) (node (lf 1630363545429098570) (lf 1130494776941264932) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 1116978478823964700) (lf 909834881834975264) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 13422952580) (lf 123153758814219) (lf 8781623061066245931070) (lf 13422952580)) (node (lf 35737416605737) (lf 8412679162496524402732) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556937) (lf 8486511192379956658252) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800671) (lf 6272586616372495335436) (lf 8523800671) (lf 8523800671))) (node (node (lf 1812127763) (lf 837755298638151708) (lf 1812127763) (lf 1812127763)) (node (lf 16644571321) (lf 1008905279691817012) (lf 16644571321) (lf 16644571321)) (node (lf 66526426882133) (lf 117656200806486) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522861) (lf 765702099425329172) (lf 3522861) (lf 3522861))) (node (node (lf 2080595991) (lf 1008900880973791272) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 7114276918) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714764496) (lf 137999849668628) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490139) (lf 7969759134248457289750) (lf 3490139) (lf 3490139))) (node (node (lf 1333096278779019300) (lf 7516930088) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 99739700883462732043010058) (lf 8265060184905422045248) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110621361574202983892762670) (lf 1130534359494672422) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 94565516541963) (lf 7305739405685070168100) (lf 94565516541963) (lf 94565516541963)))) (node (node (node (lf 42333143932933) (lf 136348771008632) (lf 42333143932933) (lf 42333143932933)) (node (lf 3959857203) (lf 1116987273641803820) (lf 3959857203) (lf 3959857203)) (node (lf 14430150867) (lf 9150548947436481200212) (lf 14430150867) (lf 14430150867)) (node (lf 3187075) (lf 7010501415318493364236) (lf 3187075) (lf 3187075))) (node (node (lf 10604437650) (lf 8486421093999130017820) (lf 10604437650) (lf 10604437650)) (node (lf 1564735) (lf 963872580610506806) (lf 1564735) (lf 1564735)) (node (lf 136904298930391) (lf 8456634458) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522871) (lf 972868784883023892) (lf 3522871) (lf 3522871))) (node (node (lf 4362346513) (lf 102258474139688) (lf 4362346513) (lf 4362346513)) (node (lf 7822338331541218279556) (lf 136347495776310) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 195719848542244) (lf 1130504671606538262) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424615) (lf 7674728322658879438870) (lf 3424615) (lf 3424615))) (node (node (lf 837765199679471754) (lf 8456585256) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1495237412451287052) (lf 1035933474928508992) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 679987) (lf 1130534360165761072) (lf 679987) (lf 679987)) (node (lf 6040240139) (lf 7453313359374526644262) (lf 6040240139) (lf 6040240139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 109958679560203) (lf 7969849220534656024624) (lf 77978150488493595035746308)) (node (lf 792728653582860428) (lf 94565516623916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 109958679707720) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 1130525566220091472) (lf 2007253) (lf 2007253))) (node (node (lf 81605370723245044590002182) (lf 774704904928591900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638441930791) (lf 864790092018352180) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775721031) (lf 1117009263874359380) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227927) (lf 7453340366678639755276) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 1035913683048022044) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592289) (lf 109958276907062) (lf 4362592289) (lf 4362592289)) (node (lf 14832738461) (lf 126451354255462) (lf 14832738461) (lf 14832738461)) (node (lf 3457353) (lf 972885277557686292) (lf 3457353) (lf 3457353))) (node (node (lf 55528894341157) (lf 1026926274868150312) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 918836585679126586) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526599) (lf 1130534358689366042) (lf 131407143526599) (lf 131407143526599)) (node (lf 3449251) (lf 936845484885409824) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 117655261069323) (lf 7674755362948341383224) (lf 4630814725)) (node (lf 11879702699) (lf 900814491930394668) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 1117002667207360584) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 972854491231715340) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 918820090991263772) (lf 3288604689) (lf 3288604689)) (node (lf 8120639543) (lf 954862085505450036) (lf 8120639543) (lf 8120639543)) (node (lf 118211661586583) (lf 1008923972731666518) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260711) (lf 891797393312530452) (lf 3260711) (lf 3260711))) (node (node (lf 1279038238836817932) (lf 85770363551772) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235326147) (lf 1117009263874179126) (lf 15235326147) (lf 15235326147)) (node (lf 123160269275294) (lf 1130494775330652172) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473749) (lf 972859988789952534) (lf 3473749) (lf 3473749))) (node (node (lf 56628540137507) (lf 116555749425192) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399365) (lf 1026922978078392378) (lf 14027399365) (lf 14027399365)) (node (lf 13355938164155175485482) (lf 1130514568150859812) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 109955994943499) (lf 999917870841004064) (lf 109955994943499) (lf 109955994943499)))) (node (node (node (lf 1138699) (lf 126451354222603) (lf 8191291228506517274698) (lf 1138699)) (node (lf 91880723694654925561987088) (lf 963864886713696300) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008921229322191048) (lf 1035940071998275660) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 69826438225983) (lf 7305604284502109274124) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013756563) (lf 7822284264148849655836) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 1026919679543509044) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401673) (lf 123152416637018) (lf 5973401673) (lf 5973401673)) (node (lf 3260721) (lf 882795691481792532) (lf 3260721) (lf 3260721))) (node (node (lf 6375596055) (lf 94565516541992) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 1026943867054456886) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709823844560) (lf 138001460477972) (lf 123709823844560) (lf 123709823844560)) (node (lf 3375457) (lf 7305703369191469744150) (lf 3375457) (lf 3375457))) (node (node (lf 58827831877675) (lf 1035951066443415592) (lf 58827831877675) (lf 58827831877675)) (node (lf 927853687049044106) (lf 963875881829974080) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 1130512369530224682) (lf 131407076245678) (lf 131407076245678)) (node (lf 963869282075574283) (lf 8191237164420267802660) (lf 963869282075574283) (lf 963869282075574283)))) (node (node (node (lf 81000834017446539126980612) (lf 918820090991149084) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 1116987274044571692) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1035944469373599828) (lf 14430134419) (lf 14430134419)) (node (lf 3285391) (lf 6789149493632830849036) (lf 3285391) (lf 3285391))) (node (node (lf 2214780949) (lf 918820094346887196) (lf 2214780949) (lf 2214780949)) (node (lf 34638576148527) (lf 1035930175722176566) (lf 34638576148527) (lf 34638576148527)) (node (lf 136903762026697) (lf 1026943868799320160) (lf 136903762026697) (lf 136903762026697)) (node (lf 3473723) (lf 828759092217905172) (lf 3473723) (lf 3473723))) (node (node (lf 2617548835) (lf 116553870131240) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 136347898544182) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1130517865746268182) (lf 15906676933) (lf 15906676933)) (node (lf 3441003) (lf 8191327228716233981974) (lf 3441003) (lf 3441003))) (node (node (lf 24741897609229) (lf 810742494550982700) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 1116998268758130752) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007267) (lf 1130512370872401982) (lf 2007267) (lf 2007267)) (node (lf 8456159243) (lf 8781478932684030279718) (lf 8456159243) (lf 8456159243))))) (node (node (node (node (lf 1597573) (lf 1026932871938015243) (lf 7231979461982978293816) (lf 1597573)) (node (lf 1062946280693858444) (lf 837764094731173932) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 1008916275210747976) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 693631310173995020) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695889) (lf 7527082315773431414812) (lf 1695889) (lf 1695889)) (node (lf 93696104730989123407855638) (lf 900818889037381684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 1117009264277127252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3490073) (lf 738672804676943892) (lf 3490073) (lf 3490073))) (node (node (lf 102815008776339) (lf 8412724189696705167388) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115624272048) (lf 1026932871938015286) (lf 106115624272048) (lf 106115624272048)) (node (lf 69825498701911) (lf 126452293828710) (lf 69825498701911) (lf 69825498701911)) (node (lf 3342667) (lf 936859778536783892) (lf 3342667) (lf 3342667))) (node (node (lf 125906229436579) (lf 1116998268757737512) (lf 125906229436579) (lf 125906229436579)) (node (lf 1477229061658452038) (lf 954865384040333370) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 15504023753) (lf 138000520839200) (lf 15504023753) (lf 15504023753)) (node (lf 3416479) (lf 891813885987192864) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074117765) (lf 7114276875) (lf 7674728344649111994430) (lf 11074117765)) (node (lf 11745452199) (lf 954857685043019820) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 8486466156383682871372) (lf 62128917192777) (lf 62128917192777)) (node (lf 1121531563521802424) (lf 6124994649384040972300) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11879456909) (lf 1026906483658768412) (lf 11879456909) (lf 11879456909)) (node (lf 66524279119913) (lf 963869283418030132) (lf 66524279119913) (lf 66524279119913)) (node (lf 8191327264458147414166) (lf 9150611998930776129622) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3408169) (lf 91262015504404) (lf 3408169) (lf 3408169))) (node (node (lf 120956816408716) (lf 810742494416699432) (lf 120956816408716) (lf 120956816408716)) (node (lf 14161633475) (lf 1026938369496236086) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 1130512367516958732) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408215) (lf 7969732112650693017622) (lf 3408215) (lf 3408215))) (node (node (lf 126455515504802) (lf 1008923970718318632) (lf 126455515504802) (lf 126455515504802)) (node (lf 14564335817) (lf 1116994970223198266) (lf 14564335817) (lf 14564335817)) (node (lf 130307430383788) (lf 1130500274633703462) (lf 130307430383788) (lf 130307430383788)) (node (lf 123151745089547) (lf 7010528450110397169700) (lf 123151745089547) (lf 123151745089547)))) (node (node (node (lf 614411) (lf 8456585227) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 8412724198492798189612) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322158224) (lf 112158642667596) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1040449) (lf 747674506507845644) (lf 1040449) (lf 1040449))) (node (node (lf 5704491029) (lf 864776897476165660) (lf 5704491029) (lf 5704491029)) (node (lf 105015911276715) (lf 98964503085108) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426865737) (lf 125352782102618) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391797) (lf 999889283538255892) (lf 3391797) (lf 3391797))) (node (node (lf 14966579355) (lf 864790088797028392) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 125351439925302) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 138003608223764) (lf 15504023779) (lf 15504023779)) (node (lf 3375461) (lf 7231952421693516349462) (lf 3375461) (lf 3375461))) (node (node (lf 90068884478223274941366282) (lf 125351439925288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 105560633196608) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 1130525563669954602) (lf 62129856716849) (lf 62129856716849)) (node (lf 1116991672963498036) (lf 8191291207615796346916) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 112711552868493) (lf 1026906483658653724) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 963869282075590708) (lf 1482805) (lf 1482805)) (node (lf 1531272257522516036) (lf 116556688998484) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3514795) (lf 7231889365801174908940) (lf 3514795) (lf 3514795))) (node (node (lf 5972959255) (lf 8486457122796149047324) (lf 5972959255) (lf 5972959255)) (node (lf 96114251522628260181950494) (lf 102263037575222) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1117015867454570696) (lf 123153758896224) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3350935) (lf 855785088431357972) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 125351036895272) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 7896071256936496496698) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 1130493676758532122) (lf 1892455) (lf 1892455)) (node (lf 3211631) (lf 855768595756744730) (lf 3211631) (lf 3211631))) (node (node (lf 1351104630041640972) (lf 7527082324569524437036) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8117504253868195217548) (lf 9150503904843137646664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023651) (lf 1130525565012131902) (lf 2023651) (lf 2023651)) (node (lf 102260621656075) (lf 7969930279830390702118) (lf 102260621656075) (lf 102260621656075))))) (node (node (node (node (lf 1597587) (lf 112158642372619) (lf 8781505964177399201848) (lf 1597587)) (node (lf 4228259887) (lf 7379562415175108132908) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 1026930674659786824) (lf 13893198023) (lf 13893198023)) (node (lf 8523800663) (lf 765688905285664780) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433759) (lf 8412526031313100505116) (lf 1433759) (lf 1433759)) (node (lf 31339772813353) (lf 9150503893848021368884) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748167) (lf 117654858448982) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277083) (lf 855766396733407252) (lf 3277083) (lf 3277083))) (node (node (lf 837755303000948874) (lf 1008892086894460956) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12953518256) (lf 1117004865827602486) (lf 12953518256) (lf 12953518256)) (node (lf 105785658228184424664121374) (lf 136347898544234) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490125) (lf 1071971067906097172) (lf 3490125) (lf 3490125))) (node (node (lf 125906229436549) (lf 109959619084328) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512069) (lf 1008908577555562554) (lf 13490512069) (lf 13490512069)) (node (lf 15436906696) (lf 138002265882656) (lf 15436906696) (lf 15436906696)) (node (lf 954848888546885643) (lf 882809985133166624) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 319495) (lf 123152819290123) (lf 8781541996272953114686) (lf 319495)) (node (lf 16040452263) (lf 9150539918246993887276) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298454544) (lf 1008918473160212556) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007277) (lf 7453160222693544607756) (lf 2007277) (lf 2007277))) (node (node (lf 14027202705) (lf 1116978477548355612) (lf 14027202705) (lf 14027202705)) (node (lf 8120639529) (lf 98963160776756) (lf 8120639529) (lf 8120639529)) (node (lf 9076798001593970114710) (lf 117655261233238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3375405) (lf 108856349032468) (lf 3375405) (lf 3375405))) (node (node (lf 2214846491) (lf 918828887084204072) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 1117010363385823286) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 137998775795732) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359067) (lf 7305658333195195957270) (lf 3359067) (lf 3359067))) (node (node (lf 26940786663461) (lf 123151745499176) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081294923) (lf 1116994970625966138) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574823) (lf 1130512369261789222) (lf 69826572574823) (lf 69826572574823)) (node (lf 8456044555) (lf 7010555471708161441828) (lf 8456044555) (lf 8456044555)))) (node (node (node (lf 1663115) (lf 8456634379) (lf 1663115) (lf 1663115)) (node (lf 105564995960976) (lf 1026915280557473836) (lf 105564995960976) (lf 105564995960976)) (node (lf 6107603027) (lf 8412679184486756958292) (lf 6107603027) (lf 6107603027)) (node (lf 925793) (lf 882782497342226444) (lf 925793) (lf 925793))) (node (node (lf 5838659603) (lf 8265042150715703230492) (lf 5838659603) (lf 5838659603)) (node (lf 1126004372998078618) (lf 864793387331960886) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709622509781) (lf 7517061210) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522869) (lf 855775192826560532) (lf 3522869) (lf 3522869))) (node (node (lf 4362346525) (lf 1008905279020367912) (lf 4362346525) (lf 4362346525)) (node (lf 117111747289221) (lf 126450951569462) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 1130493676490096662) (lf 15504007331) (lf 15504007331)) (node (lf 3506533) (lf 8781478923887937257494) (lf 3506533) (lf 3506533))) (node (node (lf 6862972516324592599178) (lf 126451354222632) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 1008911877164236864) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 1130512369932877872) (lf 974931) (lf 974931)) (node (lf 102263909990454) (lf 6789194543922755797030) (lf 102263909990454) (lf 102263909990454)))) (node (node (node (lf 7526974222789667537028) (lf 85770363011100) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11363446580124630417428) (lf 98963563135028) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 121510599237829) (lf 9150593983432754987092) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244301) (lf 7969759128750899150860) (lf 3244301) (lf 3244301))) (node (node (lf 10330573028833030750228) (lf 954848891365916700) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 105565935583390) (lf 105559156588598) (lf 105565935583390) (lf 105565935583390)) (node (lf 1558297154224275482) (lf 1035953265735155812) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227973) (lf 972878680487821332) (lf 3227973) (lf 3227973))) (node (node (lf 12013854883) (lf 136347495350312) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 8486367067296275890234) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400238163494748198) (lf 1130504671874973722) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359091) (lf 972862187813208090) (lf 3359091) (lf 3359091))) (node (node (lf 130304007577771) (lf 810742499382820908) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898083468) (lf 9150539933640156676168) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056403) (lf 1130525565549002822) (lf 2056403) (lf 2056403)) (node (lf 105562445135936) (lf 7969786166841337839658) (lf 105562445135936) (lf 105562445135936)))))))
set_option maxRecDepth 524288 in
private def p25955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199c29786a90a6a05aa027c639009e014c02a8d791b6a05548865145814e45128a4d0e11ac2364c8a3c0ef1a8d36fe20784131b8242246df46d1807a023c36880e4a28b02ac3b68d2ea28702cc04751418f321ba289fc1e903d641fc6e843e980be42241e88d3707d237f289ec141028e35d289dc1eb1a5944e66e085791bf519f63ca867ca1ab43541284bb78ca22eda89bcdfd2216383a89acd37221634ea899c567216717a485987568c93192467151318f2a1aea885c425221544be09f8127011e01b4896c6830f2619ea895c059006201f2894c639176a16f45d85127808a449631e80310271448e20784131bf544863858673811e19cc346511f8d0e023a88ec323011e0dd4343911b8f121c1288cc03f008236fa88bc4210a6544560b981b09bbf377c889c57922230c9c1bc510f864e12541bc510da17608e400e81e6a21712cc2995109881e104c6f090891bbd436602d90d8a20f42246ff4d999b3244160778d4ca20736148448d86a20300cc839467181661024338425384a6023a87fc04300663512365c06b049e19f43ca86caa1fb43d40da50fb97e22fac2e18be68da31a3c3c486868ce3023c2eb82538d16094c33886d0a1f3014c02a8d7aa1c3438487bc23d03694386870809321eb0054021469f8ef21a7a870c23d21c125364a689530b86252a879c63902fa079a878c031008d43be0c68ca684b30964865876ca1db432c02142599b4a09640ac8d731bdb03bc6ac425984b243a46d282330c720c0418a8deca1d318ec31c8213042e017411c90e8a1d7085c874c17703cd439e047869b21cb1e54342425984b236946f6cded01f23562367c08f0d9e1aa2444c63904f3016c08e42598c72222413c8de7062a0c04049825884f341fc6ec827903d636cc0f690dd1a79438631c8304a1bb00dc866c0b50085293e0aa90ba911309e483f8dd9012a08cc6f381eb03da36cc69e87a9806e010a357c6910ef21aba13cc6390f520c1413c809521991ea644487a9149d433611e82331b8e379c0df8db3148700cc02148898bfe17d40ae815902aa384c6b988891c16422470084bf092a290a859c7990efd293e2ff85f502ba05640aa8e131ae6363c27c8e0b2112380425f8495149d41fe31c81a980ba06a249bc05f20fd1eb633886b08f5318f42ff85f5013202840ae815902aa384c6c78da50a36145427c90d31c1642241e884bf110e291409b83e90a9509e62ff85f512a62514873827902ba05547098d8f0a3613e44a18e0b211212fa13cc95304f2195c49e476d8062010a337c7970ed909e63d486390f5a433430085ed0cde37b418f823321660484009801d034a35641448db304f224da859c63d21ca04da3d4c7ad0c7224ec4a28869023a42ca337c307129a18e449d87ad21c237640e887a90f56437418a8da51bce02bc86b84010cdd439e31c893b0f5a251431e815921b2363c083813510d1439605b825ca1c71ac404786710d15436631c90d8a1c318e40d4c23903c5068e0d180150351437e1d88048a1bb369409e8639027e05046c78d7321b7016c86cc0c90241435e12790d5811e1b24367c7930d0519be31c80af049e1b2436786670cde1a0c355808f21a2384c297853502d6048c869811d1b1d22266c78da521a618f427c81351111434e0928d58a1a3104420690cf9c02422470550cda196431402150cb8c72432604980950609431e0ba81b48ef7056407346758cea1dea862c63b0bfa17b401980350ae9430e00b8021034142f685b90bca18300d41d750bf816a011a85eca6f0ca629aa85dc6392173016c09050b78ca242d632c8a6ca167041c6c742ff8bfe17d41c18385084a12e217ec2ff013e0bf2373c60f06a6142c24046798cf21b9a854d0a90dd142c60bf81810c1142be083812c8daf1e5c36b44978c460dc424b50ad849a297a855c60b08ce138c24146e18f321b82854c7990da9429e22f8478a14b038c14b47838f0617a2798c6a30e5b1e3c396469781f63cc233bc6770d2d428e394873f8f321cfa850c509026d427e39487358f321cd284ec0d504f9426e31c82df05c209c40f0509984fa425e35186d98f1e1b6284ac65314c1158600e801f0ac11bee31384cd0ccb038c24c45ef8bfa17bc830445988be11941a5800f0df61e4c332444f889e025c22c5093898a424622e847682f305e40bb82e2a11f0b7c171805d02ee08e40f040d3896612ac069508d8176010a845c3bb00910f3619883cca113017c20f833107a90b8e31c82e2a10f0e0c2c1858b0c1142161358286a1070274011417b82f205ec3045081883e0e0283fc42107a9299683f85b50ad6154c532507f8b6a297a83ec3b7008941ee21480a4a0f3141c1fd4f158bee180c25c4ea59e423a942498f14a0ef141c1ff50758c722efa839c3b9008d41c62da8644a0df18e45dc506d8b46167c3148636a0d702ec02350698766011a380c70120cf1e4c39044bd846a173a1e6c05f083e0f3225bc4bd0bf212da296c63d0a9d115e20d8457012614ba294c52d014214a2832c419074a0e0a1d7c0bd075e0112831c19f032e008a2f8c5ff0be241862878644a0bf08ec0f1505d8f1a1d663cb8758a0b717fc2f885b520b3141c32250578782140a82ac445089a0292068c0d10235414e234846b004506f60be823703790af6289846109f90aa615482bd12f9) (q (ReplayFast.packedGroup 6 0x4574173831b05260efc85d801d228e08c40da43bf85260bc402d863d0c72027c1df813b125e047c00e81b51a8e04ac69743bf82ae0284049809f05260bc486c805b229e4574173831b0bda18042fe863b0c720efc497811f003a004c0da807d00fe351c103828b1b4e2b5c0c680db1a0e32441ae8574877f0a4c8a382f1229e4574173831b06320a6c2f686010376199c1458ad7077e28340c4894c877f0a4c1788269048a01ec1df8d07031a09ec0e287778db61ae63be86b8877f314c68e85f50bfe165c2c68c2908a612fc21889611c1e12546fe4121809e0a3c8a7915d05ce1eec31e85ed0c0218e44f282ef05e2338c42c8857063635d486c8d5d0526364c11881bb21e6199c0da85771b2a0a2c6c8801d004205b456b8189023e048453481d70276028403d86bb07aa173462987951b3e36941df85c78eee171a542c63d0bda18042ff8043006600d4862828b090e2d5c53e8b2b031a03646a249e58fda013c8a7915d05ce18f431c831b1aea02ec0218993802600c409d811e930b1d045a8496196760bc466146cf8d9e05aa148c7790d110a3e148828f1ab618f42f686390bfe35044c98d8d02b625845d38529094a120c6c584d51725258631c89851726258407649858c7a18e409a898493270a3c31c8ba120de013c8a7915d05ce144432785151b1e1d045d3498581ae23224b0c63d0bda17fc8af47418c7a0c6c2a586e9846a44ea147c29121b218e4837863d0bda17fc1478483176e18e45d0906f09c613b45cd852921c10a3e86c82911a7e18e4578804f17261d0414786e901b22a12374c291132618e4837804f229e1ba48ae47418c722e4c86c82911a7e013c8a7915d05ce17b43008d6101b22a14145866706350a46027863920de453c8ae82e705220c64374c2c1176d199e11890c6852318e4578804f05260a448a7915d05ce199c31c8af101c62e6c6a38d4d058a0c6c6a1823101ee06d46aa801509d241aa333c639150a2bc40718b9b0c7a17b42ff80d91726120c27182c50631013e0278d4e85a706fc6d5404f8c72013c1698a851ace18e431e8d41026a035446442d39a9e17b430086e90515013e4b082d31a9e432c333804f0f4a293a027cb07062a1d04120804e8e83432c5a38b690bea18e42ff907f060a05746c6851b0a2a2cec5a884b90ddb1394025466785a617b43008667051229f2333c7bb056a36644c9404f9afa199c02742d39a9e0b4c374cd6713c90b4e2f6860105160b4c15587ba8dcb1e5c3a042d3930a188413487bb0ca243b416986e90dda1e643c786d50dca09ec14a818d035a343c3298d1a9a1f194c68785951a0943b64c28ad58ca62b524c2c9851bb7453468f4d67949e432c3d249e59b0200cc876498584d21eec155896117da1eec2f686010c720b4c37487990daa26146f48d7f02aa0c14144823d04662b5c6dd8ddb037e09ea4c2c63d0bda17fc1608ad704fa036464886350905258631c830705fa353a345c68b011d1eee31c898513ce1eec178897a8f7718e43dd863d1a9e25846ba8155149e047400990cd027525864b08d6701f227926b3c9610c7226144f3897b04d2188414b86e30f2e1bac16949e59a7e43646a049939ace43646bf496193ce195c4b0472b8f2e1caa4b0c99312c203d488249618c72261414d91610dd2458c3cc89e50daa0b044b080ef22cf099c13e4d4f9b02366c86c8d4f1ad1459613382d2a2c719444f34d4f81de353a8b0c639130a279c89e897aa2b7079c6e5514f860e18e48ad914f20dd457631c915ca2bf137c241515da2b62e02506c639143629a41788a0ca2b7456c17482f117d9456e5b482eb160d455e3308d1ca29f0bb45785115a22a15dc2e4514d8cb234728a2c26704f544fe6f8840f1bf143660a990d8a27b09a417882d2a27710742e6510d9af616946c350e9883a0292870c51b1ae141fe31c8159060936be0aa83049b5b02d48954d2d9a5a36b469281251a5136b609581271a8134b66a18d75025234aa4a6cd4501de357a333c13d21da004c073913d1ab604fc6ae4301811e439435d404f84b2013c886803f044243842fe85f5228a02bc8a7830100ae023c34186670cf636bc2c990ed004a00c4019803521d241fc6d4894d037e34b46d683dd00dd36a66d4913b1a6136be1d590cb00950c068a28259009e443401f82210c7236bc844914d0756012c0248093012a02d401983011a7244fc18380510ce136be02790e104b218f431d85fd0bea164c8a991571b5e017c1ea83d1002e0cac86683fe9b5f35b470191390bae277c0df80f71b5e381c8acc0332115455e31c91558142028c1825153817a45461dc804aa29f17fc2fa84010812103c20a8413229a37fc6fe815d0a6614bc2a284baa29b422470180bd074a012a1f4c413081e102420083e9224634e470183a5217f00c485f514b9ba242246e75145809e451412c51498f121ab289fd13f1b5d36a60f881ed1b51451601f82210c7245140218093012a02d405e830121d234ac6d0830720fe014433881ed1b29451631e8013006200cc52790e91a5604dc6c88d431aea04a40f881bf10d144360ac90cb1b7f039c3d2c0130085013e12c822121c218e48a2804f2292056417e8305060e026c05182391b6a039c86c8d791b2604fc6df863d003e0f546a381351b8204942d287a51222023c27c86831b8a) (ReplayFast.packedGroup 6 0x34c48d9c031219946c66e88dcf064e35ec6eb84f9080643e434287950e260f1c1ec83db1b9a34c401a90cca343468411282231b7946868d08dcaa35f08d412f51ad8026039a6dfc0971b7d10ee2eb843aa35346a46b951ab9bc237242d28de6a20b16240db4d459a8a44146e451a98b4a358a8d2cdd90af236d240ac63d0c76016c02c805f1a520fec40a8d86a34308a46da514d8526453286cc14d02a235c486c8d8ca33736f412c85fd0bea164c6f7857919b12fb62fe85f506de15e42c98cdd0c9e466a57fcbed15fd46261868afea21344246f34dffa31246848d191a5234e2e946ff51a79be610646f74ba58c720b3c3278ba4a34b468470884191c01468e6e984191b9d468620e84271bf9467e214841d1c1d438632f8ce69bff18e46ff8dd71c26422416790e11c1120561ed8814a33b0c9c1e54b998c722e945cf8517173135666eb84251b9d030e0618d589bdb05240a58df6907301746f68838a32f09646de85fd0bea0dbc2c99196a337383c6eb9199817e464a8cbc57919b233742de8cda9a93122c6a451958f2a1c4a8c9c05d045e02921e8c05f07a146463278522a31f36d40fe8d2ea31b1c0c38287950f121c4c34383c7011e0f6c1118df59a6a07f46e54d4981d20524051809d00a618e400e80c103ce043c08682cf1a912e3e2bc8b8e8a8b37cc2a28df487ab017c1ea4bb393be278c2e189ea971f18e45d94b8d8c7a18ec03083db07f618e45c78b910b862e328c5c5a515e1462620d84251bf9461e11880a4a2ef380c70885a522ed46166ec81fd1a7945de1b785fd0bea18e48bb8dc2a26f44dc6b7517b8292014c8bd5129884a10a47004bb3a2522eca8c1c4291a7f08fc69f5181843e08a46db4d55847635528bfc5870ba145f621489e4a2f7031c14986d0a2f3371470985fd0bea18e46ff91778b2637e62bc8bb083fb08bc0fe42f784660c1212cc2591bf10bd627c8dc10c9e0b3c0a586890ef21bd43a582f705ea0a4c8b486630a42122c0765175812e097a8b9ce0b0bfa17d431c859322722ed28b8ce0b059e193c8b7ce030c7a18e42a58d9f0a7a2ea28b6c7210875452e69c82131bab07b48834451883a08ec2e643a18d121de43a586850f2a1c4c6e58dcf229636546eb8dd9078e193c1eb851f0a6a14f429c8dd31baa0e84228516b9b9636546eb8dd90c9e058428f468d8d1a023a8a7c2cf0c72453a8b4cd7109f235b2867ce1309f2433a8b1cdef1bee422427c8df0a2c3452c27c8dd69a9336540928d48a2bf024c04f825ca21b013c8868d8e879716941e5515b8c9e13e448a494d8a7a25323cbc7971b45453e2d2864b1771453624a86d0a247448c700840b1c15451e6fb815b1ad144b6341808ea20f0c341678a14a20b351410f8dcaa207023c86a86830f261b246a18dcb03d636aa879d0f91af605cc86550ed881a104488150e5a1ca08ac1168dbca1cb371c1148df8a1c7441c70450d19b96374432784f919b9192609e90d121c619246f850e38c9e0b3c18782f4a1a318e48688d9aa1c316945d050d19b3e0b3c2d284f91741432e87181b08c9313e42d28648a0ff35cc2fe85f50c7207645d886bb0b261e5484486851ada103c0474bb7881e104c5db506783d2078a6f6c5a51b951e5e0ae8d9a8f031e5c3c085e89b4f18e44c0896785d6259a5f6c63917da0ba41768ba495ff18e457f8bdb05e22de26cccb630b7a2d82179c2cf05e5362e0508d67813e17326abc09f013218e40b6817322b535562bb85d09a9f37640fd8db29a8b089410d8ddc9a870c3412a4d418a7a10fa69fc5890ba1343e20a90d097db18e45a682eb15d12ede6cf90891b392e9e049809f04bd2e6e206808e972737741498d64968f453c5c04b07801e023c8728668941b28346c741fb82ee07ea542c15b094a03a2506c2cf1bb11bfe3c486fe8e171bdc38541fd80b218e40fe81e293cb08d42e64985a25a023a4b0c685011d2536047843f20ce1a0a47ccdc9059e3772103c05d040d07ee31c805d03f6079245dc6511a15228e31782c490b30b3c0ea47bb88c2144c27f47a98a2633ba3a0c291011d1bae123824917d519ce11781e6840f18e410346678f2e1baa2f6c5890b8f08fc2e543bf8e4e1bdc34042ef8ca62fb2147c6730e4d081e0be823703cd0486846831a823b047455480d71145047606a80d911f1013e31e85ed0c02013c173914f22ba0a3c18d811d1a8204d409082f1125e34b405b80d515ae290c1454121809e453c8ae82e70636047431e8135117634b405b8a850f750476027914f22ba0b9c090831b051e1eec31e863900b6081c1778157023a04ec05b8a8485df1eec027828f02420bbc10383bf01de355a1dfcb4716d2453c8ae82e70c9e14545a887411bd90bbe1038b69168e43648a7915d05ce25340ab8d710c9e14544c28d72840f436402d914f22ba0b9c18d85ed0c020bbc1788857077e253404f80a102ae35c41038d61037643cc33381b50aee358c1458d5f004205b456b818907aa075c6b686bb081a17343ca85c71ae5081e86c83bf129a024c178805b229e4574173831b0c7a18e40d68d13040e047c09d87a900622162103c09321b234fc02d801302222164497812b1a4e081c03e494d80b6453c8ae82e7063618f431c811d217604ec00980b7008521662f686010516357c56b818d1a0e165c02343bfa29e))) (q (q (ReplayFast.packedGroup 6 0x382c89c82f51ada0a4c6cc8b5e85eb380c31e815b1b3e152c704853d0c9e33ca084c00b0142279487285f50bfa164c09e8109074201840fe83c505ea148c8a7918e8a470a4c34d82cf1ac50bd631c82f5097f0b3c8c543c58bea17f42c9912300a618f431d86391b8e35cc7088e011b4a283414980c701622bc45748aef0da20f041b88ae315c20ecc1fa43a18bea17f42c99123223218f431d83fb026e148c1d08dc31a5e364c1ed8b8d024e22bc17888ee874318ec31e83fb097e0f141d045238c72371c6b98e111a7a19b414983db059e2b8a084c00b0142279404f80990c72056c5dc81090a46375a336c0531c2246146a78da507b602b4014912e897f18ec31e83fb052635bc6938d6b07b62e342bc82f118a10e861d08b44878b15e46fe8d3707b62c6c2e18b2087432d7c1e08b18828f1964673410b817e106c052400b8c72002c02e822f0213079c061c0bb21e900964c2806e801717f42fa8639001600948868149028e37b46f88dbd1b9609646b4910b0b4a164c6f7919b0af204245d84025804a36048be90d8804b45f46f6400ba1f218f431d800b018644341d084bf004a37c412c80bb0b4a042c1e2852f0a6612842a783a5008e00cc01891251a5a08546d58d3503de223a1e2c36f22c643141d28047006244946968910821710946df40638756011a012d1a10c720b3c0128dc11ada382c01f8173018e0a4c57b8af10c9e170c70481b3084a14cc358848b0e9a1a4c0724025a3420dbc05d80250dd20a4c8a78d72804b0b3c31c87db0fbe2ba457883c309f246a42d283c5018e371c709912902e614cc245917b01ca1a4434787790f1219b435e869d001e0754085802500c607a4091807d1a7912fe1d080c3221a17d42fe86390b2612fc6f88dbd1bde096405d85790b4a37fc8cd44bf8bea030c2fe8593074244340058639059e12fc6e08d6d1c1644e41498aee897f0e84061910d0016468487c8bb90dda106c25f46ed817617d42ff852f0a661bb425d47e391560bb4461469b8c720a4c6b58d73235237e225fc2cf0c7212fc5d08ae90b4a1a6c6e344bf859e12fc34d86e9a29e371a34dd11902e60a4c6b58d5d1ade35cc8d48579016241fa25fc0970c7a18ec31c8af107822b8c1fd83f5006241a21d0c0c3221a002c8d08dcb1ba236d46b18dd901760a4c20782f506de0e842128533091645ec25f83a51b2a02a48788d30897f109429984a10a5a14ba1d0cdd722c2193c5a642f59bb217f42fa8dcf0b2646943258b628187002c31e863b046a1ba4061804f1b02361c6bc8d5b1b1202ec14983a1084e029402c82f510290e866bc8d5b052617d42ff917d1b0a12fc6c684950c9a2d02061c2350016030c1d0842722fd0e8637485f5234243e42ff911913ca45f420084bf074237c46de8def1bee35a46f98327092a13e459989b5035a0de45f6918c874345f44f286e9059e17fc2fa84bf0802446431e854b0d3645a41d080c71b8237ec7048d4922991a6e31c8ae9173237141498d708743100431c84f922d237146d1919f018e0a4c0588aeb011e1a143ca869b02c2042a061c6e9046a18f431d8dcb1ba236d46b180bb0526030c21380a500b21fb43f482f587f60f043f140c39ac617d42ff917d1b9e12fc6eb849509f22cca005c00b1ab244340618b8f22160dbc05d91a105ea37c46cd916304b2169486283a5224e0e8448890cf824e34d2862cdf71b3618f42a58df30a7a333a17ad10b06de443487c82cf218a453c6e08d9f21c600fc687864f174a45bc17a83a5011e0e840548d38a18b0b3c885836f017618e46d290cf1b9a0e9489383a1118e049c69e4dcd9c2618f46e64b8f8bea17f42c980bb0c722e3c6f88dbd1bde09648cb85790b4a37fe5d88107124e44940214b8f8bea17f42c982cf1bfe37046fd8b8f1c1537fe2fa85fd0b2602ec31e8bb90a5e14cc2528d7b0a9d2ee616786391bfe16945dc864f22f137fe2fa85fd0b2602ec31e8e1309f235ec6e6c54b1b9a3842061c00b1ab236fc88580c31be2382c167864b22e5030e2fa8d590bfa43e40058dbf2216164c88c841b0a22100404b91a10c72030c6de8def17da09641938579011e1694343919b17621e240838705124e0dd41c591268187037416780c322ee44da061c2cf2232453c2008da50162023c34287950d36434c061810a9b7f36fc1b784191bfe37c48b88e089bff18f42a58dff1bee453c7094dff89f237fc6e68d9b04b214f42d28cce9b9b18e41678ba5173e14f46d24dbf812e17f42fa8593085635ee1dc859f218a011a6accdbf13c9352670180b11b3d2fb66f980b11b35148e6ec85fd0bea373c2c991a521a1002e6e891b11bb2103c6da803f017635ec8d090f91b2a148c005808f01521db469843a1806241aa005cdd9081e36d401f86870f121c14005910b0a66373c2458327234a0de2005c6890ef21d2c34287950d3636546ec840f017636d46e58dd70c9e13e428f916b0a7a04345f6800b0741148e6ca8dd11bb2103c6da803f234217f42fa8523011e02c46e991a3083610648d28dd70b264342291cdd9081e36d401f80bb0d0e1e2438285231bae356420d8327234a374c1ba838b071a3734026c0350099148e34487790e961a143ca869b081e372c32784f91a92148a8d8c9e51ba21ba46e984031b6a00fc8d090f90852109c8d8808f015a) (ReplayFast.packedGroup 6 0x94c86b85bd037e2c341498d5e861f371c6d9803f037e435a180cdb71bce2e4c187869c85e70c6c8c0863906020bcc6c98d951b4a357414984be85e72bfc0a48053061a02bc8ae83c3235200f404786890ef21bd417985a50d7a36d2179c1491b8e376414982f2860318e48d588f9168d059e005831b018e0c046db8d972212379c6f2803f02cd042631c8b79170213e42d28e12808b002c18d80c723020524029863d021237046f08e0b1b3e00fc18680af0cda01743748e090d9e018401880b50ce214bc29980450a9e1a4c35587790d120fa40474671880219c2367cde11b3e02bc029863d1a7204dc0ea81270146236c46b852f0b8a14d436746e99b3e382c0a480530c7a18e4687864f011e2f6c5c38683020e1e4c46d86a9224a04dc0b580b50a7a14e4701907d1c0d19b66f08d9f061a382c18d86391ba20b3c5c08b87052316f45c1410980160c6c063810905220c048d9866c8d7b0a4c34ec64b161919c601f805d0c72028c20d81e303d2080433890d7037e36c2349c535016a00c40b581230d3a01fa336c51123020524029863d026e0754051852f0a6614d4245866d1b2636945db8d2b007e02ac047917b0d0e35743c4910b0e0a444c6ce466d8292014c18680af0cda34bc093879d0d2519b60a48053007e1a4c0938d3d081e45ec0478d270d0e44d43c483270af21c141bc43018016031c8d983008b27193c5ed4301863618f409b866d061a164c180803f1006193c6e2466d8c7a04dc6d28da31a5a456a2c9c30d0602103c0b38d3b0743049c32588da8603384c69e84f9024e2342148c31b230236dc6cb91091bce00fc0b38de5236600fc0a480531a6602a404786870f121c140ea80a30a66122c8bd8d652216377a0eac05d0c7618e487581e282cf46040a4805309f2193c5ed816902ce147c04782910e950426005831b018e46040a480530bfa17d412186ed0742042402c80b5014a106c21291190b260c0416787970cda1a143ca86bb03aa05cc37441d5816a00c402c863d0c7607540f4808120d20fd2180cdd91b2a374c18685d721f5042600580c706361bb431e863b0c72084c09b87410d7a0e84005831b2302042420d852f0a6a0c02084c00b018e0c6c376863d026e1d041d0810902e600fc16791810292014c212874d0f2a1a140fe8797a2ee37f23a6c2cf00a61aec8a781d503da34f23a0d1811b6a3654698803f061a049c34d865511b51bb66e4914f1bcd031e00580c70c76017411d863903c6079c0bb8217002a4332063cd8b018d1af66c98dd51a5d031e00580c71ba20b3c6f0863d0636367c186868f016a00c435884290a5e14cc02290730a9d1ac631c8b79170e18f4704851b0a2a2ddc5bd80450a911a3e6e88de10c7618e48a540c7818e107400591810292014c31c831b0d1e36d46db8d93059e0c3405787f117022de41e184f9011e3714341852f0f2614d4354816b024a351a34ec447008d1a3e00580c70742460418d841d0a5e14d48d98300875f08440404301807e0524029863d0c7618e410981370d360b3c0b9869d0d1e0ebc69581ed0156286c0ea83c306010ebe167868f0c7a18ec31c830d220e2e046d483c100662dcc1d783fc8d3b0b3c01f80530c72365c69980bd0152049c44188c9118e07bc1e083c3225e009c87f469b8292014c6e48d311b2a049c055830d0d2705ac46b88d10d560f0c3a046918d12023a1d0c00b063646cc0fdc63d0c7618e4109813703f60b3c1d0868f09f2368c6ea8d3a8d1f18e45bc8a17061a07b469543a18c72365c6998de5024e13e446341fb9b9234c46ca8dd7024e0c3427c88d0818f07ec6da82cf001636dc31e86390636031c6c980b500620c345bc84f907423712336c403228507ee00591810c7a0c6c06380b5006207ec1d0c4290a5e14cc2a7804589ca01120fdc03f0292014c0b282cf02e60e8434287950d7607540f481fa874307f46f18da11c1e02bc5cd41fd8806023c05980b11b2d07ee05a863d026a44aa0b2c63d0a9637246ca8dd71ba60c3427c853d17a1031e005831b0c7a18ec1fd8137018e10a4084c52f0a66153c2528108818f18ec109863d0c72152c06382cf074213e44638b8b173e2de450b806902ca34aa063c63d0a9637246988d951bae374c1ed830d0a7a2f1a005c6390016026404f813d018e36046c38d7900ae00fc1148d8b221a363c0fd81fd03c6079c2078d771a5207a400a80290cda00940548d748cdb0f741ed8d83075e3622291cdf31be218f431d8d3507f604dc1ed812711d10bd6019908c818f002c17a80c6878b13e45d28dcc85eb024c1d5804a821318f431d863907f604dc1e282cf0212148c1498dc31b260bd469745238c7235746b782f51a4d0f166e98d951b6a34c46b183db024e0a4c45743a18c7234ec6d18e0f05eb049c1ed88c4821318e45788ae907822b8a063c053001604f4050911913ca448c87281091be236f412c8def1aae0c9c2bc82f51ad2031c1d085a51b9637d40fd8dab0052003c33487950d0a1c0c047910f01521e5a1d0c5f51b7a02844f282591bde15e42fe85930c7a18e48cd8bb1020e04d449342f59b7a02844f282591bde15e42fa85fd0b2618f406e91471b3613e48cd85a51b9637d40fe8127026e243a084c109001602844f280930bea17f42c98d7a821317d400580a113ca17f42c981091b82)) (q (ReplayFast.packedGroup 6 0x1df438744578efa1d721d0c799074111463cc876a87a71e643b143cf8dee1c9a1e2c7790e950c4e3ca831287871e5437e43af8f0e17a21d2c7850bd10e863bf85e8801f19ac00743138cd2003a187c50d2155021602c808481030164040428b8c220a2a180c05f079d0bce02f83d283cf01740f341df80ba077a0f0c05d03c1079602e81e485bf18e416f42e58c1e120a03fc05900fd01f602c807c8107016404142e18c1a15d216ec60f09110b4e30784848523183c240428d8c1e121a144c61105110a1e308828c84b3184414342538c1618da121c63905c9081e31c82e083fb18e416e40d180b6034208dc05b0235046602d8118823f016c08f410980ba04220fdc6112109078e198908083af00cc83541d5817a44020e0c24121d105ae36d81658efa1b0a047c5b50421011637b87168017002c047863d008643340498044821318e4339408f80b618f431c8992808b04ec444400b8016081c02285ed2219011600582070c7601140478df11bba372c08482590b4a059405e83b9008e00cc0189125042236a4696888e82cb023c6f8800b040e372c022810904b216946cd91b30a45042611f913b1b360c6c31e8df31a7e10a42a58df709f214f4669865717a1023e022831b0016081c31c808f1bc2367c6e8868f061a0b3c01880b5170e2e0435891830522382a047c00b008a05ac084808f059e07040b6408f817a0c6c1038d451b9237646ca830d011e0e948788d950c7a04dc1d08d30811f081c6e48d95061a05946eb841b015e103c05e814921f217d42ff8dcf0082023c34187930d52075402c80310d2614a4297815b20fa12ea0eac40f21f205246e48d95015e010404786870f121c14193830d02ca375c31e81371a621a6c093853511ae236c29485c309160de20b2c4f90b25042600580450636081c0b58165059e070408480430c7a024c04b85330a5e153c272804882cb37246ec8d951ba60c342eb864b17e104260b283c5059e37946d1830d021105ae005823f227605aa0e0c63d0c7618e40189125006a34b41fe88c711920f04462416d817a010a0b5c00b047e011418d82070c7a18ec69f809d012e10a40fd80310b12011c0db83b302ea0fd41d74167806a010a022c00b05ea02ec11882070c7609743b68214801701146bc803f1b0e015c0058d81230235f40278639063635d40a1830d015e05ac0ea910d1b1e0174207808f0d061e4c36481670382435c6a181e90b7607940b690ca82cf363c6be8d811b12175c0b341d59b0235e402781d5078646220eac0af028600fc02b808f0d0e1e2438284290b9a172404f85770b0e14cc1298d8482d7002c0228d81063635e48c08d7d1aea02bc0a18d8d21da0c340b581c103aa443402e824283ab00fc20e85cd0b9208ec2bb90f2838302f40df91011aed05ae6c68d751b0e013c31e863b1b12152c29e8bd107822f1c8d983fa808b01146de800b1bba087401f8df100a6366c09f80af02d6096489f808f0d061e4c36481d503ae37a418881c104aa175c6f983b908ae03f42a241d79bba366c0578dbd007e087404786850f2a1aec12c81e3017a0ee40eb80471b96004412141d7843a05cc2d281d703d607b46d590dd1a69078e6ee8d9b015e36f401f821d04b20c6c31c8df30bae07f402e82f303c6079c0f4817705a64352179c09f01460c3a0fec0af007e087404786850f2a1aec6e581730b4a075c37589e283ab09646f88df709f220e40ea81fd048702f431d86390772440402380150062085c0f241fd9be237dc27c81d5017a10b412c88391b3604fc0298ddd015e36f401f821d227e023c34487790dea1a143ca87131b96090c8ce8649234e02920eacdf704b2366c6ee863d1be6152c29e85d719a105ae6ee8d9b015e04fc18d8dbd043a00fc02981d51bd20c440e083011bee07f46f983b902d6023c2058def097e37ca0b5c429015e087434187930d9209540b585cd0476372a0fec1fd0d0e1e2438282f28603014c31c840d09f2435c3ff8b7917aa07a40e7905f1b9507566ee8d9b1b7a075418983b90602102c25f8dee860302f41f48dab02de0c0421480af027e087401f80532196355422845c58476174225fc42d0852173422b809f0a8a442c07b8d6888a3372c05e80af027e087401f8053011e05ac057821d007e0c0488183e98066011a180c1bf008e00cc6d5416b8d0e1e2435686830f261aa421480af027e0c042e6809b013e14bc29a8693219e05aa189c4290636359c187c63d0a5e14cc2a784e7058d0bce20184290b9a172404f85770b0e14cc6f78253891644420eacd9b027e0c6c0298df7081a13e40ea8451083a3774057803f043a023c34387890d5a372c17983011b9602f431d86391746337c0e7825314a50c0610e803f049a4452179cdcb017a18ec31c8b7917aa073c5128253a20208420eacd9b1bba37dc27c831b0c7a37cc2a5853d06262f420b3c63917062fc41788b08818f2bcc1758b6c808b031c00591810292014c31c831b008a026404f81671b8237847058d9f007e0c3405786e91c12056c6b6915d05262b7c58682cf0b8a16f46e8906704a5059e022809f0132002c18d80c70c72059c0ad82f303c6075410083011b26365c6d28d5d1b220a4c0df8da70d390c060f48aff230205240298301061a02bc8ae83c3061e0fa46b0803d0baa094a1f4d15d007e) (ReplayFast.packedGroup 6 0x39c26d5c12b024a3952035c1f100d501b6095806c815301540b9831280db02a4036478f8a1a1e3a6d4c6030519369e0f8806e851f0a3c21e4da58e6619241414da382e61a6a6d0c18f0506367e687856c9aef06fc6bb4d9d8c1a16c48304d9b8c620e843c54d998db61ae40e34d978c0617dc25d4d958dae0a0a6c9c50b0f1d36466c88f7b025239826c8c12b024a393a6c7c5b500f60ffa6c6c18d2289362e2a885649b0f16cc3224d8581b211f26c1c6ad04f51fa63f4884e8d5f09940c68551109e189485940e583661abc0724d818dae09f26bec0d922ce1b742a28b8c9af711746bd909f0df535ee06c84c29af30eec0254d77843a1a6a6bac4a901d135ce191838f06e535c60b78d6d845606c26b5c03521bd35a62138382821f13e40874d678896152a6b2c4870e89358e32487910c6123d66b180d501b223d26b1c89f01ae2a926b0ced11daa124c74b4d5f8c7219126aec34508fa1cbc39984570c9215ac2f2827e9ab70d146acc5530ac9177e2ef85e11701355e284854a9aab0d042b24d4f831a09fc36d86dd08ae15142b385e308f13526291875e9a8f09bc1454d458b7615542d34d43869a0d6c0114d418aa6159c3f4c7e90ec134fe02c805d0b66066c10a4d3d8e521cd424c4d3b81ae2e3269cc18b0ad934de2748af69a6b34d472083d91c7934d61ed83dd1ecd34ce2738af69a63111c2a74d2f874a34b62a284769a573ae475481271c452bfe57f86dc90c3196432888609a5313ac1484d278ace343e22b86da97db099484e4bd184ca09f25e3c05900b64282477c50511dd2ee626d8630976f07bc0f58e8097630914173831a974b399c0f68fbe9747097418d4ba1860a0c6a04dc09b0132017c182800a973f0f042d34b9b878213f25ccc4d5214d2e4e0b08ec2971f189c8524b8d88ba132423c4b8b8c4e038c26480d70932427c23c4b8788be135406c8b8188f22de613e8b738c921cca09cc05900b604e25afc0910022010a5abc51109fd16062c08608968f121c3774b458316213a574c5530acd2b8e5748ae31d7604a472e4ae995d23dda58dc6110c892bfe2a2847895ef18ac1294af1825604947294ae99d5604ac7254ae3824a049c7124adf8252399250dc2311435061601c80808307060c0c2860894a718240c282e2943705d40db44558a62024c22a470586521c1250bc57906ed283602b840d0cd1279629b852093c7109c1c349b582ee077a4c9c6510cb2345a493c6590ca230b2488c90f1222194c32b8bee922334843308bf2921f1964328865d17e123e628488ef89be1e3a474c5530ad5235e1ed83d91c4d23262a8855516ad231e27c83c6819f033c85c48c585c216c42d980849187028c04b81b7115f005402342558bae0952455c153111f0324074488989420db6212838684c3107c1b6425b84c2025412d48838a1e01ec09d485982160c7a428c4290979042e085854e909f15442b344c388ba130c23c48398aa244ca40ac5050c89200e28282908fff3cc409747f184720c0a1b6c33107050d961b2801706d91fb605c80808fd3192413d47df8c0a0b823edc8510ca6213a3d2c26b05c51e7639587590aca178c23b479983360a2a3cbc26b05151e561ab879388ce0b4a3c7c46705c91e261ae82e08f0f42a48b347858b7a16aa3c1c5150a011dfe02980570ec6117c3a1872d08f11df61e187228ef3156c2ac80228ee3120c3a2476d84ce0b523b5c17703c11da602b80550ecf154c2d6476388be140a3aec23905b636ba384c03f0e12446c3d6911f000a06c23adc01303410e6e194839b07011d5633e87028e9b02ac1ee802b00dd1d2e284813a8b9b025c04a85cc8e8f02ec0b3474182a6039a39ec32909661b7a39cc0ad00560f7c0374731817645421dbc3b700951c9e049825c8b2302fc12e458f8b1e1644304471f8a16183c322471d8a1a191238bd1b302650cd619a83330c111c4e20c83828e231a0c3a184fc8e1f02fc12f470d884a0e22382c39d07051bf620386688df3056c07346f78f4a1dea37ac23504b91bce05f84528ddb0bec052410b84660574085424182ba0902373c4e108ce1b9a375c53f08711ba61918372838305640e04241848241ea36fc42507011b3e13382d08d970f7c03646c98a160b92363c635058d1b0e20c83808d7b18d42d146bb8c161912358c66922d914ae245852a8d5b0e8436a46ab86460dd21f7c57507490cbe05c83ef0101093e1288661049d0cb6197832d0c11083601b820d07e60202354c20d0c891a7610e81bf0d391a9e28681368d3b02ac01481f10d391a9631a85a08d3b0144365402580a2009234dc03f2195116623184588d33015442c4693880e3502347c21f1a850f2e02b83ca8d13015c8ce4687882a4642342c639211d01be028806e821b014c086410f80a6043a1bac04106e901ae028806a8793015c1e4437380820dca1bcc04106f10dde0208376836700fc0d941b1807e06c2072c03d01c90f1e02b83c680db0144036407180a201c20ecc05503b11a0e3c787828ce71e3c3b346718f1e1ce2336c78f0e1919ae3c7875a801f1e2400746698f2644b2325c6f90de5192637c86de8c6f1be436345e98df21a9a2e8c6f90d31164e3aa87468aeb1d5439e45458eaa1cc2291c7550e3d12fe3aa871089131d5435244878efa1dc2242c77d0ed1120e3be871c8903)))) (q (q (ReplayFast.packedGroup 6 0xa026fbc54508f937d60c6884e9be7410481e838d207137c628d84fc9bdf0f5420b83fe9bdb05844694de98a2e326a5ecc50b06be0a3232ec65d0cae19445ec465d97b619746744de79bca194c3288c929bcb325432c8c969903320463ec6530caa31f2640cc950cbe32026f1cddb1bc337743298ddf8ca233e26eecddb19f6196467e4ddb8caa197c32d8d208ee71dcc565c6550cbe3472564cda71592194c5654da78caa197c56d4da5802e069a224c4490149363e28386ba8d9f42a43674d2988f633d62a2875e976f054c064811a974b1e3436b872b04fa2e2e2f3847894cb154c2b34a178c5613a425a49e593ca0ac414e897c93cb265414f8b08913f0ac414e898090af16f42e18c2290a7146c347484d8b7a170c644484b8b7a170c5684849804609cc41fc46f0c1120ee22f8763214611da417c51b1951209e7778edd037e3b2a3a7c5410e7e1d3a40fc5eb0c89095e12b82169037464c18d48198eda42a48a24817902e2f2c3298bc8902f195c3308c94901f2abc3298aaa8b5f15542e185ae8f63203c33086630f61203e40786550ca62f7a407cbf10cbe2f82402c17705c10bbe177865722ad1fee44f8c2685df0bbc5f547cb888e13c42a3436186c206760ce82e08f8f24c406d8c928f8b376c32986511a351f0e3e186530cc22a423e1cadb0cae2a3a3e0c6510cb22b6a3dec7410ca6196456e47b999de194c67647b199f6195c5ef477399ee194c67a476f9b4a11f23a0cadb0ca22b6237bc177034d1b4e3288aca8d973b0c78d853d1e411b162d88a6481c31044070406b815e01aa360cbb717490956059825488ab106c22a46bf880e2792014c0291b4d08c611890fc821f052c08746998826285a349c0ad0d951a3e22e8b8a8d13089434c468781621a4a2eac0af0d1d0f2e20783ca8b57102c344415182a21a1a291c5051a510f9e0bf81b8878f100c1e3420582ae046a036c02700d9080e2878d8e83ff03243a041f781761bda031c0bb00c5061631c811f003e09e405083d502aa002a068c26b03f9026e0ab80d0811b18e404d40878b561f54029805700a201543628853030a081474a8e7b1ca2021c3e381f70dde1c643fd82db1d1e193442f408780a2015402b8e7b0d7e021c046808b03d216cc10181ff109639a47418769031a09443b986d30a460f3c1f383e50682203c21f853707763a4a102c1850faa16ac36286bf07ae190c029805700a201542ea87c703ee1d14102883b21120f4417985030ec639e420b832b066e11844138e7d1cee0a44417838d09c2203a105c32b051908161e880a303c2008417941858faa16ac36286430d82061405c854b107e195442f418590a6081435f83d70c86014c02b81850f8e07dc3a2883b0a061d8c22d828d104d081635f86430c7e18ec043808d0116015c028805503d216cc354820b040a212c8018fb91ffa1da40c6877304a2148c36983e707ca0f3c1a0843f101e14dc1dd90008d831f542d586c50d7e0f5c360809707a11b0635f83d70baa020400b82f28bab214c35f805700a216cc42587690ee6148c1f383e5068e0d042168827101e175441f805700a216cc42587690ee6148c1f2853b0d811c6602980550ed9175632185d48d8b16ac42987d50b561afc28886c107ae190c36285b683ef014402a816503ee06243de46c580ae0154362885b0ede1c6422885ad0aaa1e162ca87da8eeb1094250839a8edf1b1442d805700a20f9c1f2842d0ede1dd42a7883e8eeb10bc3ba476f8ede209c19f87758b36203a3b7c4ef09da203c217883e8d8b194442f46c180a6015c2d9884b0ed21dcc2c98501107516ae3ea85ab0ca6215a2ecc6530cc220122eac4eb0a8d16ae35f85ab00ae01542ea87690f0a1f2c2d9884c8bab1afc2d5876f0cd6194c3e585b3109a154c2b387be8b57015c02880550baa16ac3ba87730c6e148c2ec81f48bab014402a86c10baa07d2360c05700a21b1429185d307c91afe02b80550d7e16cc2d8881910361f043608785103d1b0602880550eea18dc0fa82490f611afe360805100aa205c2da87c31096212435f81f504921ee235fc05700aa1afc228878510991eae06c8b8c8acf06342b346c18d821eac2da88190ed2154c3b7866b0ace06343d847ab8f8a1da42a9876f0cd6159c0c687aa8d83014c02b805100aa063c0fb86c10d7e19ac39f84510ace1da42f18503106d376627682529ba717e412947d59ba61f522ecc5d907c9375e32f87d49bab13841484dd38ca61f626e8c2310375373e0c58dcd838e213c6e5c7590d6d372600e8013034d371e0ba81b89b8b09ac16f4dc38172020a6e0c42902ba14ba6d5c34711d12b7e6d58adf1efd36fe28282e49843227c61285bb1851227e2df85bd1841097e05d825e911b05dc0d2455f8abe008a1e3c32507b20f1a434c5871ad11df6064877a8b97172c3be8881031a22323bec1890316227a2e5c86910ee063c43545c98b92028c2e5467f807201f21e1c39307be00ac0568405064619fc6b9870322360f0c392834b09aa10e233fc39307be00ac05684c9099a0d2c3be843881c3014c020848f029644846b94025864610141ef802b0e72009433f80e122360dca6dec0bb1af136de0258049012e36d600b83809adb15e46b64db38a1e04ea035c12b00d536c622f84769aef05bc6bb40a9815225826d7c05100ae) (q (ReplayFast.packedGroup 6 0x37e65ed8de18ca62f5a6edc449165d360e308880497ef0d145fb49c983162722667c1390a1218e42db86ba995b18d47ab4cab88be11846334c6b8896110c0524b518a1a0b92565ce95055e29ea474cc6b04f5157e0c78df911d1157631686090aba157a151c61b05452b1e19c8f7a8d070994310868294bb0a7c4f641398272378409c8dda854709941518d9a94b309941518d828f73417457447738eb241fc57444498c4e112209cc77302721ee43b981390caa197c68547738ee6426c3d89067159604e484c852914ba29646558ac716a2333c67b818f01c6146c76c4a5d8f62419c56585531592423c52e818f195a118485290c596aa42a63298b52a14b099415090a51b0532b66568cae94bb29743298a5aa14b18843138cae957b2dcc23d4773957a1dca830d0610da92af63d890671596154c55e8c811592117c06c90a50ca6296c5a9818f0c4209943568280a14b29745aa8dff031e0a841328c190fd216646794abd957a2942224c0e3089132b63298cac9597429484d87b120ce2b2a71ec18f1c79424e2778c129597197c32a8ac91596331c5b68ce70aa6189c289846104ca424a852c7b120ce197c32a8ac9192a2db441d8ce697eb0d1c1a28bf4a1472b146528b4d214331dc725c2650542380a635cd0f11d1112622484fe981733d447447718ee20f8255ecabd1686302c0c7826505421fa42cc8ccc98172af45a18c0b18d6063c15080d91c9537fe1a284d91bfd37c61e08df0822b007408a509f831e09941d0875715d101e603c8db29a5f0d14697509b8c1604e42868d5f213616da840c26505424202749c18d1d25427608281349a9f099406c8d4ea137143c85544bf897e1d7a6a7c4d51a9d426645580eb003a09cc754509387de1bea71ece3d13fd41fe0c3828aa08b154c2d44fbf82d60a0a529c63914a63aa2777c26505423aae0c78d4094e30aac5384dcf835a373a34ac6d70d2935962aa86250b7615f60d6857c88933aac24c4441888211226acc763189335942d34b8788f633d46ac483b84ca0a845c348058b6e19123b7c34501b20a843b7476787820d1c6d8883b0e5e0414243876705c51dbe0c7876e8f7711843dd44718c723aa4171801d08e11eee2898eef0f7511c601084710305134e67a856c8273134c6f08139190241fc40281050b36134c79c8ac90ee6423c624845f01b21d0c3968fbe900b04e479c84d30f62166c8348c81211e117c56480d9208a04d4321880504c609f436e85451f7f11e423d84d91f7e194c60b5045856a0a844ba4c49a11e41147fe86531891423e669908d8ca63342834c26b058241a22edc2490bb52e06132845f1701421613280d9067e2de2840c0d904f9134e09c8c811e72378c2cd865f0caa315c6738acb09a630b283fd0670f6134f622e8d3c97f313742668bf8980713642648c02a0fb025c298507b819a03aa839ceab057941ae20b83d0a0d31a1412c506784d6418e1608288a0c31cfc27f505f84d6082c0114e5d84ca3972827c653148139760c48e5ca09b118428986fa8fe30b8c3f882de9c070364701504598963ff4669504388420c02402c2e305be08e4402502f867e424a5ccc7430e5a03645cc500384ca0a5a269c45f0782134c19f842f08ee0f84800c4830e5d3ff622f9056900b20140f08367802a00841b34fbf98960cfc60c4f67a11212d204cc0991ecd39f66ef81fc9af7145c6bd420b80b6006c75441398a1a04e41a88363041609ac14581971cf904e6286820b04d60a3409c828b1f4b11a423590628417082c5644f7785be081c02e8dde9ed7016c02e8206822b04547544e7d827204d408a80228a7314e4821853f1f4914e629c85371f4137be7d190410a7a41126efc27104e6008a6eecdef07f9210616182528417082c4208ddd0416210432986551bbd210618785288417082c79c87730f6221046ee8f6b06ae113c73e865f19ce315c616830f078210bc6638513209d39f61ab830f1cf93dae6ee850d1eee166c2278e7d0cbe339c62b8cc7185a0f042898fbe9cfb312c6698b55195e0f041508c19099e33ec6258c19089e10c481786352099210630686390a1a191479c86530caa19446688cf918920f042b78b53108214347bb8cad0a36038c7b580ed01d6027c04980a1003a09cc73e4fbf885e413a7dcc18904f53dfe08290569ef7116c1484f7788ce138c1484f67813e057484d420b8a1a3ce4179833704153ce630685b11ca537c62308df09e6309ec36b87369ddf1d0c33886fa9db3068c79c4eab8ce21d0a096c161025937a628a8de8928f063c4a34ea985c60b7c11c81e09d2b0a8c15b89769d27063c4a24e8f8a36329a741c26501aa0a8484c812e9d03349c1414805900a078273ec0a503c20bec0fe4e79831226aa73bc30303f939a622f8d2c9ccf1174696c3451ab634b43af4e6588be11746514e61831e063449e48058ab6201272ec29f04f5394e31c90609ca30d1c3ce4dff9bfe1cbc23b4e4f9d8a3b642bc8ed0846302ec1184767839a1d9a725c4d91ab92de65bc847c9c8335dc70e4df79bee1d7a71ec18d12a5384e1a385649c230a04707c6db08ae213a705c2650c4a0e82704c26504f5381e687828295ff2bfc5e84e0396f21eaa700c60b1abd37fe22b8d589a9335246ac4dfd806e02126fdc29f0edd251e0c689468da7196c3694df99a1e) (ReplayFast.packedGroup 6 0x18bc3e285530ca2051c85a880f108319645b6480f831e186c52c865908c2331a3dcc63902721424105860f0c8a1ee42db8139100a13b426f880f14ce33845b38d1f1982063c310826505423cc4238480f89da203c420884d0ca60a845b5484d94ba2dba420c55309da137c42085910ca62dac662826508e211841f7484194de13fc5b7480f94aa3bbc5a547b98c7204e4284820b0c1e191415185b70f72201631c81390a12183c322854f0a920fb464f829108ce1af23dcc13909da1ef225ac4bb0df212d23b3c6150c362db239dc62f0b451af6284884d07e504de04a80930605026609c85090c721fc404c813687e714242a4435f86520e12151c20b0272142431c826b05122c6c09d85b707e60b7427586bc822b09ac14586850226045409c88f90c1e142431c86450b6e1cec6df82dd054611a41af853320be028c0bb8e768e7709ac144813909da0b1a151c2dd07da151a105c2a30416199631787c488e3146c238444983161ee431842a3841619643288b6d041618bc6f386590ca2112456d82a319cd1126105862f1bce196432881390a1218e458d85b719ce117c224849d18ed11262848cc7161e1122309c0e31eb9164e11983028547117c2a982a289ff099475544778f1a18c2238c4610cc904de23b813684bb0d1c5fb420b841609742f981390a1218e440284711bce1f1409c850909fe12762728d3088ef142432283f11aad11c62f982630272142431c86450f8a04e428485530c2616446028cab074a164c6d9813507e204145ab8d5684bb04e428486390d7616dc09c85090c721aec12e84e713910bbe56a8ad685b30fc43a5425d82721424135825d05de1cec6ff810505b222ac18c829b034611dc24e876708be29a42384767981a3a4c2afc0d91ab9127655b8ad714fa376c55f447798c628ec5548b2b031e038c31a8f3685df0bbc12ec1390a1209ac131849d0e7637fc08282d906320a6c23b825d0abe117c3b3880f149629b47338a0e901f117c6968653145d1d9e1318eaa8abf3a4c2a9827b11d21b6c1a284570ace266a12ec25d08be157c69686531535157e22f8c771572376c53f4477901e3aac23b449d827209ac2fd8263102e157c22f8767093a210450f8c710cae29b2420c45f031e302c1a28c710edf30b432b8bc28ecf13c4420455f8ece1e742af8e95143d157e3b7834501b2157a3b7cc130cae2f023b3c79d04b9127622f8553093a2ae454b8a7f0c4e34ba24ec6611a5a2a2212ec553156229e454a845d0c4e42cc6ad420b8416333c3e2820b199e097469c8c050ece194c62a425d84ba082c6678139022a142431c8c8f186a31d41e0849d085a1dbc5ff83411a920f823b7c4e5088a16dc1e88e050c89127661a8c8f18ea0f042848d570a9e14942728a8507a20d945ff83411f4e3d940778f0a887b0efc21e420b84ba310c3e2820b0272154c6f3849d088e13fe734845f1a5a3d5a251ca6b031e2b6224ec1390a12355c2a7851109ca04d4082849d14aa2b0c5a5876f1821127622f84ff0e861cb46d88345185e2c4c3418a98841724446f38e690c2204e428486391636082c24e844b08860fc409b8113144a31aa24ec45f027214246ab854f0a22127425184e514a6041427f87430e5a36c41a28f57985e194c6154e69980a33a2605cc0b1b61289617c881b903607f250fca251cd2287a6d5c139197f14242a74ca3858634ca621c13909ce142431c86bb1393153c1f88db288ef413c51e425d8272142412e8ccf197e11dc6608d1f19c2146c2248b6688ef34e409c850918861d9c1a38a551946117423b872f08ae27246d54c43988630ec58f8ddb8a36112269ccce90ece316265fc25d199e319c64b873b020a31d4655851b1bb532460c589ec84bb09746484c9f82260262648c7c50c26301464886531989324628d8de70ca604e4284844916d530163298ce4961f14446ab8549088e13d2309c1390a12332464b8ce908ba34b461784471aae14445b7844988ba427422445918c3e188459f425d827214242c88dff0e76041412e84710c26117c534ca69068a11dc394873f09fe146c3298cbe94d330147338b0e8c27318c66f8b2a88e314246ff8c9114d230a422f834508ee1cbc22b8d3913cd097609c8591193e1cec08285091bfe0974329847108be184a426c5330886153a39dc1390a1204d2309cd2d1ead11c62a98c6517fa187c28d846108e218a44268c8906e2125c2bd84850e7511c66328461165a182c23881050891097609c85091bfe082c82e845f04ba184c6968b15145e3dec8318a9a84bb04e43058471022634b412e8b151812419e7258a9aa0bb04e45208c69166211843138f7b155e0b048348319020a044c22482f90a2231ac6ab4f7b8aa6427a7abcc071622399e28d844899bf146c66cc4610891327e17785910272205c22f879d18e231dc32b8d2d178531de6968c2c98e319843298d2d17891e762848dfe8b2304e42848df90b22184c3148dff18ee303464f8ce318e2337c66c834506e215442df879d0eca15ea63bcc771eae194c6528e6718253d5e6508e67181d37fe2788d308b2304e46ff8ce30ca6337a12ec2c106320c7c17c859104ba355c76cc0970a6537fe63b8dff169232848318e4b158137fe3298ca52146117416082531bfe13c46094c7798e6194c63b4df99bf23a5632b866119cd))) (q (q (ReplayFast.packedGroup 6 0x21a203ac0750275093e1278d2a943b2c145da82e916c5284e5ae8be505d22eba501ca0316060bc45be4a0385da0bac57644a7960a0bb41758aee893f129c24f86089307260c5018a1505e228b24c1ca8914260ba450e44b1895612c485846bd8d7a260a580cb0105e22dea72fc093008507be72f81ef03d638ea72fce3503da3cd272bce57110a03644404e5781aa035c4fc484d88c213f2185c30b1099393646b8f0c87bb393478b83dd1c5939361ef83d91c553926202853f072210fa1b5c017070500ee01d836a87931c8c8ca83c89c8f144c5a64e0585c605540fe4dff91ee0364450427982ae09e25e5c0d901ae22a2575c2eb05da2baa4b4c2ed12d12e5e5988b9705d22f2a5cecb9d16820ba45e74def92ae39844c74c11817601325cfc0bb00952b7e2aa8b9e94b3186c52c44c788ba131c23c435d8b620d723fcc45f01ae11e202ec05f00b2017402d80691cf6391c1e081070ff11a9e56f8c1087fb016402d86a686bb142c1ae83fc99470d5c6514c4989d636fa27ec3c1189213f26edc1ef03da3b226eac4611c1536c602c805d04260164008805d003616cc0d3820e82d705ac0f94d918252395a605cd91181536ae88d8374991f1c2c6474da980ba016c3d24d819b3209fa13ac021003e09d23c4c50b06ba36a43c4419d8b660d8c0ce4d5d816e01fa6a4c65b0cb22d4a69cc2f5063d295e3288ada923b24745524947928e295c0c489cc9a5f43bc4db4c7f8bca09ea48ec18b13f106c610e81b0914f247406d8c7e869723f406c88a6805b00b41a542d584ce073c16a457d8c4a15f20e2c777038934b61e986d48e3b183c38e4ce1831a0a7c1328d40999f12840f14337866e0f5264fc26d04b12a6e285835d052128660ab8a9a852b06b4134829493e3142408d40818c86084a018c031010124ee50c89f1031a24ea529ca530656002a505c4611735093e64f8a0b02523dd2055c1f101564524366824e998314341464ca388ce375264fc12b14152dfe09581251c892c165f48b7f05e22c12647c14301621a3211dc23b03cd31de20c838698eb142c16e4c7198e204a40928e5e98e339340958f789817302c7144c6394f63872621c017008d30467178eb3024e3b0a606cead024e3af2605cebf024e3aba53dcea7024e3ada505ce5b024a39224f7c9ef14f6062450549ef831a062c4f74c098ca219644994c078306077a5fcc15505b609e25fbc17d22092fce04980a108a52f668c980d105892f060ad80ec8763141401a83b1017a153c2758048970b03bc07a8e22876314141d84919a182153a1d8c0352182011c1d8854e876f02f41db45398a7237ba45ac8b510ea06b448c423782fa08dc0da4b75a18e00cc5b9c09500852d9e314862b16af06ec04f80ec8e13107c19883888d371c241ba8007001a1a6a5a5cb4b17c2058446d4b4b82d2057c48f44bd846a45d425e46eb87221baa595c32b20852c4e0ac80ec961f03646c04b0b854603448c9831695f7036c5e84af5926e3d9a548cf770192008a225c44b15220a7c1588b0c95232a441528a80887702cc21d4ae7a16206e2382c58d0e092b861c4802103712b5e2088d7295ab10142498d7286e7102c1938372840b0324102434b86460e3c23a834a8987459c5b984c291d306344744ac3a03e15e480c47cb84ce0e82035c5070f95009e013806a84ab088412a4abf8a0e37fa1b0c5b506c11e262d88788805302ac0144a4f8c72293a012c03d00490fe613881fc87ef0fe432183f6956f13ac2a44aa9a15e425c8b3425780ea095a1fec05900be0ff2040c0b501010c2e185900f06223e8a197c363065d260e4c18bf283e7073c0f9446986a211a4146483f8c5a20fa360c6c11ff639d40f88fb69537057416f4a99952a3ffc74281ef1f812a5654a81eb03e239fa54ace6b03da3eea544c2ed05d62802541c035009129f67e48e8d03e2402a349d0051d0e07c47e1402b80561a4a52ac65114a929a6135828894cf055485c4a5d839e20623adc01d0eb5295615c82bf12c90bfe17f84ba949f008400e90b9149e0284529c3d5001528ee0498ed8944b10941c14111822204d244fc621113d260e5df82e916dd1af635e8a2492d30bac57049679306259c4b441c583120712517c26d04de008a197c351143d00e601c832e93070bb41788982944b2e141788b0a943f351c145826d0045272662583c119a5266e217839891f30bac1768ae6913f0bb414e9002909b4074805830d1f350c2e184830b1f21206e06c8ec28f7313545fc479d8f3a0a9c15d897e8f3b2c2c15589968ddb2dd41788afa8d7b0bb41758af48b23142435d45478c2a1642225c965113e2662221cb6d05d22ef21a7c63520490b661788a8285470be437642738a121912105c27309b2082a139cc69099e3002105c4c9181102661058099027214242608549193e153c221844b178e0a8c139881a85470be463542738be60b647294115992613246624099922204e408a820b0546328c26081390a1218e435d80990c0e09c41398bd905220d3c1f690830a8e327c2994099898204e4305809902261af2151c1150546328c09c42a38416203c3ce8138822b082c08a87b90546203e40b84d909922016603865318111ee610584c10272111c6d542a398862442105c1390a1218e4105860f0c8a16dc09c820b100a137c3dc82a30f82) (ReplayFast.packedGroup 6 0x1044714858f074635a20a8c0190012029c37480a5083a38b2044c0c91c2e052417380cb0182006400e80091c66054405386e9014a38b420c841b082e38a47188e2b0c9e13e404487150b5604360d98e1e81131ba4716841b1c62105c71584f901121a7c1e2810d0a3e058c70c41519c66032470b814902e2387401f805302b6076410c8691223e0f1488d8223091605447148379160a1a620a8c48b0192385c0a4801f0032002425984a91c6238bc32781510d7e13e47168e2b0e2611041e64223801203b210cc0cb01921054209840f1c6238a471580d30e11076600481d90c5a03b20ecc5771c66032470b814905ce05c470e803f019a032c0ad801f002600746928d230c12155c0d98e1f048605cc16782190d1207640f485a51c56088c19081a51c3624dc0c58e310c9e2eba111c0cb0192007c00c8009080210542048413060238c47168e290882034c361421980a6056c89889610826103c71490891c5506ce16f81e683030b2c0f3415b82b608640b8c01d0369056e10c80190012387410e8e210b9a38741118e1f043200740f3822b1c66108c71584291c62056c71682231c3e087471082291c4a030416582db1c2e13e408786a1008a0f1c3a38e2682b708ac7198009083a129209fcb7b021d03960728d251a4612c4718817f0302127c71785371c6605f470f8021002a056c1c187050716389c8448409085a38ac1ee813f0b4a0c941e4415b812e0dec02340e580420eac1c240e1828a2532007ce1d0b1206f2002c53d028a38a4202838b01c215dc2bc8e1d0776286c7178e1b001e00142df868681c314f40a285111c520c8c202838b0dd210b4004837522361c9434383bb1c5e1534247800f0b82193c07280e11c4a01544168e171c3e12dc16d90da80bf389c7148323080a010402f838b0dd20024210815b1c66386405d85cd230e464c1198e1d1c3e38942bc81431b5608920adc4210012053611a85cc827f1ba42168e2b07ba100c21c4063884e002411a85cd0022018a09ec57707761a92072c6e900821d1c70c8e27028a0e3488e408b817a012a017ce19015e04fc44491591c3500262908e2d0012100c71584071c6200bc714808b1c5e0ea4667408b8a4238b400484071c62056c3688e14801306cc70c80091c4a056470a808b0a4238b4374802f1c52039470e813d012603dc71783a907d22e7c70d8d771c4100260d98e19005e38a4050809302e2385400483a909520532004c15b001238c20b8c0e51c3a148471686e9045200bc7148003091605c45be408b8a4238b4374802f1c52039470e80a100ae014c0458e2b1c2e0cc40a9815502ae38547128e310006122c2488381075238ba374c0b11c3106ce2bb802f1c520eac0178e290142024c6218382805f00bc0d94377871a1ba2017c5211c5a10140178e1502a6385c029813d01ca387401f8e19016205647128229223e446c0ad8e310142027c1c583bb1c5e123c1bb86990aee34aa368c0f71c3114861dc81b38126012a0c1c18303cd05c60508093075205366da804681cb024c04f90fc805f386404980f700960eec71740098126027c0218015001206d470e40099c5e386407b8e1502a6385c04982290011003e2478ad70a420f14383400982ce389c02583ab077238a471680b101c100160178323080a0104392911b15aa35cc1ba8e150916123c2bb8e31037a056c70f805502e2003c06080e88007053401e82930006447c3689149001206ca001c003000a03924a6c40712990e8e1d18e2c96fb03dc7174aed95da4192542c3ab0b1a230c1c1488f8022017c0488e2b008e0ee471683ab048238a22e6c0bb014914ae0a1821f0cd1089602a8225223d129610e82231c42466470f4241976a090209fc13d028204fc70a8e17094a223a120c0b10082100c02b8b7d1c422fdc2958725223e050c0a28141027e38947188e151c2e03241208e49150a38ba120c05b0bae38cc2e6824096fb2df4718874711ae389c05d80b1080636f40218e2f00261bac392911b06e62b542458e1502b603a25bec74711ae02c4201853d08721c9488d8373091e36f4717452b88060c9c88d83750aee02c4020805717ee14ac71881450a7a19a4390868716fa175c04a80971a57173c719452ba2360dcc245852b028204fc70a88ab1c2d14ae5fb804100ae100c05886690e42446c29580b1080638bc37588d7191f0ecc541452b8806015c1dd91591c3622247148c8f0a6a35ac0258e270126025c1c6852b06e5222644485770b1a3902647c4030e4235ac71388d7071a10e25fbc219043608741108e1f1c3a2fdc7194bb5871a2c16713803516092df6202843902ce235a5bdc2cb060907ae0f581bf04a10cde2108336809b0c9c1928e291c4e0e7c026432180aa368a102c1bf1c36001c0ea8e2c800f15e420980b30bae45647178e191c920e44392911b06ea0ddc1908327000e123c7158e31084208141804b0587160122581c3d7060108160a0813f1c2a385c6d982048d6304fc70c4007800e08842eb80b3080a010434686b1079e10fc1eb83271c560c84821853b1c612bbe0ac80ed01ce12940098e2f072205b471641f7973e0eac71487471c4e02ec02a822b007e15e420983231c3207dc712804b07160ee41ba8c8f1c592bb600b816c86f315e4191841306f116163c391648b0316142c04a89873a)) (q (ReplayFast.packedGroup 6 0x6a40ec80a9036606641e08ce909c632920ccc50b035202a40d981990a0a079c6648cfd09c230bc217820503ee0f42102ccfd02c20edc7d541f7812e310c17941e7815214142718caf0cbe331a0d9cc5909c630f2054c1a90332142c28284c10152311462c8c4b02c22c843dd80e3020e03fc5c88aa10c6a29a2054c50503b206a405481b30782378c23084ef1832144c15e87430ce21bec58a41b3a12633a2054c1d90332141426081b30152079a0f5c26f01d503fe06a82a101fe1a545e841e7a1c2334a054c3c108c2079c289851d0a3233cc2aa83710c4602a42818105020e2ea45aa80e309361cdc2ba866f0b5a073417180df84c60e92054c62306e2155442388450e861d1433686710ce6121c24d85a70b5a037c1138395072e15fc19d8343086602a20f3c46114161d0c37286710ea2125c679842f02c215020d9c1d90332142c282838b0916130427b859503ce2724677834103d606cc1f041eb8aa61c6c3358d5483cf10bc0b081e719ae154c1a08399097e15920f3c3c10a261d3c15e41d98352066423f850b0a0a130467b8c5319c6347c27784e3185214a4661842f02c2144c23085410ea619c424b8d130b2a341c1a08fa88383063474041b3886233ea0d4c62f0a0a378a0ccc505123e197c49941818c860cbc3ef828a82e723e457e41718bd617d4838414d831a05341414163803a004c0d2415b869e41220a8c34711d105366878568829706346a041498292035c06c88a4829323ec06a8aaa827f04fc47980d5154504fe06b80d9113904f649880d515b1043e2239076821b327428b8ccc81cb055c85c40d38c1a361a066c5b508a503061e08771141502261a98c7480c716cc170405f83320a2a017c6390e39003e0aa8132801b02c437e400985b642e2003c58713c5001602388c306d5000e0018e33000a38a41d58869002e0122002c0031c6600147108bf722a638b43748e19001a38540a0803d080a03dc71783bb170a2a0c8ac8e271c360e34003911f223604f4060400780aa1ebc70f81bf001d000e0028e211c32003470a800316fa38a48a98e2d0112387410280068007454c71684090b7200147108bf70dd2003470a83ab00123874017805500ae014c70f8e2b1c2e078c130848b0aee000c3ae8e24805f0eac8a98e2d08120014710800d1c2a017c71886d1005e38ba02fd1531c5a1ba4204800d1c2a00f40028e2117ee38640a083ab0bae14f414783d700be0f34715405fa2a638b454188d68013454c716858d01ca06e2002ce19111e02ec0048e33000a012a004d1531c5a38640048063019a38a41208e2a800b1d1c71391531c5a38641d58e29000a0904718805f1c550336211814c801b003400480e6819300cc02440c1880a0e343554089877638641208e2b080a36f40258d6b0092030471080971c4e005c88d838d0e4a2c0c21d40079c52175c1108e190dd2022470e80070af2386c6b891490d9a095412885d503d60c1c18881e91c4a387c0d48e2305ae18d414582c881130eec04486cd22360306202804b1ad6012404a8e27002a0e3419181b70aee0dd2044ce1904aa0c1c18886c71c4501161948a88801b003470a80131c3203dc8458e2e801b004c5b980451c560034026c01f07a901160228e33081e0064004800d014a029c0448e2502e2387401f80c91c2e014c065815b0182013471480cd01a60c1471882cb0296439c08740cd808a38cc20780190012003405280a7011238940b88e1d0192385c0ad80c1019a14cc718404d808a38cc0b88e1d0af2013400c8009001a029405380891c4a05c470e80c91c2e056c060840b019a38c43588aef0d35033601f8053027d013600680cd0196007c6928d23009a38a41d59086809b0064004800d02e238740228e33040a17347104045819603340068d251a4616042e7400d811238940b88e1d007e032470b805302b6006404b8401021a00340a480451c52013471981c10852108c7168e311c56052c27c8bb5141a1a4439083c50a7610fc329851e809b387c10281f71c4101160b88e1d021a003470f8401012e00fc0648e1700a6056c212841f084e38c47158e33029613e43468045009a0f2a0a4c10d001a387c0648e17029238a4212841f084e38c47158e3309f216944e2414982e23874086800d1c3e10040448e25007e032470b805302b6030400481491c6610a42118e311c5604fe0a586910d3e04fa0a4c1730802032470b815b002635b42bc86b306421c2c0a581491c620c9c2108e2a821b1ba47168e19015e1cc4710400d8192385c358840102e2387401f80c91c2e014c0ad80130d221a2c88f869f0f5a446c0868e3302a2107c7148579029200341918d6d1c4e08143a38e208293100404b814882a3032470b805302b610040b88e1d007e1a4434f810d1c66447c88d80970182004c00e8e2b03ce0b2c0878e31084a38a42bc832702930dd41c58046821b030400e8429084638c47158181021d02260648e170196030400e82e70112052434f81510852108c7188e2b021e0b3c0864151811203340658d251a4616042e78088829302240a880c91c2e05240b88e1d007e014c06680cb02b6007c6928d230d22058c71881b3080a100c7148e2b0966163c38441b38112032470b814900a6056c0b88e1d007e054434880190012100405280bd1c59058e6928d23080e) (ReplayFast.packedGroup 6 0x54024432384d20c8a382ce611bde062c4f946eb886e28c230cc5fb1089066606b80d911290446075811101d905a646c81691235017e6a3819900c6181402f433390b2057c6f68bdc814b0ccc148401980320292258c557096110fe2878704816702cc21f44298c3210a21fec0b10dd508361fe820c91d30a845f648db8c7a04ea11cc2d70471042631d821702120852424c2a317b102ae10e80aa856f18e44244155856e0702004c1550011235e6d48b0a804b02b4012452b815e14aa006c14500191bae20286ea91a73dac54841999a7e066242cc8d302d2245a270c62d06fa119c27084b48553196415446a186b2148a1bfc01f06fe21621acc35905cb414c624407589d601d2106c6a11f4a330203ac2c5073100e6275850d05ca36fc336874b0bfe00e458d80750419233e15782bf12f90de6157837888d703ac2358dbe855b136c59642a9855226541568b08919b331c2308ce6918f134426d8c64918716f4681482f84ca2bca361cf9d1f32396c7ca8f970d863ca22d5c35905b9045e6f485aa814b007c0098e7d1eee076c08b80a4894f129c50e47df98c62dfc6c88f728a2b185c3ef410d821a145441748ad88be2e6a447c4db190d0ae615c82af12a9222600f885988da12d2422c60704de12d23ffc31b02ba056425b47e9813612da3f1c26d05151f7e30c861b16711ee606d8b788f5f0d0c5de4039997e00e43a547ad8cb62d523cac65717c51e0601b813a8ef318bc6f3410b8632042c2a442358cb208d23bbc8ab0d4d12c62ac84b08b5716ac6654771812641f23acc6430a9d0c9626883248eaf41542a747538ca6340a3a8c65911751576236855c8e9f117c55e91668e73141439c449f89be127a39cc4df0a9107ce0c581f28e6f195460b47078a0e1c1a28cc9271ead0e665e3839907e5079e28c8af90a32079c5b845198a320ba44b48b148e6309943f440ff82c2133407f471ba2ce1184083906088a31d5c22890448e2b190c10b47138e260f6c1ec8e888e27408c1ef8e8a8e17046c0b187968e1319bc3b247078b6a2c6a382c397013111de72884768dfb16d435d46fb9a1e2d12374c0d91c0d1b463fc80d70ffd07ce57481f30ec11b360838069025d09765ff825d18391b1e2d890768d87125425246bf8b621ace2838b1a8d6340a47f5857920651aae132827e88e3181c23846a58d2a0a2a350c28b0c0e3302172c28b0c0e0b92206c5b108191a6634c828a82af136c06b81568d3f01a40fc469b8992424234cc6071b7d1a56303828c8d2312547a1468d8eb21b5c63f85668d17181c14446898c52094a21dc6590cb6274211cc2390875131e28682dc8253035c2634125824a04a40938ec0824b000c0928e628c6f2434481851b123d07ce31b81f28d0f04cc09c90b88cff1944615467394da091c5f8443394761532201c247049a29aa1dfc619086501be20183db08720efc037466d89d619ae28282dc8c9f414c146461585e22e0a309d00f092640322f9c0ef1f5917ae0778ef48bab34343298d088b9b40e481e8e91094a41022e0c5bb13cd16e6328865918ad088e69a82231c7e0f7c7b445ada012124c7a4458d93d225441258996887f10242eb843e8847108c180400587562a142c68021000a02540db44a586ee1d5439c449b894a126c46645698aa206342b445ab9d1e33ba258c4b11e29106620c8965031606344ff45a981c6226a2d2c6531179163e49a8653126116263478cc48b0333143298cc88a83376c001453b9eb603bc7cc453794ce04ca210c0550436447a19dc18f0fd10cd619d833487f71ddc0e54157868e37dc709404d82ae108402690ba87eb0fec33f83f48563063470782b11b1914861aa85a08a3f454c1ff410389ba040a28ec329144914664b48b8889ef3f2480581bf1fd512fe5e588ff01aa2aba258ca251b2d12963f1849b8936236c17888ac893f119c401449d9d2a2f6a1a5c34b01ae0354556449b85d60ba4460414b84ce052a247c39d05c111fe77b8f9301de3d52238c5fb097511065018a12887717ec2f986010c0e060a219c61b0c2a2d02214c5470c4e2dba054c50d0151109e204843a8133158c04c43a38a0a0e8a0b8c50702e10dde2028376884b123c56b441f89c21e521fcc5071acd054e0a990da804b0e34012417d82fa0fe220ec61f08e1106613b8e3c882f141c24e44138346069c0bb8080881f141c2a7440d86aa0fd2101c3b90766080a200c23d03750f8609c85b51ca50a563128294879705940fc43c9813612ea1e2c2630f010e961348b8e874713b417243998a12216418c43978b6a357a1cac5510af90de6268861286eb1b84394434f8c1e20521a1cce7020e24ca19dc33b1a2a170c68d433b8b7a16fc68843359a3234842dd8d1e815706fc055432f8312062c566432589b631a20f7c7b918062fec2678c5c80c301840f78e38864706b4071829881ff038c07f4321837608f40fe4311831a0b467078282859f09642fd82528593154470942558c9209fa128c36f0975090e286813a84832fd45fe8341186508d632889ea84571964114c65313d9089e3178de2844b035406c88ce844734d47b2406180c207bc79981f11e89086615d82ab15f1081619a838083ef37fc06b80d5154d079e17482f11789076620688c683670d1c5c341a98b522d1c16841998ef2066c03140a98a16))))) (q (q (q (ReplayFast.packedGroup 6 0x19243c88bb88797194449943b581b62af457d437980be1f021bac65110810d6e05d821686a30f2c36d43258c36358c72e4297844e017c282829109d6328c31782c508d60de2148cb9f00be243c3178287858a0c7a0aec15d0a65098e2d9821682532f4413e8b8b1659027e0b981e706e2129a02fc09f0252017a0abcaad121d033e424831a81530fcc1da8d56813f1e5c09480a9121e033c1708643013e0a2a067c6050515027e1378135019e299c04f8a2a82532d7c4878aad06b60d3450f40a98f2e2d7c31780a9121e2ab42cb85210bfa1afc6f140a98ca20abc09486590ca202a462b82630ca20a1c4608b3102ae136c2ee8476850f186c136c6511bce136c35042638ca22d744928c870c36223c318878d0e561fe466b40a9815204a44888aad09c21672094c9110cb219445b680a9025208d459f8aad0fc606e432c86511bce378c68b893309ca136c06b81ad1dcd04a620f8aac81530a2c131826f025202a41368287145e0c9407586530a8e0d441ba8297142225fc58f829103160d1c2694297852e242c52689bb0a2a062c06b84d316090a5e14b87291a761a6c47642978dc22bf414b437591fa30d451f89b113ce062c0348dad1c690d466428cb71246231c1ba8d3a864b194c3268588852322fc597426d82520a44054828b04de09b40758403155a079432981150776140a148c12905161a5420140a982520a2c13780a901d61af45858b7c815304a44f680a91992325c5b7893501ea0aac06b8d3b09920bda054c28b0c0a181c1a8829101520a32094c129050e0c92350c659192a11dc2dc432590ae0c92157c2bf055e2602143c28b12222ab4303826d0d42378a094c28b121e2ab42cb869502520a1a34ac60504de09b45568d4305c2190c34a43258ca20efc1928de70cb216e423b88ba88070bf4163825b08051af649a8c5914de03d45bd8b7e8807100c35e879d20092dfe0348e3496fb2efc49a8ce901ea2dec0838f2496f734346488a6e8b1b13446634403880616322c1c5831b2d14862d885209617021404180131615084e8d982f504252de68a9854e9457024c5d1440388062fbc2018a2a88a31144574470b84d60b8c702870a96ef08dc7a143ef8c4e0fba01cc03915592bae1348aea878b117c1e24b7180760a2a384c3c10e1128ae1248a2a8a2b14546334929925223c423088f2967f165c55649b583be26d43f148bf967e34ec45f4b1b8aa615544ea47099a8a1c246b24a158cb226ba496c1b91b8e327a494c45f08ba2402489c7290dc20a623c5c65916590fbe1f7904c82530a6c09445218a420b8228ac3471875140e58d8bba88ff09341248a148647035c3f841298252196408a41298a2a18c43c6878b0e561b943708659064604a423f87f9125a0f04475447f991a0f0461943238a2a04a41918c650ff22422191c46108fe140c083887d117a0c8c4944129994231cc094891289c3351c2704b5b8aa60e825a3c6611a152c6e5358afd1a36073c7a34b059cca11ea34dc3470d350976582825c95df2bbc62a48e3886e10c44714b1598e230340014b0b81260462580c5411d8d11fe5ca847f08f12bae26d845f1b350ba61748aeb16012b1e17582ed15e51fc61a38d291c2505660ff87f102b20b7a463cbad16b60e9465b48458bf60df4422430383fa38141814115918e0452465c0a3036d11fe46580d7172903d666480e316dd03c623f80f101f203d474f40f19d7603c4795436389da374c1d1435186c60d4247ccdf311f240dc1c8903491f30e3c1c9903a85d32ea45f082e916a9173e04a80970b9d05ce5ce817305e223e45bb410d821a2b1a582cb05161632123cac6530f292b965cb86ed8dda0bac1768ae496170cfc1a28c4c960b0d041a28c348ffb1f240e787fc95af2b5c6454b038cc2195c6164afd96d6038c6624af9961a194c5844af58ada213c1a38c4e8f531ea466b458999262dac2c48930918716ec4614aef868e324a56bc65518f5044e0898acc95ab19545a94acd85f63712086c10d19ba144c65e4ac7821a33ca556c0c900961e5c04a809301762e82542c60101920a2a0c1c183041d294e31e863b0016294c542452f82ba45542974aab8cbe25d2553c65910f9106e2a78549017e106c2294a31819e04ca41fd089096a007c57a45278a9e153429389f08abb20fc2ae802287bb0f747268f0a88d3060423442918522190c17045378a6e0c6a467ca311629215e32c88ce8ba3215c2e84a919fea3fcc1c68ff69513005c1c24229846a08a44f44a8587fe0f421bcc6590ca22db41bc8cc69497162c1024a318ca62c42517c29b050d288e329865f1831267e4ce8653133d215e6108856943b106c2a44a1b8ca63162509ccc519ca146c6904a0d81920a1a38fc5b10e3d282e145860705a5280e32f8b5493cf319c0718b2e934b25bc07189a49393194c5ae491f81ae0d146fb8d5a90af215c61647fb9236194c48f472784a617ec14445d18ff630a217bc7330ba20402119c31f06320bdc11987268ee7178c23d43c58c621e342a983c50ee51a962aa85c30af911a623486a506c6287a4cbd0bf0e8e085a2b2c5530aca2b1c1d043598cda0d640c9869892d3066c1ab805e92a32f0c3298bc4929b0634704415f82be05a249bc2471495249e1248a2291ff30c421a8c7891f742fc09d435186a228ba46cc1b910b3) (q (ReplayFast.packedGroup 6 0x218427488918096012440fc0932359057e40f815e8f53012c02480930026039c0b4c16901de03dc78441699d3e03ec7b0415f82d205840af8bde8b1728e473c8aa4822f1ea408b8cb8840b0e0c2c5908709560812106c35704191e663068798911f35946968bd0911703ec76647a9822e1ea2430c0eb01da004c72f432d8c220cb45b8485590aa09341248a2090ab28f41238bc8908321047a78f511c760f0c7a6484d9fb2404c0df8ff8908303dc420484b899213344d446138c263d2a424c653137921067c78e591f160f0c7c64181950a03240c0482f9836194c60f41818ba22ab416386350192060240fc653169520563be89431316092c4dc477d8efa249c5e641818f2e2ab416381810c521844145860704de20548d9804b1506025404980bb1416060c08c81ef136a1a9c54c88910cbe222a40ac04b22a610ca3c5c9670e1f266433089ea860708dc181823d01a102fe12d870f017e1e2a407c0a322e91ff655687ad960625420c0c181002201220c0c1810b3d1e2e05180cc8c0b08dc6e8820e8ba346cc02587970516024c518435b92ea038c4db41e7a3660d6c025418195062ab41638635019206020f2d05305a506060c09153155a1e2c12d879705fa0a2c3f1860503ca0b8432181e70a9e07bc8d98db71532260c47c41e78b920bf42e881e7101e411a3ccc5b120b11e468d9813a8303060416e478b8f32066c30280628efb093449b4779870e0e1404b8c428dd71bac217843114b51bae3758a328b1f30242c747678ffa2152359c6b3048e42b2359c94904962762291c6b31bc506760ca819d0a451afe35f89e88e632c54605838d024b04947be812515e23ac2395cb150d4e0e3c605470b9e0e3c0c00184a51e09033e067834a8ab7237c471891a832b16cc2ad819505c10676301819d20a50dd628283748e0f194c4ed43f594760fd2382ca1b18a91b9632f88748da716fc6834131a12e04c235fc2b515b11af64f586a98cae2652350c9af0d37194c4d943cb8c9a0f2a34cc24d048e27f2281c6990a06253a34cc18b031e258a34accf50f550ace15982bb056a2a2a159c95f05662632333c65f0caa27aa332c87d0cb7194c43f4541800615040f88ee88c9b197c32989d28c37194c64545e19592177e06c8c808b57195443a45a389b236121fad11707e914562b1870489ff212c17744db897e135e3298148879705444f542e5817a0ffa136c66705c901ee4878857009e163403d8227007209b203dc62f0b1a013c1e58de300f6236c38343cb809e163455682270072105c1df862f07961f12268c5f5103d0f1603d874a86a700846d242e5a13a4592156c6a90275047e3be8134809f1944157890f023e19441568aad009e186c3d68417077d013e3178de3023e13442da82ad155a184432885070e0e013c32c83c506a60b921e2c5530b6a18442838d5f078a2ef464a8aeb19cd013e497804f20dd134611382ad155a047c332844909ae0f2a224c4470a0e13ac2a743cb8c5e379c85b823509b611221e2cb31169a136c1e242ad8ca2199415683cb0cb6352467089d287971b4c156c11f055a142c3078651079616d440a83970a2a061431788a9150e2b1408382c51afd0f2e3e086650ca219645b684ff14d90ab633287c10b460ab467084d114290ab63c583cb0cb20ab22d1c7c10cca168c6708aa68b47196445e404f8c8a013c0838ce289a3136c1e542e5a0b6148a08fc563023d054632a89d0823f089c2dc890f0ca20abc2c68aad02a209b428284eb0b56047c0c9886105c9047e13685050b1a2ab40a884eb0b56194432c8dfd02c6223449990b700d21c2c3d7811f1caa13444778cc68b1b194428a87c08b13099c41745158cb218bc11a8b6d19c21f12270c51b109911ee1a3847a872b16fc1ca41518c5e244442b815088ef194432c858c8853141455b42b9853e25320aac48b0851038631e85290a9e111c835800b088a0572058c0b101c104fe091813e82a3089c0aa8151025211dc13b84e082a319440a8865913d5054615c84770c5e16e46f387c50a2a05420aac4770ca20ae411a862f0cb21f14499855301aa0552270c62f09c111de11387c1155a11dc15c826d8c5e19643b3826c8a430cfc4cd45158bc209b215cc1290ea1020e6e182b90105140e0c689fc89c301d42d144d78cb21d9a23bc4eb0d3110ee45480691541107e0c687308547135c6f340cf8cb20522056c2a3019d01be056806e86f328742a7437589d61d5a192ca4f02690ae6282854b0a9e137c51d42978c5e19643de8de702920a5a12bc65312c904a602f8a5506ea04a412b843a82530ae4094805f0982243c45183988573196409482b90c3618c43c686510dca142468e8ce718ae23bc09a88cd1efd0ae6094861b0c621e3437285090cb218bc3bc86510f8a16e415c8ce684af089c094890f04ae017c3178075058a0afe5cf831e84af04a448782bf0b66183412b832504e6089a192c5fd02ce018a15fc2bf121e017c3178233858a08ca15fc12906f204e415f84c107e6144485b8e5d0daa1cfc328865918ae325468e88ad19cd0afe1bc8325216d0ae684e8ffc825304a402f82b9057e04a2201c1ad19150f2e06d82978bbe2e943184129852e017c32c83cb165a29fc45e80db0ece0ab4318878d0dae1cac09443cb852e1de402f865914ae19641e5861b15f6) (ReplayFast.packedGroup 6 0x19f4036400d8002025c6dc8dbb09420e9c525836c8003000405e8fe91fda14f47c240019fda00047f280b51cde3e140288041017a3fa42038027014e025c014800d0e4200f2014c035017a3fa4203802701763f7c10f821b1fc23f7403787250e46446c8ca867d00523f9c19383db06e6076424a8f811e760b6c0a94029817a3fa40538095012200a47d981770ed608ec0f482db008a01c2048c3d707be108c1958fe280df009c05e8fe9014e025c01ec43907ae0f6c1e88fe6806b3fbc01a8051008202f47f480270442175c0588f84800301bc0008681079e00f401ac0bb1fbd00067f68001006a3f9c19880bb1fbe3e141108fef06c2108a022c1271f0100d605e8fe9080e011439191950cfa00d47ef80b71cde3e141ed806c806b02f47f4821f0442086c7f08fef1fba02d47378035078e00ac27c812317f23e02022c027017a3fa4053843907b60f647378fe3016e3f7c110804480030004037c0b51cdd00f601380bd1fd202cc7f785870b9d000605e8fe91fda101c01380a700a2000479d803d029e0242000c0011f0901160228fee806b01147f1400180a202f47f48fed080e009c04a803509160984006800101763f7c0f18fe700de07a40f881ed1f661dac7ee41e38756078a130c027017a3fa4053872108720f7c1ed8fe31fce0e7c0f140359fda051402880bd1fd2101c01380a7006a0246334872104c210e201ac027017a0eac404880d09521532013c0bd1fd2025c6dc8dbb0716009c7f5839307223f8c7f280bb016a0ca40228fdf1cde3e141c08fef0bae14fc11080911fda00d40a29087051e12bc01e8f3a812302f47f480271fd60e447f283931fc60e2c7c2873d01ee3cea01ac0bd1fd2009c7f583931fc600d41c88fe5065202446ef8f850a7e02ec2a68409063a0ba47f0428f817a3fa42038051014e0a3c130c3d707b60f347f3402786d20e2c05e8fe9012e009c02280070b0e12a425082611e763fb405d80b50e2636bc01e8fdf1cde3e141b3867b001a086c2e28fdc804f0da41c580971fde0ffc7f6843d1fc60e6c2548f3b007a053c0134409812602540488ddf0609009e05e8fe90812029c05d80b51fbe39bc7c2822100a22614013443d87fe3fb405e8fe90812029c05d80b51fbe39bc7c285d707be0d9c29e843c87ff02f47f4840906d20e2c053809701261dd466784a11fc63f9c1c0805707b2007c05d80b51aea3e147ef8e6f1e760d9c110803d028226121b4c38b017a3fa47f2838d15063f8a013c03506ce0f6c7f3832b004e3b721b3c02922b23eca013c367004e15cc7d9436786d20d861eb806d80da3b720b5c16b228908562c68aca840316645564195832a166c1b3408f90e203544ad40778c7a16cc03b808f0ae608041ff408f8c0217f42fa85ff0b660c941aa899680ef17f41b088830b6601dc10a88c50e8e023a03bc63d0b6615cc1ff85fd06c201dc02143ff83aa0ffa098c0d511d205840984351849239740c483508ba3041c89e456b8ad617362a2877284ab1d84132829f04a9150668a86531a3114e655682c11a6d14564b282a113010c9630682e10c761822156c781055a0c940d342ad855a068a256c5cf009506660cc889501ae2a4a0ccc19901aa237224bc4cf092d10ee2a08b00875f005c31c90bf008e025c05e90c914a50ea61d48aad075e29c44ac43af856a0a844b543a9960608644c34295985a0a5433f43638d9e459a163c50521550a565818bc3155a2a5c0e28c1b1622309c670899c84bf118428d8710838b097c0e28a9684bf30b414a825f0e6d0a561508b1084bf0a545fe825f1a6620146168b1104ca038c58786e3171e227c173831917850a561b1825f838a2a5c588825f100a0a5436d84850b2a308c588899d185a1a94613429591d24204470830f17f9097e58880e30b2a308c6168621038a2a5c132829b04be0a640d6899c84bf16546118c2d162218840e28a9704ca19e46138555075e118460741c5955a1dba0cdc19b00bd06c612481ad038a39720d4c2f1052905be17881a882d31acc5f1898f0492289a090c43b13fd03f67fa84911e7d03e607c8121058e0c6c07c8121058a0b1c55691b301760bd411880430516004c07e816904be05bc0ff88610df22b8c30c884515da153429c88b481fb03e409082c5058e0eec55640f9836203f407c83a91e110aa6154879c875312b41d48d6b076e46cc0788f0300063c1c78281ff10c22b8c245802b0eaa0dda256c04b0092207c07841b1a3663a1c2e683b71ad6406c80b80f10776012c02480c9012602ec00986930a29048609081b1095a173680e80fb1ded12b609084ac8a2b03a46ba848b094a40620d8c121036212b645180f0836303f407c8f0882df3fc407d8ede815705bc05581bf0361048631a812086eb03242e8432d8a2a37bc5468189144d048609091b304bf05a40ff8132824346cc090825f05ea00cc064804309e22afc04880950126025c05e837514a6153418d82c3050a05a45e080e7091618ac2cd84b3065a058c0f4870b01f6173212fc63502421ea40b491530a5a12b42a6422f8c86085410b822f04bd12b61d586330c1646cc43086f9111212b400e80130196010c469828b012a02ec0c1888a824346cc0af81210c6a05a40ff86f915c6454c29c87fa8243004c090488ba36605a40ff8ae30b36172c4458fca9147))) (q (q (ReplayFast.packedGroup 6 0x194c65e8b631c96322a1fdc72707f50ff6124869e87f71a241fd43db997a194c65d43d9868e134c23d408f811e094c2fd82890d120f6c0fb83fd04a617ec14483d887ff24ac06d8c8a87fb0f6c04782530bf60a2434481f70732036456b43fb95a6194c56843db84a617e4047868907460f6c1f8ccf30cbe345a1edc2530bf2023c34483a30197194c32a8cf0814f032c55d408f87b6094c2fd828907e2048c1fd80a7011d0fee1fe80a787f60aac05343fd84a617e41d183ca87f7029c12985f90d120fec1d18067000206b41e543df835a0f7a1fdc3f102460f6c05382530bf60a243448067000206b404743f18d12019c1f883fb07b6029c12985f90d120ff400081ad10e20e8c32a88b487fb0f6c05382530bf60a242fc83fd074616ac02280a687fb226414f887087f70f6c12985f907322d4464043f187b6029c12985fb051217e41fd8b5113660fc455743fb814e094c2fd82890d1222a41f7887e87e31a241f7c1ad053e0f7e033800087b7029c12983db07be03641f784c901c601141558b671eb90fbe1cc82530bf60a2406b886a87bf03641ed839904a617ec1448af701ae226a1edc2530bf60a2406c8ac883c726e43578cb4814f0f6c1f780a703c6036c2d241e387be078c1ed43ef87be0f6c1cc8c7d01b2029a1efc2530bf20e8c1ed86552151029e12985fb0512029c1edc2530bf60a2454085f916da0f6c46080db16620e8c50143db84a617ec1448a810bf22d4406c8b3087b30e6456442eb85d62bca1e7c6590e8103860708548879b062452343c78a2624521d8c7bb047613ec1f742bb85560aec58443a796b22d145b0439f9dce03bc7a1839d83fe1c5a1cdc93f049626221c0c8411f2217ac7a941a1991e1e4a00dc27f0bce1fc2008c01b0022068215cc55105720634693414d831a0a0c0a685cd0db90dde03b871e86e713646404369811e035c06c886a86cf26044b6897312f223244bd85c309c10d860a889a286b3142406941518ca6037e4f580df02a106c614f81b08697371c302419d86ae0672102c6170409042e085831e8663137429043178766265a03ac03900e90a9e26c891e81bf037c35e412da2a632fa06fc1d302de037a093c0d50259037e4be887d054e0c5c4b180df155a0b0409389ae862f26e447486dd0a8a34ec4d784ed05930ec433542a791de0a9c29c89af0292258c5e886db0dba115c2a289c7214e13644cf85990b362afc4ef89d9059226820b7d1b30e95037e29c82c113721174264862713d6271c20e857502de037c144416f83a6177418b89b901c6146c32b816f132a258c556820113be15442cd89d8862f074c18b82a7854e0a844ca853912c50c5e0e9865513a234cc18b887d0a12139c5bc431783a61b7457d896305821aa20e9c23513d107465cf831a80cf3744200831680cb0f040838aa90b0a459c0a186db0daa1b74243873f2282122482b85010eda04bc2f1846308ca07440e9806700ca169c20a8b06865719cc4f543298492092c4cc4327976600a42e0431d901e1bca172d0bf00962a0c172430b849206241fd8fb88613166c60a42d9831a15b4687827e808b06b402242af9dfa18d478d42a999020d142d142a5831a09340e5868d0d6d0a3e1a0818d1b3e0ae2134c6fb0571013e1a5804f11e909861aa86c684b313ac2778de2847741cc82642218a0e0e5a10dcb130635081e03b80d2840b18743118cc883db0bec18d4037806e1e5a0f3c9ef12aa24e40c7897683b710644ed8a6103122b3a015c02b03b60aac4f641e38ca62cb20edc2af16dd076654082b50a29070e590843516d905f658682bb130105be69e87aa82a713ac1ac414f88d6390a093c68b1891033606b80d514e9032e3298ab8801b02e4006402b8ca600aa05bc1db05f2081a059c0d501b222dc2638b26816319845b6409196da2d8c2dd8b6880e30aa40388137080243dc2cc88ae80e30a6c1548071059e0a6c1548091089602c412986290bda411c014c029176502c6048878b02fa0a6c1548689037101c6154829b00e10246154829b01221a246e8409185361a2414d840101220c2c57c40a78ca629fa048c0910386100480781b902fe2dd414d82a5053e09640be82d9089502465ba82371f8217b47ed80910372100400a8fcb02da0c247ea85d713ca2c245f88a8f05e203445c1409185361a22038c6891b8d01be06481e680db24b4000404585560002016c5550b8600b201ec39d06bd00d6125824912ad00b60e7826902dd00ae5b582ab13d100a62df85bd13b9009e4d98403166100361f880cd0fd9001e2cc870c80033e1476e80fb1fd60eec0258f850002024c0038f3b01de3b72003c0cb01cd000605a8e6f1f0a00040958edc800302d473780bd1fd200b47f183df00523f940068feb1f0a02ec7ef8001004e00ac34083cf084e3fbc07b83ab000e12cc79d402d80523f9400080971b7236ec194839f040900a605a8e6f001a3fac00080bd1fd200b47f1802907ae0f6c5958fe6805302f47f48f85016a39bc0068feb00520ff2016cf85016a39bc05e8fe907be0ff439286ff005a3b72006c001001a3f9405a8e6f1ad63f8c05e8fe907be02ec7ef8027006a3fbc21387230cfa0d9a01ac041017a3fa420283df006a3f8401380a71b8228ec29a848b08721c041bb40359f0a02ec7ef80510a5619ec1b340298e46) (ReplayFast.packedGroup 6 0x2e40d88805173e2a0c85f804b01921de4430808b012a06ec1c081c7035a06fc59a84dd1da9071e7728ee707263b820d8c805001a018c16081c70362226a0e3c0b9001a018c14d81c7116606b41328d81031a06244828251110d071e40281b1950642fc02580490ef2022c04980130e6227c45bc40b9900a003403182c10536241c55a8b3911d2035436e86770172047c654850501c9047e0b0810281cb2a0c16e40b9956a241c06a880518c213645c08c9c801f06341a3827f0db61b7422b856a801b003c00680b90b32047a05cc5990172004c02440b98b2a166403181b1062a02e40728139217e14da072c59900e502e603183150582182c28483f3197e1494156813501ca114c3ae8e010172083c2db41b1863616645cf4091a2be07b2006c00d001e0244031829b0362071c18781d1052a2d846448c4f09b242120e8c00d001e071c18781b10122080c32f81d0840714240e388fa83a3018c2cf829b188e0c242278c81086203641b982ae838f06c4048859b0f1e071c3a980630f1e0a6c0c681d116522c6406c834703c70f642f382d883a31e3c30d80630536036413282d9068e194c62841c796c23404644818d01b2095457a41b18a1e1e420aec06305822b22007c00f001a16641ed400f801e047e28788fa816706341e6400f801e14241f983790836057418d400f80e642fc0e88049001e004c343407391f6006e321806e801b15dc00d859f001a006c128400d825a01cc2ff801b00c615dc2cf8d9d001a2014048829b089e047c5048a450dd606b426e80b2823f06241018b3d0cbe2cd2039c01b001a018c048829b16a2047c03983af01b206c4591411f96a220142bb860b141228d40d684d901b2032c773863315cd01ce0c482830db61ae40e381cb035a092459e400d803615dc2cf826900e600346ce850f023d00362bb81e3001a018c30585770c56078c2cf82c1073a12c425d84b90c12289409c827480e7006c134857708da0a642cf85ff1b3a11bc039800d87e614940064073a3661a1a006c509197e1aec3a5845300e6003214cc0a122be0e0c3ff42698aee167c128c5b300dd078e2ff863d023d02ce7fb840103a1006e048806305820a6c05986330b36078c3c782690036283c51e8a5f035a03642a885030d56037436a401b8122166c03180b30536078c3c782690c16006c84a40dd84ca189437083d31c160a642bf845b01ba094200dc551031a159c20f8761140e192406c91450036280421f8a0484d3018c14d818904d20adc14180d9025a320215bc6db08ae2d140d889c884d306242bb8269165a1ba41d342698312080e0d68d991cb9078e0f18203167a09a465a42038362194c5a041e39412107c5234081862a04ec099875d010102ce0f1857700c646cc1a581e901220a6c2cd878f191e0ee41d58203197e0adc059841f05fd02ce64791b301662c9c47f81ad1dca3fdc07d8f8681670fac0d68b17169e02cc26a8435055d0fae06c83df9dca000c77184a51dc10ade0f482b719062d6467681ad09aa3fcc7fb8e73094a3fd215bc2b7031a2cb41d8c1ad1b990ade0c68551056e2c7406c884f1a1e006a15bc1ad04ca063406c8d8083c7018c14d80910b360adc3298b3d196a078c13281ad031a116c6c083af81b22d4463242b7856e2d0217fc65f21890ade04880630536107c65c4217803a004c2b082b6823f0ebc2fa883f0016047c17f40cb8c7a23ea053c2170066104a048c063058204b4564408f80c60b0405340638e4e0244031808f0ca62a02047c0cb00c61a24047839982a22592048c72700c6032c3448a7f01be023e033804480c7018c04780df01220ad477f409180c6037c04880cb04a617e43448af70732200c1d181c5167a132459643a3837206ec00a8b728733037c1f78b3d099a2d4a14fcecf1daa0e4c76941c5835a0a7c00040918732018c065808f0d122bdc1d18b59167a166c0e2835f01210e8e03180cb0d120fbc06f439980c60ce4065808f01be15a40b8c18d0ec2192415a828280c7194c031409186e2133c7894063819605c42cd868901220fbc4ed855115ee26f4132806306720a841cc89d30762272a150c87f13b623a4105cd0f1b1505c604880630196023c3448af706be05c410583a3195e0dc415084cf20510e8e57b808f0122018c0b8820b04a617d421b82a109ba40c422783a307d61aea105c8051832133410543a387da113a19dd04b20a215e47fb417182e20244047820b85423bfa0b8c0630c1641b412985f515ee15bc10585050d75024657b8b4102e2166c46784cf01962bdc5a0859b119e0dc413b8689012105c65ae80cb04ee023c4c0818d03b20b42031c0cb04a617e457b80630ca62d040b88b5d0aa226042b3875f0a8a280c40187ab166105c60318af70ca62d0413b80cb04a617e4344859b119e0dc40b8809183b202420b8c4cb098a2d544018b30812340a44f180912065018e065808f04a61a2457b80630b360a841ef83cb0bf2200c1328653137a26cc4ed845d0aa21fc419d89a302e2254a031c2a100c5075e1c283870042232a031c60b0d12032c1f7906d0196023c12985f70d120c7c0eb80bb00c61bd41938f0081970e8c34480cb07e10e8e12985f907461a242018c8908060fec3448af71976392c5b04407997a2d8c6458c2513c21174262829f15fd100e1fd868915ee)) (q (ReplayFast.packedGroup 6 0x37c55f86e48137018c160808f1b260da414d809b018604244b78bd10daa364c031896f04ca26ac4d685510f6a1ecc1eb862b0536269c70580dd035e167c1c5845903223842084c09b00c60b040478d9306d20a6c084897713822e0441d84d9139a2afc4cf4109811e0d144cf80df157e1932061c09b0b32037c4cf80c3068a1c1a061c0630b32267c64782c1011e364c1b480c30b6a01ba061c9ab034625040c79153053d026e64780630582023c6c9836905363c3c6a8809b0b32267c26c83731356141c6d086fd1281026e03182c1011e364c1b48c8f1aa23c3c14d809b09aa037c06181a31d9e079c32982a113c1030e2da80c31b1e117c1da89748137364c4d6896f013626aa061c9c112e6368413289450f7216d426a8d8f137d023e04783cb058e1a8204dc20b17a1023e1b0809b00c6037c06c808f0167194c4c0408f8cb60a6c57d86db0dba115c2a2808f0e0d026e06c859b133e037c04d86531345026e26c843122a63c6a047ce130bc611ea030c00d003704b41e5400f801a018c06f82c104ad003603182c1001a003c314859900360dfc030804b0092024c00980e70b062b24031804b0126012400980e7012e022c0d080c9217e2a0c5cf82c10c162de4293854d081e14b4321830100de0c6c059808f09560e0404d8295049227d2059c4bf0242000a04dc72b070222941248880811f182411c84d707ba10ec4fb40618036003c2ca8599001a0184417808f173e2a0c02580490192022c04a8015053e06d40e381bf1dea3bc41c98ef2811f165403182c1034223d2030c063001e006c2cc800d05820a6c0c680610342023c06682650616395c5cf90bf0192083c0e6811d08a216f425f408f801e16640c6804b0092032404980131daa3ad4073820280c316542cc81a1031a018c160814900c209041b280c91d9d018604780610c7618f4172408f852a0d145968ce119190186031829505820524031829b1b42063430582830db61b7422b85450d8a4164154401b811e01840c6800f0b3220142ca800d00c60b0414d801b03462a0c045829f01360354484409b83a20994670830b1491006e00785990036026c2da82e481370034007808f00c21664402806305820a6c04d855319c207440e0409b96760a3c61c401b801e166400d4061811e003c2cc88050b2a0034031829b120a2cdc65a80d511d2099436e830b0cee291c08f8ca700362de2007c00f00c60a6c160800d013601840598187018629dc0e882d1166d030e0d68dcd1566241465a8cb301aa223a007c06300c20b04059800d018646cc04d829b120e2ad459c8c3719620354132800f18c200cc17a841305ba0ce416c40b380c60b04006809b00c221840598907156a32c406a818d04a102ce03182c101360034059889b236629dc0d6829b00c204241a587df15722acc0ff81c9048a083c5fc831a83ff018c1608a770d6a0f4c1ca8aba8167018c14d82c1001a026c8d9806110c202cc0e880d5083e2412059c251016606341a58b37035a3adc77380f71d3101862cd8060818701842cd80630582030c0d185b500661bdc109410994ee2ad44fd8dcf1565030e04d806310c20a6c1608061001a2afc04480c315920354128818d1a5e2cdc62f883b1935030e44d8903116623c46a78904817303ac10d80131ab9026e030809b07661e4a04dc0b900c2166c0068063058209a40ff91b3191e0ee41d5810900c20eac1dc8063191e46cc13481ff01360b0400680b90b360a6c10b85ff0a5a030c2978a168187030c17a831a8213098c00140c3a36607fc160829b042e0c6c061810884d3018c160800d017201842cd862b053646cc64783b90756000c0ef84bb0bfe085c131c1a304d2098a10bc00303d20d2c1ef8299055a06b44498311116d07b64e48b588137003405c8061013609fc1d580630b3618ac160860b1112077c0f683151b62085c8d98c8f07721dec25a8275066e12da0f6c62b0c163dac0f642ad91ee248445c88a1031a365413286b7001e072c47382450b6a029c37e429998162c54252812484ff018c160859b0c5646cc64783b90756000c13f81df04d109fe0d182638b96098a13ac00307ee0f74473826998161a9c58a83c30249026e00680610b3618ac305809b1ed60eac0f6c889042e12d430382df176e1fa204dc00d00c2166c05c8063058207b40d8862b0c160c546d88269075637243bd84b5096e026c0bc8033034d09a60f491b3191e0ee41d585c911120f7c7278217037e1dec4208ef483db018c0d8859b0c560b048d98c8f07720eac0f681df83fe077a0f6c003034607b4131ced51da6095676783c31da107b62e589ef035a29ea0efc3c9096d06c60de83e7064102e600680b90f26077c03140b98766018600680b90362032403040cd819a22c406c889280c346cc5cf806083bf0b0426d406180c2098c2cf406180c2012c0248095002a077c030831b05b60b5c02480151d510186448862b00c60b040f68e57153203cc03041ed88ce1e4c25d851d097106c646c81ed03622e7c54190bf00960124064808b0126004c0738381037e094675a8ed5040703dc74b41ed950606c45cf90bf0192022c76d800307be07c476241b18096012404b836a8173201405c800d00c60b040d881d1035a2a0c025877910c2022c04a81bb152203ec0798f2683a329dc06a88b28363) (ReplayFast.packedGroup 6 0x6c1608009023e023c06e4009801a001c2cc80e5009601240098b9f091621848d9807f03de083c18d80090d4e1dc408e8088800f018c160800d00fe039405c848b10c2018400d829b011600ec118859b000e04242948089021a045c0d685171c8d001e8a9800d003601fc07280b901160eac031829b0582003400d806100fe03948d9848b10c202e401d831505ea08c405d81670116166c0218017025a122c288800708aa214403b80a71e4607a40018ea31e363c3c7898f09045a009201dc00d00fe122c294800d003601fc07280b901160eac031800d0036018403f848b10c20b0407280b9011600ec0b38043002a06e4521884d0b3602048a9812323660a6c18380ed022e145c0ed809b01c612540e1904a8103454c245886123660eac42680ed014e3c4c24a81208077018c006801b00fe039405c808b2366122c04a8097017a1dc40dd80fd0102166c03182c1001a01fc07280b9091621848d9806100360a6c1a9803b071204b605386cb022d020604980950636020409c830481fb323c04a81bb001a01fc07280b909161dc400d80bd01160eac2cd80630582003403f80e50172006c426848b10c246cc030829b01da0e040df81171f1214f47fb408b891621848d98a830092012c0648b9f011636dc00a8771070202240dc80ed037e1a4407e41179592320422e811719d6311c0c680d907b1045e3118117169e1eac13280e3035a244a08bc6951be903960728c8f098d039603182c101ca46cc064803305ea166c2098c8f05b9039664780e5001a122c16e82d30c86180c83d82e1025a01fc00d800d091646cc8a98149029e063408b8ea501aa02242668916829f358406a811d1fae3f4c7ec8e6d07863f3a0a4c3ab1b6d04b603f815c823b122c31b8517078d03b64268f37092a3f42072c00d091601fc2944007800e1b7a03fc07f011601fc006848b0866012a053c0cd03ee06b40718f431e7e3cf471b83c31e8101fe5bc807f0b360034245806310c246cc16085050a121664030801b0536029c28885431476059c02180170e1a410c076811d031a04b41ee80e5044504b644b8a9d0d1e29ca08ec8f507ba2c5c472868f1861029e8a9854c80ff018c1608b790c86029c03f407781da27bc03b811d0b9504ae0dd80a315c1048674d81bf1d3103b66b080cd03ee0ec447a408f93de038c0768003011e3a6c26481f113f10186030850716f10476347891c81db395c0c588f481133c847b780ef1f5d018603182c11592018455f808b081e018203bc18d0b9627bc347858a80c3018c16080770242018403fc59b03450186090859900ee018403f859b0112018c6e883150582003400d811d0916457c07680b91daa3f2c7da8f3705260332044c1210b3201dc030807f001a02e400d800d00c60b0414d80dd0312395c77a81bf1dce166c0d88088824301dc030807f003600342458063058207bc0648b9f023e048476a80cd03ee06641b881ad1fa2075c7da41218312395c77a81bf11b23b9a08fc59501ba04762e589ef01fe251a06eced51f82395c124814880ef16d403b80a701b9039607180cc814f018c16091b301920bd42cd80a681bb16d4030807f00360034245806305822184037859b0756166406e88f5019a039435781f681bb0034245852900360374752818d022d03ae11b8dd1042103962458461027e24a206ec00d01723b5203bc5b500c60b0437e807701ba16d48d983170a3d03761a991b3191e3772030c88300c60b0400d807f00c20a6c006850f0c160f8424581110bbe068c24580891daa3a5c24885291dad02e62648c80811306240c689471276130c51c407f8a160224072401b801a018c160829b003601fc05c84cd099e267c2cd859901ba03ac2248ac9023a25d2075c06305820e64031800d0172133c4cf859901ba166c00d829b01d6099408f80d517a21b6c36a8457024227544e189dd08c22d6a090c00d0172133c4cf859b0b3204844e089d716363752090c07f00c60a6c006801b01721334267899f0b36166406e811d0a0a09942a88dd50aca271208fc26510ee21e4437887310f615441e0825f10fd04761328875137e273c4e680d517a211842a886ac81d7003405c84cf133e16642cd8366817303ac03f801b001a122c08e907b0d9202e208ec07f01d6018c006848b05820474075807f00c6003424582c112aa03547518ec302c20b241ad411d81c63a8c06a8f2f025646cc0a78ac881d7006c332407f8036018c00682c100fe03ac436886b10ea21c46bd887e81d701fc006806310960b0400d8369159202cc5c989748167392c640407f80c60b0400d8369001a122c08e811f0166255443580e30d1e3a8c28880eb00fe03b2059c00d00c60b04245801b023a047c3d587330c920da414d8bd10166037a05cc00d091602e43bb411f86d221c44d28ea301d603b45e0807f8eee152400980930a0e01fa08ec00d09921a82084c39f1f110376311862712f1032e1d2826d0dc5026e7218f53030e1a745bb820e811f068c7518ed501c6079a030cd9d0b36032a006c00d01be0034424800f801a003c030808f1b26037c34d80630136166c4cf82c1011e364c1b4829b0186141c26c80df01ba2e0455540dd8cbe26fa061c5b105c9026e03182c1011e364c1b48c8f013621c443b80dd0186267a06ec4d9068a3c3a061c09b011e)))) (q (q (ReplayFast.packedGroup 6 0x2340ce80c880af015c0898ce480af015c00384c100ba13b42738063113a29e45518ab1027e34ec071807305ed018e044800700ba139c65080630112392c5a44079831a0212031c00700ba13b4260805711e62c9409f807880bb018c07680070982015c03f84e300ba0404564890d1686320409f908104ca01cc36d86dd0f7212142a2834508f2332c2f18cd1137e16540438ccc8203195402e40878b7e15f202ec05d000d01fe043807f00d9021e03180ed00ae2ac45998c99120223a40b080d500e61b7433b810280ff195400384c100ae2b244868b4301aa01e603988e901c61b7433b810080c7001c27784f109d2018c03c806d00fe021a031c05700c5021e32a8c9880ff195403f40578242015c04384f1000e047208bc6530245015e0898c0500ad021e556865d155a047c02b8117025a2ab4076808711a2205c1538bd4825b283431a81a10301049e0c08a0c823f044c02b8c050b36047a090c12100ae195466841238cae2f5a090c65300ad047e556811d80ae021c6f041178cae2f4a089c65100d9013e1c980ec801b19043c8861102261904305863f009e0b14006404f8c1a182c3078611009d044e3088072821304242e185bb1a15043667f88c31a0104263698d0481ff03646fd40ed852a03b451140fd8c6a0712076c5190f5a001c273880509da1ff414a86531802419c46740258c621e3436b86590c5e00943e040eb93da062c68640e587fe101a06ec507040d01960648a8305c100be017806481b700bc18940cb805e2582060c32b065228b41268952817b15742ab81a481730d1c0c6809b03c502ce6e380ea815b062452e409b8556026a054c61517e1026e04d80a790ae00aa04dc0a701362db415d800709e22b5204dc07301362ab410c40a7814e026c1d4800709e20bfa053c6610ca62c3204dc07307162ab404d86530575026e1c58073155a05f2047c18907f9022e32a806c8113194c03640878cae015a042c0730abd0206276800680c7018c003407f9c962d0a03ccb250166316a036c14719d20174003849c80bb015c5628b4d028e33a402e8c1309d213bc8508ca480af272c5a682ab00ae127202ec05d028e33a202ec38b093a001c31a82be80af272c0a38ce90402015c0d68cdc80af0b04100806c804b1624012405580ae2eec6ab805d0e8201541f984df00f101765e38aad0226113422280ad11ad015e1f9805700aa1d0455684e500b9015e284813507e6137c03f8d5700ae01742148bf280ff0b2c85c801d0026355c5098ce5198a10b45e3850900ae315402e864f1a360ce40604079998a0fcc2608509026a04146728a1319b22daa02ec3f3015213d202bcd5707f2111c03c804680ab324c06c8c9300aa0fcc2608ce516d60c6414d8b8080ab01746628d57178e01fc5dd82fb05f231ac82a8c55052a40bc399864900aa015a03fc07f0e8202a4556407f85ce0174662850904ee2dac03980ca80bb0fcc2728aad0e822dac39c8c9300e613045c08ce480af2f445b54055856a074a029c0f30d2d01464b4820d00a236a41ae87c90f4e20f440e876700b901461ab8469032e067c12c81e4806f00dc042402f805e194432c885e808b062406f402f808a00bc2ec885e808b195c01788010bb200be0178045000e13c455684ed00a6014402a87cd00ae1e7c74187e480af001c278806680ab001c2788aad0faa001c26084e709e22ab402a80570e661924840879b00cf142447d4057800e130406c877f09ce2e34415405580aa1a8c36c872d00ae036c23c85e700e609f202bcd3b0f9d0156029805100fd0116432865310b500be0338081005e0b04100892d0fb61954022402f811201546eb808700ae014c01782bd0f0620c400384e3105100be003860b00a6015c02887430e8a1d2433884830bd2192c093871901161f6c047809b005e138c3cf87f3100e0f84408842f07c9026e02b84610a2608ec24b87e0811f001c02b84ef09d2026c410408b811e1664045409b84761f92045c007100e022c2718804811f001c305805700a20e2c045802f09c61e7c3f983e1102210bc1f183410b2a2092017c8210fea00bc3d0408b800e015c245823b09e61f74017879a80ab014c02b80550ec61d14243808b05de1da43ec87d30b5e1e12045c05700a62e643b14089800e130430580510fa201cc045882b09c613a4411880b010e036404787f70fce022409888131ca61e8a044c05700a20222047c7870e31022e03987d1000e014c02a808b104613bc405808f0fee1c6440c86ef0de2061c24184870912049c3d1809b0f1220dc3b488348137143402b8051102610bc1f1808706721c742ff828c811f1f4404588230c721f9c07f87a3010e1c72045c7ab0e66192484087e680cf210c4198847000e130403387eb1592022c41684e3190203643bf408b800e13040298cde811310bc19f847d20020f8a022c7ef008a1efa033c2c10402019c3ed808b008a0222045c7ef0caa1faa044c7bf0caa1eda040c65510c901fe06b812e80ef09ac181407380e6054428a407385560ad453f865303b1018e2788ac880c342ac01dc8ef1bc5009613d87408037140c52f400d9a96353432240098a8e05546644007800e00242cc80c8801301fc00385992366012402580130126002403986868013001c2cc8063173e00342458861236601fc07281ef0b2a) (q (ReplayFast.packedGroup 6 0x740508de3026218840078de700ae117c00682650292066413b86390f8a06945e883b50daa0e842aa8553034206bc3cc819f004b165c096401d9222003431c801d0ca604e4012809b0455009632981090b1e378c3e2822b17a21b6c22b835114ca05f43cc81ae803b003400780810cbe0092006c0370f7a09ac0c18639122202443cb8685003a0034009811a806f1ef431c89111bc6163c2ce80810f3205f401b40eb841a04d200ec01d04e205e40bb8e05023501f614182810136099403e4061a0820cec253403b81d604e2007c06100761414271800f0f61084616a87c4841b195409841839b52060a102c54906f214ca0cec26b143214ca04ec09d0b3a083402b4191834a081a04ec09d040a025c521409d83421f142aa809d0b3a16840ce80dd0a22149402b8191032613f40cf420583421f142aa85a1088a167406e81930b9208442ac805705e610ac1b7837b040a15ec3b2866f15be067a108c4450b660b84247834d05e610aa106c0dd010217243e2819307a23c641e0819e806f00dc001420b9bce1b742a287f8840f0524061871b02b905f685e8069033d05ee0f8812d08f9016e039805b00b2093c0be40ad8ca605ea040c207015a048c0408de6840f02b4091816f01ae163a09ec51101ab22b43e240ad81022ab40b784da810305bc0408505155a19b427589188103020409e8653015a035404c4203835e06343de42018cae02f2076c38d01d907fe1c880ec83e3136407641ef886e03b20f3c38f01d9079626780ec83c70dc407641db8136373203ac08100e9070604d81c08297026c0a540e18c7a03820ecc09b054906a604d81a88397026c0e540518b360142007c48b001d075e15a830a83a715dc19341d1813613da0e4c971053a25720e3c6570659071603983691df1070e21780ec8363051c09480ad01723792012c025114d06be01285d48113009404440eb804a03aa02ac02500a901460128050834b009435f4009804a00220d0c0250a81067e0128704833700942514199804a1f1a0cbc02515dd0656012825c81eb009407a413d804a04f20c9c025066906460128caa831f009483a4183804a1f5a0bec0250f4d05ee012885c82cf00944334161804a218a0aec0251989056e0128b1e82af009454f4155804a31520a7c02511d905260128930828f00944f6413f804a29aa09cc02514dd04d60128cf8826300946904129804a3162087c025177d04360128cc8821300945b740c3804a2eea056c02515b902860128b6a8133009449a407d804a25fa03dc02501323ce42ea4079804a160202fc1090219017602e8a63049a28a202ec24704922f9a026c50700d900c65d582f116b10096113807b004a16c4283805d0062055c223840d088e141c0618d57009a04d2018c031004a141c03d85b10c5e243c036823280bb00c4012850700f616c4328823510ae18bc32c90b70f8a01b45de805d0f7a0d0c056405d82ae017c03e4031804a037403d402580f604a40c3862f00ae00940cd805d079e01ec0b7819b0ca201ec42b862f0cb21f146f3807916da117c0768a590b2e15544c94025804a00c43a540258ca2015c03d81291bfa08d442b862f216e19642dc87c512662db41e08069004a264c6e381ad000239c41e882f30146028400f90c30ed6046c1428e4505c61eba012c07b10ae165c0768157004a01e203ec5b10a0e0d54087844700fa152c049841707e901ee03d875080bf067c02f412f82de378a096c33f01d9048e278800682431314076411f84ee00aa08ec5b500ff141c03f41178c7216d4291411383261f8a088c18f050502f65e68653179d003600680bc820700340c14101801a0e5a07ec00d180d030e0068272816700340bd407f801a1912035c07f09de001c059806b0f6102ce03f84ef0a161b9c69885288117001c3d8402b842a00aa044cae91a3d01fe2248de280db00346af402580fe01b40ab873b044e003428281870ae215cc6af849f08ee0efc012407f85221cea03cc62f05460a5a036c15714a9019e07c8f9280af37e40368aad00e6019c03c83d700fe001c260806d01da015c2718089085e113c05985630682022a059c06d155a02cc0808ac0816701e403680ed01660cfc044807f000e13046c2872f09020cc2059c0b300fe001c02b84e300da2ab45928aa3146e31cc132830b134d02ce03f800700ae138c03c806d155a03b4061833f164a2a8c63685b30b2a269c05980fd18dd030e044807f000e015c271807907ae030c0ca85950372199c036807f000e1654556810116922b0407e8cda8203197c04440c380f20f5c0368067089e03b4044842f00fe001c02b84e30982022e1b2815a8113019c03f800700ae138c03c84c100da2ab40768b4315924214640405780da019c5568ac900da019c03c80ed01162d0c02b8ccb051e26fa02bc06719322d0c071826500ae01b403f800709e61434088807907ae03b42278cd1086235bc0698a51061626fa03cc07900cf015c036806680f301b402b81030202143c061807f000e13040368aad01da044c0448ac101be01e463941139996197c66a410380da015c28688fa8203310432f8c3e814b0e1401e80a480db01b403f8df9000e13c432a908c811b13740764087886203b2042c34501d9015e0368057022d01fe0898e6880c7003411040578112015a02ec5b3069e) (ReplayFast.packedGroup 6 0xbf409b8a430f2d02360ce854c8117035c2d480cc8113026c0e44083805a01ca040c007038d01f606f865300f1018e004802d00e63e6477e80fb0a76228c818400d8012001c03e859f001e049c27685050586018c2fc8a9b001901f600387b1000e0024314800f024e0b0c031407b8042377c0ee81fc80f3001c3874075803a003c052406d83ca0234657406b800e1ec2034c0070f85019e003820080c73764004405b8b32002202ac007102d01460c6808501fd013654183b70096012477c8efd012e005c07683831df500be04d80850299001e00480071b7a18d418f402d805a00bc04d83ca805f0024017802b009a07ec17e83bb000d013669c802f14d20bf2017c06705ce0c6401740458b2a002201dc65305d62c2201ccb0d049a2db201bc49307b500be3d8802d94d20024015802d0b32371c01780370f16129c04d8001035a2be433080c6805f00bc01bc00902462ab2017c02d005e04dc521402f801234cc14481eb01e100b6004802b09e20b3a015ca0d001242fc556802b05fa060406483750092012c5428b9f001e18ac0098095012604641458607020603f40168ae30d82221407c81f10c6a3e8a016cae50936260c06b843a805703243cb40258012001c0af86c2803b14140458008801b153c5f9820480130024488400ba2361082004c0571bc602040058009001e00743de816f001a009428d8653032100960068de3004a05bc00487c500161ef404081610132051c087809b029600bc0d78377025100360048de3004a1f1400587bd003a1414040863900c6034c0d785530056194c0aa800d0e860242012d0bd005a029c012800b0f7900960128009003a378c040800f0452062403e86db0d7200dc09880a10a36081c31c87990f8a33840d74037831209240e54025804a002c0ab814f02aa056c114817d06a10096012802d8012378c282807511f5009600587bd0452163c0348de30102002c0c4807d0db605940fc8245050d0076004800f00f10036004800f0262057405084610d05002e6f18009155a002c00680ad02a50036556850500a201ac6c184eb001e0382005c009155a059c0a9800900720264556806b02520204041813900d2000a004cde3003a00b46f2800d021a132422e80f5001200ec0a3800b004a04e4124891101022e34397872902ca19d439a85db093210b42888d570a96015c04c850702fa1b440fa8105020e07343d2810e801b00740168109028e24440058de3001a06842ce804502521f143848056801b2444005801d004a00b409c8147001a043c1248aad0b2e00dc0d7403b803a2444556803b0b2e064a01dc02d004a00ec0d78de512220134006810d01121d7c6f1854501022e32026c02d004a06bc0a3800b02720924087803783e61f1200ec01d0f7900960058653006e00946f18de50252244400e87bd167e06bc040806d03661f1201bc037122100b6329800a804b002c3298883004a244400e87bd155a0ef46f185b5088e46cc83c40258f8a379404c8911003a1ef408b810f155a002c6f18045023a015c22381af030a041c2a98d890ba6356200ecde3003a002c329818f1222020401281290f3206bc3e28553005707040a34025814e002c3298025217a04bc2c789110102051c0c48fbf011d009600e800b0ca6063c4888081025e09dc04e811d033e06c46f3858f045606bc04d810900ae117c01283b4803b099c09782770016244406780a71bce09f46f186531c061b740868545003a04e404e802b033e06c40bd8597035d00ae2da8507082e0b9200ec00b0452099c0eb400b81d600b46f389110102141c02d8741003a03742d8813f009a030c0158d9d00aa17bc2f887c509a2180402b81cf034a35f43a7836302ba0ce41738525064a002c86183d48057244402d87410292029c2d8804d0186037409f808122ce1b5402b9141020e084200ec02d00b61d0428389110102379c0d7801d00f6052405b80c3020204fc015811500ae082c08840b782ba1d040d28d7c80f706bc3a08081078a01ec08f813f0336030c3e281cf02d62ec41b1401d835e016c3a08507122202046f3801d0186047c02b874f082e021202dc911155a105c0ae80a10262379c097805710a60522022caad2366016a016cde71222378c040810b005a2e340ae402d9222378c05b80450172003406180d5034204fc09880a1005a1f12085c0d5034224446f180b7008a02e406f81310e521b84085800d018606a4050410b8e521cfc098815502ba024402b40d5922201145568597016d02e659f809c808b02dc4888de31bce05543a0804502de02740a481a500ae117c2cb812d076a0282022c7411222378c0408de702aa04fc02285e5014e380c13e815d0daa1b74006873f0912030c02b86cd0b1e04f402a4045827e1d040228741017205546f387411222378c040813105021b5439f810b02ba003402b80c308be1f2c32380d48217117430f83a08173099405040b79222378c0aa8081035e379c11480b90e8204c40b7814900da11ec394805722821cbc22b8197014215b40c387970ba2030a048cdf10f8901b622f805680b7111c1304037813a378a00ec00d025e18e4069859d0c5a00746d48aad09ca0df40ef8acd016e1d5a00ec2c50c720034069802b025e003c0368081023a016c18f810b041213947658365032a080c0e2400d825e))) (q (q (ReplayFast.packedGroup 6 0x401080118022430c3ad803310b2008a010c019000202dc04d80e10042402c0e8812900ba04ac098402180c6006404d80e103fe013c010902106da1532010c0191505007e0708fc903fe013c7e3835f1f890066000800d005a02dc00581a3000e01f400c801f0a063ef402e865701720ae4066401f8cae033a00cc6530019000601680730001001e04d807c800304f401080250216044c07980bb0232464c00c8007000207f42fd80a6800f0eac01440018002003400380e11eaa2b0c80c8037203900668d980250176044c0858119027a03cc010800101c2003445580e90266093c00f801902020e24561865701a500960358029077200948d987150a9d009601980250085001e07d810d035a001a012c029076600b4019800b1b920ee41d581e901c2024c04b80b501d2104c09d854f0a620092014c13d014e167c2fb85b300c9008609e802100b20384006802d037210046e3812b0b8e2d5c00a807b007200a4036803120663f24023901c80db00a4006802d205a3f1c80c804789fe063407e800b217d00c601480e1001a00b402384ff00623f0c0c68139217d00c607d8109013e16fc2e1848d001600c43578b64808f038480f80991ebd00a60068029021a407a01ccb570b8e04ac200809b011201c4014810d1ec6124c81f4021827a0d2a006c00d0042016c01680ed00f2374400080b100710036070802d01da011c6f5802100d6029c06a8dd1022602dc079859f070e0d643588ad3001a0392023c02100da029c2fa804700c6047405f807e808f038409e8021005a03b402781ff017630440238a89204101b6070806c804304f4010405f83fe079c03190c1200d0086010803980ee009e3308d168043009c0058079005a03b40108001035a00e2013c027004301d411e80a300be00b40769005201606e40bf8021037a03840fe838916ae16b4084405f80ea08f405181b9004205fc00a823f037a00b4076807903fa03841c48b570242002c0b6806300be40b480f8f5f20660266249810880bf017c2eb8adb01320ac45de4121802a02540234075837601e401680ed000206b4013800b00732db45408b5d03b20272013c079005a03b400081ad025e07440708b410072078c090900900ea009a097c079035a167c01680ed03aa0fa42b98063012e173c097857901c200b40768079070e00e4804413d81aa029a09cc00b00bd04de3298076826b146c02b413183c640a2097d033009e409a096c55b038607bc4754089811202f2050c657014102c60d680b1013900ee03180ab1fa9001e003803a8073001c01c405d800e017204fc007013d02a600380a88253001c40a4125800e11fa091c0070735047e00382b28183001c060411d800e0c72038c00700e100d600380348233001c2c94117800e08ba08ac00702d100264518008817f001c05f4113800e203a088c0070ef9043e0038854821b001c3c5410b800e2e9a084c00702e5041e0038794820b001c1994103995a0022080c007093503fe003822481fb001c22040fb800e129a07bc007130503d6003832c81e7001c25e40f1800e04da076c007089503ae699800881c32bdc00440dd89e2002206bc63300110356314800881a7001c46a40bd800e02f2067c00717c503360038a8e818f001c5f540c3800e2f9a05cc007161102de003825a8167001c16140ad800e2642055c6350011029e1298008814b001c4f940a1800e24f204ec007161902660038bf08123001c5f24077800e2fa2030c4ed001100fe32b8d168017166c00440058012002c05080050b32166c031829b055e01dc5ba80331dca069c13b8061004e027426a80908017002404c8f17014a3bcc050800500c60a6c15786331aa602cc0ba81771dca3bac01f83ab07660cdc7888f0d1d823c7421280af028a10440054099814a3bcc04c81e9000a0eac1d98f111e1a102c055867d014d02ae00480a51de602845ba8ee5043a018c76080af000a0eac788804107663c3414d82af0e06032c6b981410916218475040a78e9a46cc00140a585ea02860048007013200142cc806305360abc31a8077014a09dc03081130f2e01e40dc828b05fa0284772826f1e0e3bcc01384a7174e06b426480e7075611c45a040a59da6029403e80071de6029c0c687c2814f001c00480050b3212f478f859b00bd029605080a500f1028600482451da6026400285990141029600482451da60264002859902a202860df8ee5037a46cc1074099800e0024002859b00ee096c77981690132068c76985030cc20cb204cc00704ee0184060407780120014277801d07660b72002cc8f009200245cf8ef300c60a6c1578f0d217e000c0f38f11000a3b9400b803310d23b4c78f81bf03a602aa030c655000e01a401581510132028405380610f2e0bf2030c061000e002403180a5000e01da053c0a1014d029617e80a4814f001c0048063148604dc052c6352081028600480070056018c0508285014a056431a8f1b0be63db2052c007001200ac17486ed09e2383478d80d709361d642c840a1801202842cc83a281430b9c030c009000e018c31a85991faa3fdc0df9011075602ec8d7879700c1026604c809d81e603dc760409980d2024600384c1012209ac0ac8f2d01f63a82048c009000e46cc047809105d21d642a6852d0b2209e4092849a812303e47d0408f800e) (ReplayFast.packedGroup 5 0xb340924009801e0304008805b0046009430e800b022a0eac1d983b900aa01f400c8009003e00540b18a430126173c0738fb11e4603bc7b8401f830e062c3cb80f68013003c08a805500fa068c0048015843e00647c18ed51f9a00ec7e880af02860d2419e8473008210140ed8839019606ac06280da8023003c02a807d003200ac85f80110092012c00a81f1012a00f401c8ed501b2007c01a80cc807300640df803903c22a5201ec0190d320c3440d40398032007c07a8ee7008a06da00dc07d003203e46478fa31d76006c7cf4037849203da018c031158e110a00ec00f00a9005e00b81070121003e01b800f04b200741d682dc801f003c0938020806f01ac28280610a9d00c605480b8805b194c32b80b8803711d400d810e80531a6406640258cae170c2df80c68003035c0004007800e0a0a010c0b30001007e06c80a48037007416e40198156000200bc657168d004e6e581ca801303d4126800c8003004c00480008027005c02d80190796006400d8013005a047c8d98b9f009603240248095002a090c0da85e1104d006e331801b0026007c02a91b30485007e00b805b003e005c00084c10042037c0228051019d008600081ef076e018a00dc65f0171005e00091b3005a01cc00980190776013412185e08027006c00c802d000201cc12c90bf009635ac02483b70126025c009801700c6046c127812d07aa0fda00dc0190036008401685e10016026c00080450099008606f80190c99006e01680730042006400d40218776000200fc02d1b4d006e01685e100023ae40828055010a35ac77c4019805a0004030801b00e6006474e80dd01d6011400f802100aa009477c808503d900966b580008043038c05e82ed00f232e455d802f18d1007e00c8001005a01cc77b80f11af10066000802d003601cc03080dd01d6011400c84bf11ea007c02a808b010a35ac081401b805a01cc075800101ba1de400d401f8cae03fa00dc00100c200b400c801b097e03ac06e801f1eb203bc7cb401f83ee078c033401b8002037402640198a12000406e88fa800300041dc8018801b0cbc00d400180d60064000854316f1000600080b7027a007c010800d03c6008e02e894b015a092c06f40218106017c805400d801a0384033401f8002006405b8083027a038463b801f0252402200fc083003204f40708c77205604d40064019827a00b40398001005a008400c800d217e004405b801f14fa028200fc0630032008400f80df010e000405b806b217e03840ff804f004600f4804840f0245008e06f8001016e1b1c0919006803f018c00c802d0002004400f8081001900860358019005a)) (q (ReplayFast.packedGroup 4 0x3400580090006008400c807d0016000405e86190516061c00381da801304dc061400180d6454c8d9800d00420064001848b0022003c04788610a9e045c05b80010012184a008d153003201ac2198a42801f008400c806b22a61e5c52180970119000e1d580028017000c02d806b0006003c06e83b902de153c28380570cae007422f800b003a154433089330646315a007c657004d003602d80028017001400b4009800a01f407d80fd01ee00540c58013109d001e0d6802d0139001600580038056000c0028045000e00fc0614007800a01140018661026d001600b807d003a01a406c802e8007000c00280168007000c2d9800b00dd000e0078003000a01a405b80c10032001c5308a41001603640f88ef4800f003c034800300fa03040c480090db6001c06c805480131ae40e54003801200740128019001615dc0f88001000500260838005803a01a406c806900fa37d4034817100f9000e5cf84ad20290006000808f00410006060801b00220ee41d983ab001200048d98653001e002c0d1805500fa00a400680d9000a09540014001803601f40008797002b00dc0184001801e01f4060801b0012015426481110022002c08a801f00b6008c012861d0756000400c8163148600cc25a80930b9e223422d80e700a6034477688390062) (ReplayFast.packedGroup 0 0x10ca6000a000c0010016001406740038002002c00280908003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25955 : (runProg 6 (evenMask 217) (s25955,get4 s25955 0) p25955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h68 h74 h76 h80 h84 h91 h94 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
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
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s25955 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4459 u120 120),Z7674,(R u1 Z3 1)⟩,⟨Z1108,(R Z5208 u91 91),Z1108,Z1108⟩,⟨Z1977,(R Z5671 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2960 121),Z6652,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z296,Z4921,Z296,Z296⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5326 u91 91) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2183,(R Z5773 u127 127),Z2183,Z2183⟩,⟨Z3380,Z6983,Z3380,Z3380⟩⟩,⟨⟨(R u12 (R Z570 u4 4) 12),(R Z5021 u109 109),(R u12 (R Z570 u4 4) 12),(R u12 (R Z570 u4 4) 12)⟩,⟨(R Z1603 u127 127),(R Z5436 u91 91),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5854 u120 120),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3642,(R Z7136 u74 74),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5101 u84 84) u91 91) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1813 u67 67),(R Z5517 u117 117),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u116 Z2640 116),Z6260,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3835,Z7322,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4555,Z7741,(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),Z5237,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R Z5698 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3031 57),(R Z6890 u74 74),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4947,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u12 Z1397 12),(R Z5372 u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2220,(R (R Z5793 u109 109) u120 120),Z2220,Z2220⟩,⟨Z3449,(R Z7048 u74 74),Z3449,Z3449⟩⟩,⟨⟨(R Z651 u109 109),Z5042,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1659,(R (R Z5463 u91 91) u127 127),Z1659,Z1659⟩,⟨Z2426,(R (R Z5872 u120 120) u127 127),Z2426,Z2426⟩,⟨Z3689,(R Z7167 u74 74),Z3689,Z3689⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5145 u84 84) u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1849,(R (R Z5562 u109 109) u117 117),Z1849,Z1849⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),(R Z6332 u80 80),(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,⟨Z4087,(R Z7456 u80 80),Z4087,Z4087⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4664 u120 120),Z7787,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5276 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2057,(R (R Z5729 u109 109) u120 120),Z2057,Z2057⟩,⟨(R u126 Z3205 126),Z6912,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z387,(R (R Z4965 u91 91) u127 127),Z387,Z387⟩,⟨Z1433,(R (R Z5394 u109 109) u120 120),Z1433,Z1433⟩,⟨Z2242,(R Z5812 u117 117),Z2242,Z2242⟩,⟨Z3530,(R (R Z7077 u74 74) u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z710 7),(R Z5063 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,(R (R Z5480 u91 91) u127 127),Z1724,Z1724⟩,⟨(R Z2476 u46 46),(R Z6108 u74 74),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3735,Z7222,Z3735,Z3735⟩⟩,⟨⟨Z975,(R (R Z5166 u84 84) u109 109),Z975,Z975⟩,⟨Z1879,(R Z5590 u109 109),Z1879,Z1879⟩,⟨Z2834,Z6428,Z2834,Z2834⟩,⟨Z4211,Z7518,Z4211,Z4211⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4728 u120 120) u127 127),Z247,Z247⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5302 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2095 57),Z5756,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6939 u80 80),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4999 u120 120),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1497 u94 94),(R Z5419 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2270,(R (R Z5833 u109 109) u117 117),Z2270,Z2270⟩,⟨Z3572,(R Z7099 u74 74),Z3572,Z3572⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5084 u84 84) u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1757,(R (R Z5500 u91 91) u120 120),Z1757,Z1757⟩,⟨(R Z2556 u117 117),Z6184,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3783,Z7261,Z3783,Z3783⟩⟩,⟨⟨(R Z1072 u117 117),(R (R Z5186 u84 84) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5637 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z6512,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4323 u91 91),Z7588,(R Z4323 u91 91),(R Z4323 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4477,Z7690,(R u1 Z15 1)⟩,⟨Z1115,(R Z5213 u91 91),Z1115,Z1115⟩,⟨(R u7 Z1987 7),(R Z5679 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2964 121),Z6664,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4929 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5340,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R Z2188 u74 74),(R Z5780 u120 120),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3386,Z6993,Z3386,Z3386⟩⟩,⟨⟨Z615,(R Z5026 u120 120),Z615,Z615⟩,⟨Z1611,(R (R Z5440 u91 91) u120 120),Z1611,Z1611⟩,⟨(R u126 Z2390 126),(R Z5860 u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3649,(R Z7141 u74 74),Z3649,Z3649⟩⟩,⟨⟨Z875,(R Z5116 u84 84),Z875,Z875⟩,⟨(R Z1817 u67 67),(R Z5531 u127 127),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u116 Z2646 116),Z6276,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3854,(R Z7419 u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4587 u127 127),Z7750,(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),Z5242,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R (R Z5704 u117 117) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),(R Z6894 u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4951 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1401,(R Z5378 u117 117),Z1401,Z1401⟩,⟨Z2224,Z5797,Z2224,Z2224⟩,⟨Z3469,(R Z7058 u74 74),Z3469,Z3469⟩⟩,⟨⟨Z657,(R Z5048 u120 120),Z657,Z657⟩,⟨(R u65 Z1689 65),(R Z5468 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6040,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3707,(R Z7192 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R Z916 u84 84),(R Z5150 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u68 Z1853 68),(R Z5571 u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6356,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4121 u84 84),(R Z7465 u80 80),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R Z4679 u117 117),Z7808,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1195,(R Z5281 u117 117),Z1195,Z1195⟩,⟨Z2069,(R Z5735 u120 120),Z2069,Z2069⟩,⟨(R u64 Z3219 64),Z6922,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4975 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5400 u120 120),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u12 Z2246 12),(R Z5816 u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3545,(R Z7084 u74 74),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z719 7),(R Z5067 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1732,(R (R (R Z5485 u91 91) u109 109) u120 120),Z1732,Z1732⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6124 u74 74),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3741,Z7238,Z3741,Z3741⟩⟩,⟨⟨(R (R Z995 u4 4) u52 52),(R (R Z5170 u84 84) u109 109),(R (R Z995 u4 4) u52 52),(R (R Z995 u4 4) u52 52)⟩,⟨Z1894,(R Z5614 u120 120),Z1894,Z1894⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6452,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4248,Z7527,Z4248,Z4248⟩⟩⟩,⟨⟨⟨Z267,(R Z4904 u84 84),Z267,Z267⟩,⟨(R u57 Z1248 57),(R (R Z5309 u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),(R Z5760 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z6953,Z3319,Z3319⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5008 u117 117),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1554,(R (R Z5423 u91 91) u109 109),Z1554,Z1554⟩,⟨Z2276,(R (R Z5837 u109 109) u127 127),Z2276,Z2276⟩,⟨Z3589,(R Z7107 u74 74),Z3589,Z3589⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5089 u84 84) u91 91),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1761,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1761,Z1761⟩,⟨(R (R Z2584 u52 52) u58 58),Z6200,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3789,Z7278,Z3789,Z3789⟩⟩,⟨⟨Z1076,(R (R Z5190 u84 84) u120 120),Z1076,Z1076⟩,⟨Z1954,(R Z5646 u127 127),Z1954,Z1954⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6536,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4340 u91 91) u109 109),Z7592,(R (R Z4340 u91 91) u109 109),(R (R Z4340 u91 91) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4515,Z7723,(R u65 Z20 65)⟩,⟨(R Z1124 u94 94),(R Z5220 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),(R Z5685 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6688,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4934 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1347,(R Z5351 u127 127),Z1347,Z1347⟩,⟨Z2196,(R (R Z5785 u117 117) u127 127),Z2196,Z2196⟩,⟨Z3427,Z7005,Z3427,Z3427⟩⟩,⟨⟨Z626,(R (R Z5032 u109 109) u117 117),Z626,Z626⟩,⟨Z1623,(R (R Z5451 u91 91) u120 120),Z1623,Z1623⟩,⟨Z2401,(R Z5864 u117 117),Z2401,Z2401⟩,⟨Z3658,(R Z7153 u74 74),Z3658,Z3658⟩⟩,⟨⟨Z884,(R Z5122 u84 84),Z884,Z884⟩,⟨Z1823,(R Z5541 u127 127),Z1823,Z1823⟩,⟨Z2656,(R Z6296 u80 80),Z2656,Z2656⟩,⟨Z3864,(R Z7440 u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4619 u127 127),Z7759,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u71 Z1161 71),Z5261,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2042,Z5711,Z2042,Z2042⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6898 u74 74),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4956 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1405,(R Z5382 u109 109),Z1405,Z1405⟩,⟨Z2232,Z5802,Z2232,Z2232⟩,⟨Z3505,(R Z7063 u74 74),Z3505,Z3505⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5054 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R (R Z5472 u91 91) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2452 u127 127),Z6056,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3713,(R Z7201 u80 80),Z3713,Z3713⟩⟩,⟨⟨Z940,(R Z5155 u84 84),Z940,Z940⟩,⟨(R u68 Z1859 68),(R Z5577 u117 117),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u126 Z2815 126),Z6384,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4147 u84 84),(R Z7485 u80 80),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4707 u127 127),Z7845,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1205,(R Z5285 u109 109),Z1205,Z1205⟩,⟨Z2078,(R Z5746 u127 127),Z2078,Z2078⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6926,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4983 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5409 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2252 12),(R (R Z5820 u109 109) u120 120),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3550,(R Z7088 u74 74),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z725 7),(R Z5071 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,(R (R Z5490 u91 91) u117 117),Z1746,Z1746⟩,⟨(R u57 Z2509 57),(R Z6140 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3759,Z7243,Z3759,Z3759⟩⟩,⟨⟨Z1038,(R (R Z5175 u84 84) u120 120),Z1038,Z1038⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5625 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6472,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4283 u109 109),Z7548,(R Z4283 u109 109),(R Z4283 u109 109)⟩⟩⟩,⟨⟨⟨Z271,(R Z4911 u84 84),Z271,Z271⟩,⟨(R u121 Z1279 121),(R Z5315 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u109 109),(R (R Z5764 u109 109) u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3326,Z6965,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z549 12),Z5012,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1566,(R (R Z5427 u91 91) u117 117),Z1566,Z1566⟩,⟨Z2285,(R Z5844 u120 120),Z2285,Z2285⟩,⟨Z3595,(R Z7120 u74 74),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5093 u84 84) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,Z5509,Z1773,Z1773⟩,⟨(R u116 Z2599 116),Z6224,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3806,Z7289,Z3806,Z3806⟩⟩,⟨⟨Z1088,Z5194,Z1088,Z1088⟩,⟨Z1966,(R (R Z5651 u120 120) u127 127),Z1966,Z1966⟩,⟨(R u121 Z2952 121),Z6580,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4369,Z7601,Z4369,Z4369⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4539 u117 117),Z7734,(R u65 Z28 65)⟩,⟨Z1129,Z5229,Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R Z5692 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),(R (R Z6886 u74 74) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4942,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1365,Z5361,Z1365,Z1365⟩,⟨Z2212,(R Z5789 u109 109),Z2212,Z2212⟩,⟨Z3439,(R Z7040 u74 74),Z3439,Z3439⟩⟩,⟨⟨Z646,Z5037,Z646,Z646⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5459 u91 91),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2412,(R Z5868 u127 127),Z2412,Z2412⟩,⟨Z3671,(R Z7162 u74 74),Z3671,Z3671⟩⟩,⟨⟨Z907,(R (R Z5126 u84 84) u127 127),Z907,Z907⟩,⟨(R (R Z1844 u4 4) u52 52),(R Z5551 u109 109),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u116 Z2700 116),(R Z6312 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3881,(R Z7448 u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4636 u109 109) u117 117),Z7772,(R u65 Z68 65)⟩,⟨(R u71 Z1169 71),Z5271,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,(R Z5721 u117 117),Z2052,Z2052⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6905,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4961 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u12 Z1410 12),(R Z5387 u120 120),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2238,(R Z5806 u127 127),Z2238,Z2238⟩,⟨Z3512,(R (R Z7072 u74 74) u80 80),Z3512,Z3512⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z5058 u84 84) u91 91),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1712,(R Z5476 u91 91),Z1712,Z1712⟩,⟨Z2461,Z6080,Z2461,Z2461⟩,⟨Z3719,Z7212,Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5162 u84 84) u120 120),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u116 (R u68 Z1863 68) 116),(R (R Z5583 u117 117) u127 127),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨Z2825,Z6410,Z2825,Z2825⟩,⟨(R Z4167 u84 84),Z7506,(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4720 u117 117) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5294 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2082 u120 120),(R Z5752 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6935 u80 80),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4988 u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1485,(R Z5415 u120 120),Z1485,Z1485⟩,⟨(R u12 Z2257 12),(R (R Z5828 u109 109) u117 117),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3566,(R Z7094 u74 74),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z748 71),(R Z5076 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,(R (R Z5496 u91 91) u120 120),Z1753,Z1753⟩,⟨(R u121 Z2541 121),(R Z6168 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3776,Z7250,Z3776,Z3776⟩⟩,⟨⟨Z1049,(R (R Z5180 u84 84) u120 120),Z1049,Z1049⟩,⟨Z1925,(R Z5630 u109 109),Z1925,Z1925⟩,⟨(R u64 Z2898 64),Z6492,(R u64 Z2898 64),(R u64 Z2898 64)⟩,⟨(R Z4311 u127 127),Z7561,(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨Z291,(R Z4916 u84 84),Z291,Z291⟩,⟨Z1302,(R (R Z5319 u91 91) u109 109),Z1302,Z1302⟩,⟨(R (R Z2159 u46 46) u58 58),Z5768,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3339,Z6975,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z558 12),(R Z5017 u117 117),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1581,(R Z5431 u91 91),Z1581,Z1581⟩,⟨Z2310,(R Z5850 u120 120),Z2310,Z2310⟩,⟨Z3620,(R Z7129 u74 74),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5097 u84 84) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,(R Z5513 u109 109),Z1791,Z1791⟩,⟨Z2632,Z6244,Z2632,Z2632⟩,⟨Z3823,(R Z7299 u80 80),Z3823,Z3823⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5198,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1973,Z5663,Z1973,Z1973⟩,⟨(R u121 Z2956 121),Z6600,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4408 u117 117),Z7627,(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4465 u127 127),Z7675,(R u1 Z12 1)⟩,⟨Z1109,(R Z5209 u91 91),Z1109,Z1109⟩,⟨(R u7 Z1981 7),Z5673,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),Z6656,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z297,Z4923,Z297,Z297⟩,⟨(R (R Z1314 u30 30) u58 58),Z5327,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2185 u74 74),(R Z5776 u120 120),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3382,Z6986,Z3382,Z3382⟩⟩,⟨⟨(R u12 (R Z572 u4 4) 12),Z5022,(R u12 (R Z572 u4 4) 12),(R u12 (R Z572 u4 4) 12)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5437 u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5856 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3644,(R Z7137 u74 74),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z854 65),(R Z5102 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1814 u67 67),(R Z5518 u120 120),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u116 Z2642 116),Z6264,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3837,(R Z7407 u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4559 u109 109),Z7742,(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1141 7),Z5238,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R Z5699 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),(R Z6891 u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4948 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1398,(R Z5374 u109 109),Z1398,Z1398⟩,⟨Z2221,(R Z5794 u109 109),Z2221,Z2221⟩,⟨Z3454,(R Z7049 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z652,Z5045,Z652,Z652⟩,⟨(R u1 Z1663 1),(R Z5464 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2427,(R Z6030 u74 74),Z2427,Z2427⟩,⟨Z3690,(R Z7169 u74 74),Z3690,Z3690⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z5147 u84 84) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u116 Z1850 116),(R (R Z5563 u109 109) u120 120),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),(R Z6340 u80 80),(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,⟨(R Z4091 u109 109),(R Z7457 u80 80),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z4667,Z7788,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1177,(R Z5277 u109 109),Z1177,Z1177⟩,⟨Z2058,(R Z5730 u109 109),Z2058,Z2058⟩,⟨(R u126 Z3207 126),Z6913,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4966,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u91 91),(R Z5395 u109 109),(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R (R Z1441 u76 76) u84 84) u91 91)⟩,⟨Z2243,(R (R Z5813 u117 117) u127 127),Z2243,Z2243⟩,⟨Z3531,(R (R Z7078 u74 74) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z713 7),(R Z5064 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1725,(R (R Z5481 u91 91) u109 109),Z1725,Z1725⟩,⟨Z2482,(R (R Z6112 u74 74) u80 80),Z2482,Z2482⟩,⟨Z3737,Z7223,Z3737,Z3737⟩⟩,⟨⟨Z981,(R (R Z5167 u84 84) u109 109),Z981,Z981⟩,⟨Z1885,(R Z5595 u120 120),Z1885,Z1885⟩,⟨Z2836,Z6432,Z2836,Z2836⟩,⟨Z4231,Z7522,Z4231,Z4231⟩⟩⟩,⟨⟨⟨Z259,(R Z4729 u127 127),Z259,Z259⟩,⟨Z1235,(R Z5304 u120 120),Z1235,Z1235⟩,⟨(R u57 Z2100 57),(R Z5757 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6941 u80 80),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u12 Z503 12),Z5005,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1498 u94 94),(R Z5420 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2271,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2271,Z2271⟩,⟨Z3574,(R Z7100 u74 74),Z3574,Z3574⟩⟩,⟨⟨Z773,(R (R Z5085 u84 84) u120 120),Z773,Z773⟩,⟨Z1758,(R (R Z5502 u91 91) u127 127),Z1758,Z1758⟩,⟨Z2560,Z6188,Z2560,Z2560⟩,⟨Z3784,Z7264,Z3784,Z3784⟩⟩,⟨⟨(R Z1073 u117 117),(R (R (R Z5187 u84 84) u117 117) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1946 u46 46),(R Z5640 u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2945 57),Z6516,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4328 u91 91),Z7589,(R Z4328 u91 91),(R Z4328 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4483 u109 109),Z7693,(R u1 Z16 1)⟩,⟨Z1118,(R Z5216 u91 91),Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R Z5680 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6672,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4930,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5345,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2189,(R Z5782 u127 127),Z2189,Z2189⟩,⟨Z3388,Z6995,Z3388,Z3388⟩⟩,⟨⟨Z620,Z5027,Z620,Z620⟩,⟨Z1612,(R Z5441 u91 91),Z1612,Z1612⟩,⟨(R u126 Z2391 126),(R (R Z5861 u120 120) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3651,(R Z7146 u74 74),Z3651,Z3651⟩⟩,⟨⟨Z877,(R Z5118 u84 84),Z877,Z877⟩,⟨Z1818,(R Z5534 u109 109),Z1818,Z1818⟩,⟨(R u116 Z2647 116),Z6280,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3858,(R Z7436 u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4591 u109 109),Z7751,(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),Z5245,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2024,(R Z5705 u120 120),Z2024,Z2024⟩,⟨(R u121 Z3047 121),(R Z6895 u74 74),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4952 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u12 Z1402 12),(R Z5379 u120 120),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2226,(R Z5798 u117 117),Z2226,Z2226⟩,⟨Z3472,(R Z7059 u74 74),Z3472,Z3472⟩⟩,⟨⟨Z663,(R Z5050 u127 127),Z663,Z663⟩,⟨(R u65 Z1692 65),(R (R Z5469 u91 91) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2449 u109 109),(R Z6044 u80 80),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3708,(R Z7193 u80 80),Z3708,Z3708⟩⟩,⟨⟨Z921,(R Z5151 u84 84),Z921,Z921⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z5574 u120 120),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6368,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4123 u84 84),(R Z7474 u80 80),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R Z4683 u120 120),Z7823,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1197,(R Z5282 u120 120),Z1197,Z1197⟩,⟨Z2071,(R Z5737 u127 127),Z2071,Z2071⟩,⟨(R u64 Z3220 64),Z6923,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4976 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R Z5402 u127 127),Z1447,Z1447⟩,⟨Z2247,(R Z5817 u109 109),Z2247,Z2247⟩,⟨Z3546,(R Z7085 u74 74),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z720 7),(R Z5068 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,(R (R Z5486 u91 91) u109 109),Z1734,Z1734⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6130 u74 74),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3754,Z7239,Z3754,Z3754⟩⟩,⟨⟨(R (R Z996 u4 4) u52 52),(R (R (R Z5171 u84 84) u109 109) u127 127),(R (R Z996 u4 4) u52 52),(R (R Z996 u4 4) u52 52)⟩,⟨Z1897,(R Z5616 u127 127),Z1897,Z1897⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6460,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R Z4251 u127 127),Z7535,(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨Z268,(R Z4905 u84 84),Z268,Z268⟩,⟨(R u121 Z1268 121),(R Z5310 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),(R Z5761 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,Z6955,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u91 91),(R Z5009 u120 120),(R (R (R Z543 u67 67) u76 76) u91 91),(R (R (R Z543 u67 67) u76 76) u91 91)⟩,⟨Z1557,(R Z5424 u91 91),Z1557,Z1557⟩,⟨Z2279,Z5838,Z2279,Z2279⟩,⟨Z3591,(R Z7113 u74 74),Z3591,Z3591⟩⟩,⟨⟨Z782,(R (R Z5090 u84 84) u91 91),Z782,Z782⟩,⟨Z1763,(R (R Z5506 u91 91) u120 120),Z1763,Z1763⟩,⟨(R (R Z2585 u54 54) u58 58),Z6208,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3801,Z7280,Z3801,Z3801⟩⟩,⟨⟨Z1077,(R (R (R Z5191 u84 84) u120 120) u127 127),Z1077,Z1077⟩,⟨Z1961,(R (R Z5647 u117 117) u120 120),Z1961,Z1961⟩,⟨(R u121 Z2949 121),Z6556,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4343 u91 91),Z7593,(R Z4343 u91 91),(R Z4343 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4523 u109 109),Z7727,(R u65 Z21 65)⟩,⟨(R Z1126 u94 94),(R (R Z5221 u91 91) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),(R (R Z5686 u109 109) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,Z6708,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z320 71),(R Z4937 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,Z5353,Z1358,Z1358⟩,⟨Z2198,(R Z5786 u120 120),Z2198,Z2198⟩,⟨Z3428,Z7023,Z3428,Z3428⟩⟩,⟨⟨Z628,(R (R Z5033 u109 109) u120 120),Z628,Z628⟩,⟨(R u64 Z1626 64),(R Z5452 u91 91),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2402,(R (R Z5865 u117 117) u127 127),Z2402,Z2402⟩,⟨Z3663,(R Z7154 u74 74),Z3663,Z3663⟩⟩,⟨⟨Z895,(R (R Z5123 u84 84) u117 117),Z895,Z895⟩,⟨Z1829,(R Z5547 u117 117),Z1829,Z1829⟩,⟨Z2665,(R Z6300 u80 80),Z2665,Z2665⟩,⟨Z3866,(R Z7444 u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4623 u109 109),Z7765,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u71 Z1163 71),(R Z5265 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2043,(R Z5714 u120 120),Z2043,Z2043⟩,⟨(R u116 Z3106 116),(R Z6900 u74 74),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4957 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u12 Z1406 12),Z5384,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2233,(R Z5803 u117 117),Z2233,Z2233⟩,⟨Z3506,(R Z7064 u74 74),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R (R Z5055 u120 120) u127 127),(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨(R u65 Z1700 65),(R (R Z5473 u91 91) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6060,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3715,Z7203,Z3715,Z3715⟩⟩,⟨⟨Z943,(R (R Z5156 u84 84) u127 127),Z943,Z943⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z5578 u120 120),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u126 Z2816 126),Z6400,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4149 u84 84),Z7491,(R Z4149 u84 84),(R Z4149 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4711 u117 117) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1206,(R (R Z5289 u109 109) u120 120),Z1206,Z1206⟩,⟨(R Z2079 u120 120),(R (R Z5749 u117 117) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6927,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R Z436 u74 74),Z4985,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5411 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2253,(R (R Z5822 u109 109) u127 127),Z2253,Z2253⟩,⟨Z3551,(R Z7090 u74 74),Z3551,Z3551⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5072 u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1749,(R (R Z5491 u91 91) u120 120),Z1749,Z1749⟩,⟨(R u57 Z2512 57),(R Z6152 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3760,Z7244,Z3760,Z3760⟩⟩,⟨⟨Z1041,(R (R Z5177 u84 84) u127 127),Z1041,Z1041⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5626 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u64 Z2886 64),Z6476,(R u64 Z2886 64),(R u64 Z2886 64)⟩,⟨Z4291,Z7549,Z4291,Z4291⟩⟩⟩,⟨⟨⟨Z284,(R (R Z4913 u84 84) u109 109),Z284,Z284⟩,⟨(R u121 Z1280 121),(R Z5316 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2145,(R (R Z5765 u109 109) u120 120),Z2145,Z2145⟩,⟨Z3328,Z6967,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z550 12),(R Z5013 u109 109),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1574,(R (R Z5428 u91 91) u120 120),Z1574,Z1574⟩,⟨(R Z2290 u76 76),(R Z5846 u127 127),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3596,(R Z7123 u74 74),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5094 u84 84) u91 91) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,Z5510,Z1787,Z1787⟩,⟨(R u116 Z2602 116),Z6232,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3808,(R Z7294 u80 80),Z3808,Z3808⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5195,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1969,(R Z5652 u127 127),Z1969,Z1969⟩,⟨(R u121 Z2953 121),Z6584,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4383,Z7608,Z4383,Z4383⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4543 u120 120),Z7736,(R u65 Z29 65)⟩,⟨(R u7 Z1132 7),(R Z5231 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R Z5695 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),(R Z6887 u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4943,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1394,(R Z5362 u127 127),Z1394,Z1394⟩,⟨Z2213,(R Z5790 u109 109),Z2213,Z2213⟩,⟨Z3443,(R Z7042 u74 74),Z3443,Z3443⟩⟩,⟨⟨(R Z647 u109 109),(R Z5039 u120 120),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5460 u91 91) u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2413,(R (R Z5869 u117 117) u120 120),Z2413,Z2413⟩,⟨Z3674,(R Z7163 u74 74),Z3674,Z3674⟩⟩,⟨⟨Z908,(R (R Z5130 u84 84) u109 109),Z908,Z908⟩,⟨Z1846,(R Z5555 u117 117),Z1846,Z1846⟩,⟨(R u116 Z2706 116),(R Z6316 u80 80),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨(R Z4063 u91 91),(R Z7449 u80 80),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4639 u109 109) u120 120),Z7777,(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),(R Z5273 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2053,Z5723,Z2053,Z2053⟩,⟨(R u126 Z3197 126),Z6906,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4962 u91 91) u117 117),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u12 Z1411 12),(R Z5389 u127 127),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2239,(R Z5808 u120 120),Z2239,Z2239⟩,⟨Z3519,(R (R Z7073 u74 74) u80 80),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R Z5059 u84 84),(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨Z1713,(R (R Z5477 u91 91) u117 117),Z1713,Z1713⟩,⟨(R u64 Z2462 64),Z6092,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3721,Z7217,Z3721,Z3721⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z5163 u84 84),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u116 (R u68 Z1864 68) 116),(R Z5584 u120 120),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨Z2826,Z6412,Z2826,Z2826⟩,⟨(R (R Z4176 u84 84) u117 117),Z7508,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4723 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5295 u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2083,(R Z5753 u109 109),Z2083,Z2083⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6936 u80 80),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z459,(R Z4990 u127 127),Z459,Z459⟩,⟨Z1487,(R (R Z5416 u120 120) u127 127),Z1487,Z1487⟩,⟨(R u12 Z2258 12),(R (R Z5829 u109 109) u120 120),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3568,(R Z7096 u74 74),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z749 71),(R Z5078 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,(R Z5497 u91 91),Z1754,Z1754⟩,⟨(R u121 Z2542 121),Z6172,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3778,Z7252,Z3778,Z3778⟩⟩,⟨⟨Z1051,(R (R Z5182 u84 84) u127 127),Z1051,Z1051⟩,⟨Z1928,(R (R Z5631 u109 109) u127 127),Z1928,Z1928⟩,⟨(R (R Z2901 u52 52) u54 54),Z6496,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩,⟨(R Z4313 u91 91),Z7563,(R Z4313 u91 91),(R Z4313 u91 91)⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4917 u84 84) u117 117),Z293,Z293⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5321 u91 91),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5769,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3372,Z6976,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z559 12),(R Z5018 u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1582,(R Z5433 u91 91),Z1582,Z1582⟩,⟨Z2313,(R (R Z5851 u120 120) u127 127),Z2313,Z2313⟩,⟨Z3632,(R Z7130 u74 74),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5098 u84 84) u91 91) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1796,Z5514,Z1796,Z1796⟩,⟨(R Z2634 u52 52),Z6248,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3829,(R Z7300 u80 80),Z3829,Z3829⟩⟩,⟨⟨Z1103,Z5199,Z1103,Z1103⟩,⟨Z1974,Z5665,Z1974,Z1974⟩,⟨(R u121 Z2957 121),Z6632,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4411 u120 120),Z7634,(R Z4411 u120 120),(R Z4411 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4467 u127 127),Z7688,(R u1 Z13 1)⟩,⟨Z1112,(R Z5211 u91 91),Z1112,Z1112⟩,⟨(R u7 Z1984 7),(R Z5676 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z6658,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z298,Z4927,Z298,Z298⟩,⟨Z1316,(R Z5336 u117 117),Z1316,Z1316⟩,⟨(R Z2186 u74 74),Z5777,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3384,Z6988,Z3384,Z3384⟩⟩,⟨⟨Z599,Z5023,Z599,Z599⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5438 u91 91),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u126 Z2386 126),(R (R Z5857 u117 117) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3645,(R Z7138 u74 74),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5111 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1815 u67 67),Z5519,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u116 Z2644 116),Z6268,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3840,(R Z7413 u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z35,Z4567,Z7743,Z35⟩,⟨(R u7 Z1143 7),(R Z5239 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R Z5701 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),(R Z6892 u74 74),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4949 u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1399,Z5376,Z1399,Z1399⟩,⟨Z2222,(R (R Z5795 u109 109) u127 127),Z2222,Z2222⟩,⟨Z3456,(R Z7050 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z653,(R Z5046 u127 127),Z653,Z653⟩,⟨(R u1 Z1666 1),(R (R Z5465 u91 91) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2432,(R Z6032 u74 74),Z2432,Z2432⟩,⟨Z3691,Z7174,Z3691,Z3691⟩⟩,⟨⟨(R Z913 u84 84),(R Z5148 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u68 Z1851 68),(R (R Z5565 u109 109) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2735,(R Z6348 u80 80),Z2735,Z2735⟩,⟨(R Z4105 u117 117),(R Z7458 u80 80),(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R Z4669 u127 127),Z7791,(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1182,Z5278,Z1182,Z1182⟩,⟨Z2061,(R (R Z5731 u109 109) u127 127),Z2061,Z2061⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6919,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u1 Z395 1),Z4968,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R Z5396 u109 109) u127 127),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨Z2244,(R Z5814 u120 120),Z2244,Z2244⟩,⟨Z3533,(R Z7082 u74 74),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5065 u84 84) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R (R Z5483 u91 91) u109 109),Z1726,Z1726⟩,⟨Z2485,(R Z6116 u74 74),Z2485,Z2485⟩,⟨Z3738,Z7227,Z3738,Z3738⟩⟩,⟨⟨(R Z992 u52 52),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1888,(R Z5597 u127 127),Z1888,Z1888⟩,⟨Z2839,Z6440,Z2839,Z2839⟩,⟨(R Z4239 u117 117),Z7523,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨Z262,(R Z4731 u127 127),Z262,Z262⟩,⟨(R u57 Z1239 57),(R (R Z5307 u117 117) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2102 57),(R Z5758 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3317,(R Z6942 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z519,Z5006,Z519,Z519⟩,⟨Z1499,(R Z5421 u91 91),Z1499,Z1499⟩,⟨Z2273,(R (R Z5835 u109 109) u120 120),Z2273,Z2273⟩,⟨Z3575,(R Z7102 u74 74),Z3575,Z3575⟩⟩,⟨⟨Z774,(R (R Z5087 u84 84) u127 127),Z774,Z774⟩,⟨Z1759,(R (R (R Z5503 u91 91) u117 117) u120 120),Z1759,Z1759⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6192,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3786,Z7266,Z3786,Z3786⟩⟩,⟨⟨(R Z1074 u117 117),(R (R Z5188 u84 84) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5642 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z6524,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4331 u91 91),Z7590,(R Z4331 u91 91),(R Z4331 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4485,Z7698,(R u1 Z17 1)⟩,⟨Z1121,(R (R Z5218 u91 91) u117 117),Z1121,Z1121⟩,⟨(R u7 Z1992 7),(R (R Z5683 u109 109) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6676,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4931,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5346,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2191,(R (R Z5783 u117 117) u120 120),Z2191,Z2191⟩,⟨Z3390,Z6997,Z3390,Z3390⟩⟩,⟨⟨Z621,(R Z5029 u109 109),Z621,Z621⟩,⟨Z1614,(R (R Z5442 u91 91) u127 127),Z1614,Z1614⟩,⟨(R u126 Z2393 126),(R Z5862 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3654,(R Z7147 u74 74),Z3654,Z3654⟩⟩,⟨⟨Z879,(R Z5120 u84 84),Z879,Z879⟩,⟨Z1819,Z5537,Z1819,Z1819⟩,⟨(R u116 Z2649 116),Z6284,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3859,(R Z7437 u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4595,Z7753,(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),(R Z5246 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R (R Z5706 u120 120) u127 127),Z2030,Z2030⟩,⟨(R u121 Z3058 121),(R Z6896 u74 74),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4953 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1403,Z5380,Z1403,Z1403⟩,⟨Z2228,(R Z5799 u120 120),Z2228,Z2228⟩,⟨Z3501,(R Z7060 u74 74),Z3501,Z3501⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5051 u117 117) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R (R Z5470 u91 91) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6048,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3710,(R Z7197 u80 80),Z3710,Z3710⟩⟩,⟨⟨Z926,(R Z5152 u84 84),Z926,Z926⟩,⟨(R u116 Z1856 116),Z5575,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6372,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4124 u84 84),(R Z7479 u80 80),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R Z4691 u127 127),Z7833,(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1200,Z5283,Z1200,Z1200⟩,⟨Z2074,Z5741,Z2074,Z2074⟩,⟨(R u64 Z3221 64),Z6924,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4978 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1458,(R Z5405 u120 120),Z1458,Z1458⟩,⟨(R u12 Z2249 12),(R Z5818 u109 109),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3547,(R Z7086 u74 74),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5069 u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,(R (R (R Z5487 u91 91) u109 109) u127 127),Z1741,Z1741⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6132 u74 74),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3756,Z7240,Z3756,Z3756⟩⟩,⟨⟨Z1023,(R Z5172 u84 84),Z1023,Z1023⟩,⟨(R Z1919 u109 109),(R Z5622 u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6464,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4275,Z7542,Z4275,Z4275⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4906 u84 84) u91 91),Z269,Z269⟩,⟨(R u121 Z1270 121),(R (R Z5311 u120 120) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),(R Z5762 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3323,Z6956,Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u91 91),Z5010,(R (R (R Z544 u67 67) u76 76) u91 91),(R (R (R Z544 u67 67) u76 76) u91 91)⟩,⟨Z1560,(R Z5425 u91 91),Z1560,Z1560⟩,⟨Z2280,(R Z5840 u120 120),Z2280,Z2280⟩,⟨Z3593,(R Z7117 u74 74),Z3593,Z3593⟩⟩,⟨⟨Z811,(R (R Z5091 u84 84) u91 91),Z811,Z811⟩,⟨Z1764,(R (R (R Z5507 u91 91) u120 120) u127 127),Z1764,Z1764⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6212,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3803,Z7283,Z3803,Z3803⟩⟩,⟨⟨Z1079,(R (R Z5192 u84 84) u127 127),Z1079,Z1079⟩,⟨Z1962,(R (R Z5649 u117 117) u127 127),Z1962,Z1962⟩,⟨(R u121 Z2950 121),Z6568,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4356 u91 91) u117 117),Z7594,(R (R Z4356 u91 91) u117 117),(R (R Z4356 u91 91) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4524 u109 109),Z7729,(R u65 Z22 65)⟩,⟨(R Z1127 u94 94),Z5222,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),Z5688,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),(R Z6884 u74 74),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4940,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1363,(R Z5355 u109 109),Z1363,Z1363⟩,⟨Z2207,(R (R Z5787 u120 120) u127 127),Z2207,Z2207⟩,⟨Z3433,Z7024,Z3433,Z3433⟩⟩,⟨⟨Z631,(R (R Z5035 u109 109) u127 127),Z631,Z631⟩,⟨Z1637,(R (R Z5453 u91 91) u127 127),Z1637,Z1637⟩,⟨Z2404,(R Z5866 u120 120),Z2404,Z2404⟩,⟨Z3666,(R Z7155 u74 74),Z3666,Z3666⟩⟩,⟨⟨Z897,(R (R Z5124 u84 84) u120 120),Z897,Z897⟩,⟨(R (R Z1842 u4 4) u52 52),(R Z5548 u120 120),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R u116 Z2694 116),(R Z6304 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3868,(R Z7445 u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4627 u109 109),Z7769,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u71 Z1165 71),Z5268,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,Z5715,Z2044,Z2044⟩,⟨(R u116 Z3117 116),Z6903,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4959 u91 91),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u12 Z1408 12),Z5385,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2236,(R Z5804 u120 120),Z2236,Z2236⟩,⟨Z3508,(R (R Z7068 u74 74) u80 80),Z3508,Z3508⟩⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R Z5056 u127 127),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨(R u65 Z1701 65),(R Z5474 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,Z6068,Z2454,Z2454⟩,⟨Z3716,Z7204,Z3716,Z3716⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5157 u84 84) u109 109),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u116 Z1861 116),(R Z5580 u127 127),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u126 Z2818 126),Z6404,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4151 u84 84),Z7497,(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4716 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1207,(R Z5290 u109 109),Z1207,Z1207⟩,⟨(R Z2080 u120 120),(R Z5750 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6928,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u12 Z452 12),Z4986,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5412 u117 117) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u12 Z2255 12),(R (R Z5825 u109 109) u120 120),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3563,(R Z7091 u74 74),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5073 u84 84) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1750,(R (R Z5493 u91 91) u127 127),Z1750,Z1750⟩,⟨(R u57 Z2518 57),(R Z6156 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3763,Z7248,Z3763,Z3763⟩⟩,⟨⟨Z1044,(R Z5178 u84 84),Z1044,Z1044⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5628 u109 109) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u64 Z2887 64),Z6480,(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨(R Z4303 u120 120),Z7557,(R Z4303 u120 120),(R Z4303 u120 120)⟩⟩⟩,⟨⟨⟨Z287,(R Z4914 u84 84),Z287,Z287⟩,⟨(R Z1282 u91 91),(R Z5317 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2151,(R Z5766 u109 109),Z2151,Z2151⟩,⟨Z3335,Z6973,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z552 12),Z5015,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1577,(R Z5429 u91 91),Z1577,Z1577⟩,⟨(R Z2292 u76 76),(R (R Z5847 u117 117) u120 120),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3610,(R Z7124 u74 74),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5095 u84 84) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z5511,Z1788,Z1788⟩,⟨Z2611,(R Z6236 u80 80),Z2611,Z2611⟩,⟨Z3809,(R Z7297 u80 80),Z3809,Z3809⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5196,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1971,(R Z5660 u120 120),Z1971,Z1971⟩,⟨(R u121 Z2954 121),Z6588,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4387,Z7614,Z4387,Z4387⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4548,Z7737,(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),(R Z5234 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),Z5696,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3029 57),(R Z6888 u74 74),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4944 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1395,Z5363,Z1395,Z1395⟩,⟨Z2216,(R Z5791 u109 109),Z2216,Z2216⟩,⟨Z3445,(R Z7043 u74 74),Z3445,Z3445⟩⟩,⟨⟨(R Z649 u109 109),Z5040,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5461 u91 91) u120 120),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2414,(R (R (R Z5870 u117 117) u120 120) u127 127),Z2414,Z2414⟩,⟨Z3675,(R Z7164 u74 74),Z3675,Z3675⟩⟩,⟨⟨Z909,(R (R Z5135 u84 84) u120 120),Z909,Z909⟩,⟨(R u116 Z1847 116),(R Z5558 u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z6324 u80 80),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,⟨Z4069,(R Z7450 u80 80),Z4069,Z4069⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4644 u109 109),Z7778,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5274 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2054,(R Z5724 u127 127),Z2054,Z2054⟩,⟨(R u126 Z3198 126),Z6909,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z4963 u91 91) u120 120),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1412,(R Z5390 u109 109),Z1412,Z1412⟩,⟨Z2240,(R Z5810 u127 127),Z2240,Z2240⟩,⟨Z3522,(R (R Z7074 u74 74) u80 80),Z3522,Z3522⟩⟩,⟨⟨Z705,(R Z5060 u84 84),Z705,Z705⟩,⟨Z1720,(R (R Z5478 u91 91) u120 120),Z1720,Z1720⟩,⟨Z2463,Z6100,Z2463,Z2463⟩,⟨Z3722,Z7219,Z3722,Z3722⟩⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R Z5164 u84 84) u127 127),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1871,(R (R Z5585 u120 120) u127 127),Z1871,Z1871⟩,⟨Z2827,Z6416,Z2827,Z2827⟩,⟨(R (R Z4179 u84 84) u120 120),Z7512,(R (R Z4179 u84 84) u120 120),(R (R Z4179 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4724 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5297 u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2086 57),Z5754,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6937 u80 80),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z493,Z4992,Z493,Z493⟩,⟨(R Z1495 u94 94),(R Z5417 u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u12 Z2260 12),(R (R Z5831 u109 109) u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3569,(R Z7097 u74 74),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z751 71),(R Z5079 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,(R (R Z5498 u91 91) u127 127),Z1755,Z1755⟩,⟨(R u121 Z2547 121),(R Z6176 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3780,Z7253,Z3780,Z3780⟩⟩,⟨⟨Z1054,(R (R Z5183 u84 84) u117 117),Z1054,Z1054⟩,⟨Z1931,Z5632,Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z6500,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4315 u91 91),Z7568,(R Z4315 u91 91),(R Z4315 u91 91)⟩⟩⟩,⟨⟨⟨Z294,(R (R Z4918 u84 84) u120 120),Z294,Z294⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5323 u91 91) u117 117),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5771 u120 120),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3373,Z6977,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z565 12),Z5019,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5434 u91 91),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5852 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3633,(R Z7132 u74 74),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5099 u84 84) u91 91) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,Z5515,Z1799,Z1799⟩,⟨(R Z2635 u52 52),Z6252,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3830,(R Z7302 u80 80),Z3830,Z3830⟩⟩,⟨⟨Z1105,(R Z5205 u120 120),Z1105,Z1105⟩,⟨Z1975,(R Z5669 u120 120),Z1975,Z1975⟩,⟨(R u121 Z2958 121),Z6636,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4416,Z7637,Z4416,Z4416⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4475,Z7689,(R u1 Z14 1)⟩,⟨Z1114,(R Z5212 u91 91),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z5677 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),Z6660,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4928,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1336 u94 94),(R Z5339 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2187 u74 74),(R Z5778 u127 127),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3385,Z6992,Z3385,Z3385⟩⟩,⟨⟨Z609,Z5024,Z609,Z609⟩,⟨Z1606,(R (R Z5439 u91 91) u117 117),Z1606,Z1606⟩,⟨(R u126 Z2388 126),(R (R Z5859 u117 117) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3647,(R Z7140 u74 74),Z3647,Z3647⟩⟩,⟨⟨Z864,(R Z5115 u84 84),Z864,Z864⟩,⟨(R Z1816 u67 67),(R Z5520 u127 127),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R u116 Z2645 116),Z6272,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3841,(R Z7418 u80 80),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4579 u120 120),Z7747,(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),Z5241,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R (R Z5702 u117 117) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),(R Z6893 u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z334,Z4950,Z334,Z334⟩,⟨(R u12 Z1400 12),Z5377,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2223,Z5796,Z2223,Z2223⟩,⟨Z3458,(R Z7055 u74 74),Z3458,Z3458⟩⟩,⟨⟨Z654,(R Z5047 u117 117),Z654,Z654⟩,⟨(R u1 Z1672 1),(R Z5467 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2434,Z6036,Z2434,Z2434⟩,⟨Z3696,(R Z7189 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z5149 u84 84) u109 109),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u116 Z1852 116),(R Z5568 u117 117),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6352,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4116,(R Z7462 u80 80),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4671 u127 127),Z7793,(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1193,Z5279,Z1193,Z1193⟩,⟨Z2067,Z5733,Z2067,Z2067⟩,⟨(R u64 Z3217 64),Z6920,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4971 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5399 u117 117),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2245,(R (R Z5815 u120 120) u127 127),Z2245,Z2245⟩,⟨Z3534,(R Z7083 u74 74),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z716 7),(R Z5066 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R (R (R Z5484 u91 91) u109 109) u117 117),Z1729,Z1729⟩,⟨(R Z2501 u128 128),(R Z6120 u74 74),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3739,Z7234,Z3739,Z3739⟩⟩,⟨⟨(R (R Z994 u4 4) u52 52),(R (R (R Z5169 u84 84) u109 109) u120 120),(R (R Z994 u4 4) u52 52),(R (R Z994 u4 4) u52 52)⟩,⟨Z1893,Z5601,Z1893,Z1893⟩,⟨Z2851,Z6448,Z2851,Z2851⟩,⟨(R Z4243 u120 120),Z7524,(R Z4243 u120 120),(R Z4243 u120 120)⟩⟩⟩,⟨⟨⟨Z265,(R Z4732 u127 127),Z265,Z265⟩,⟨(R u57 Z1242 57),(R Z5308 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2112 121),Z5759,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3318,Z6950,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z5007,(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨Z1553,(R Z5422 u91 91),Z1553,Z1553⟩,⟨Z2274,(R (R (R Z5836 u109 109) u120 120) u127 127),Z2274,Z2274⟩,⟨Z3579,(R Z7103 u74 74),Z3579,Z3579⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5088 u84 84) u91 91),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1760,(R (R Z5504 u91 91) u117 117),Z1760,Z1760⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6196,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3787,Z7267,Z3787,Z3787⟩⟩,⟨⟨(R Z1075 u117 117),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5644 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z6532,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4339 u91 91) u109 109),Z7591,(R (R Z4339 u91 91) u109 109),(R (R Z4339 u91 91) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4503 u120 120),Z7701,(R u1 Z18 1)⟩,⟨(R Z1123 u94 94),(R (R Z5219 u91 91) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),(R (R Z5684 u109 109) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6680,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4933 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1346,(R Z5349 u120 120),Z1346,Z1346⟩,⟨Z2194,(R Z5784 u117 117),Z2194,Z2194⟩,⟨Z3425,Z7003,Z3425,Z3425⟩⟩,⟨⟨Z625,(R Z5031 u109 109),Z625,Z625⟩,⟨(R u64 Z1616 64),(R (R Z5450 u91 91) u117 117),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u126 Z2394 126),(R (R Z5863 u117 117) u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3656,(R Z7148 u74 74),Z3656,Z3656⟩⟩,⟨⟨Z882,(R Z5121 u84 84),Z882,Z882⟩,⟨Z1820,(R Z5538 u117 117),Z1820,Z1820⟩,⟨Z2651,Z6292,Z2651,Z2651⟩,⟨Z3861,(R Z7439 u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4611 u120 120),Z7754,(R u1 Z45 1)⟩,⟨(R u71 Z1158 71),(R Z5257 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,(R Z5707 u127 127),Z2041,Z2041⟩,⟨Z3071,(R Z6897 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),(R Z4955 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u12 Z1404 12),(R Z5381 u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2230,(R Z5801 u127 127),Z2230,Z2230⟩,⟨Z3503,(R Z7061 u74 74),Z3503,Z3503⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5053 u117 117) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z5471 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6052,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3712,(R Z7198 u80 80),Z3712,Z3712⟩⟩,⟨⟨Z932,(R (R Z5154 u84 84) u120 120),Z932,Z932⟩,⟨(R u68 Z1857 68),(R Z5576 u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2745 u61 61),Z6380,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4143 u84 84),(R Z7483 u80 80),(R Z4143 u84 84),(R Z4143 u84 84)⟩⟩⟩,⟨⟨⟨Z194,(R Z4699 u120 120),Z7834,Z194⟩,⟨Z1203,(R Z5284 u127 127),Z1203,Z1203⟩,⟨(R Z2077 u120 120),(R Z5744 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3231,Z6925,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z430 65),Z4981,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R Z5407 u127 127),Z1461,Z1461⟩,⟨(R u12 Z2251 12),(R (R Z5819 u109 109) u117 117),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3548,(R Z7087 u74 74),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5070 u84 84) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,(R Z5488 u91 91),Z1743,Z1743⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6136 u74 74),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3758,Z7241,Z3758,Z3758⟩⟩,⟨⟨Z1032,(R Z5173 u84 84),Z1032,Z1032⟩,⟨(R Z1920 u117 117),(R Z5624 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6468,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4279,Z7543,Z4279,Z4279⟩⟩⟩,⟨⟨⟨Z270,(R Z4910 u84 84),Z270,Z270⟩,⟨(R u121 Z1271 121),(R Z5312 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),(R Z5763 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3324,Z6961,Z3324,Z3324⟩⟩,⟨⟨(R u12 Z547 12),(R Z5011 u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1564,(R Z5426 u91 91),Z1564,Z1564⟩,⟨Z2282,(R Z5842 u127 127),Z2282,Z2282⟩,⟨Z3594,(R Z7118 u74 74),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5092 u84 84) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R (R Z5508 u91 91) u127 127),Z1765,Z1765⟩,⟨(R u116 Z2598 116),Z6216,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3805,Z7287,Z3805,Z3805⟩⟩,⟨⟨Z1082,(R Z5193 u91 91),Z1082,Z1082⟩,⟨Z1963,(R Z5650 u120 120),Z1963,Z1963⟩,⟨(R u121 Z2951 121),Z6576,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4367 u91 91) u127 127),Z7596,(R (R Z4367 u91 91) u127 127),(R (R Z4367 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4531,Z7733,(R u65 Z23 65)⟩,⟨(R Z1128 u94 94),(R Z5227 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),(R Z5690 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),(R Z6885 u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4941,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1364,(R Z5360 u120 120),Z1364,Z1364⟩,⟨Z2210,(R Z5788 u127 127),Z2210,Z2210⟩,⟨Z3437,(R Z7039 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z637,Z5036,Z637,Z637⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5458 u91 91),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2407,(R (R Z5867 u120 120) u127 127),Z2407,Z2407⟩,⟨Z3670,(R Z7158 u74 74),Z3670,Z3670⟩⟩,⟨⟨Z899,(R Z5125 u84 84),Z899,Z899⟩,⟨(R (R Z1843 u4 4) u52 52),(R Z5550 u127 127),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u116 Z2695 116),(R Z6308 u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3875,(R Z7446 u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4635 u109 109) u117 117),Z7771,(R u65 Z67 65)⟩,⟨(R u71 Z1167 71),(R Z5269 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,Z5720,Z2047,Z2047⟩,⟨(R Z3120 u128 128),Z6904,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4960 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1409,(R Z5386 u117 117),Z1409,Z1409⟩,⟨Z2237,Z5805,Z2237,Z2237⟩,⟨Z3509,(R (R Z7069 u74 74) u80 80),Z3509,Z3509⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5057 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1703 65),(R Z5475 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,Z6076,Z2459,Z2459⟩,⟨Z3718,Z7211,Z3718,Z3718⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5158 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u68 Z1862 68),(R Z5582 u117 117),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6408,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R Z4163 u84 84),Z7503,(R Z4163 u84 84),(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4719 u117 117) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,Z5292,Z1222,Z1222⟩,⟨(R Z2081 u120 120),(R (R Z5751 u120 120) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6933 u80 80),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4987 u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1484,(R (R Z5414 u117 117) u127 127),Z1484,Z1484⟩,⟨Z2256,(R (R Z5827 u109 109) u127 127),Z2256,Z2256⟩,⟨Z3564,(R Z7092 u74 74),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z746 71),(R Z5075 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,(R (R Z5495 u91 91) u117 117),Z1752,Z1752⟩,⟨(R u121 Z2535 121),(R Z6160 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3775,Z7249,Z3775,Z3775⟩⟩,⟨⟨Z1046,(R (R Z5179 u84 84) u117 117),Z1046,Z1046⟩,⟨Z1924,(R (R Z5629 u109 109) u120 120),Z1924,Z1924⟩,⟨Z2888,Z6484,Z2888,Z2888⟩,⟨Z4308,Z7558,Z4308,Z4308⟩⟩⟩,⟨⟨⟨Z289,(R Z4915 u84 84),Z289,Z289⟩,⟨Z1288,(R Z5318 u91 91),Z1288,Z1288⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5767 u109 109) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3337,Z6974,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z553 12),Z5016,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1579,(R (R Z5430 u91 91) u127 127),Z1579,Z1579⟩,⟨(R Z2293 u76 76),(R (R Z5849 u117 117) u127 127),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3613,(R Z7128 u74 74),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5096 u84 84) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,Z5512,Z1790,Z1790⟩,⟨Z2613,Z6240,Z2613,Z2613⟩,⟨Z3820,(R Z7298 u80 80),Z3820,Z3820⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5197,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1972,Z5661,Z1972,Z1972⟩,⟨(R u121 Z2955 121),Z6592,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4391 u109 109),Z7623,(R Z4391 u109 109),(R Z4391 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4551 u127 127),Z7740,(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),Z5235,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R Z5697 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3030 57),(R Z6889 u74 74),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4946,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1396,Z5371,Z1396,Z1396⟩,⟨Z2217,(R (R Z5792 u109 109) u117 117),Z2217,Z2217⟩,⟨Z3446,(R Z7044 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R Z650 u109 109),(R Z5041 u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5462 u91 91),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2425,(R (R Z5871 u117 117) u127 127),Z2425,Z2425⟩,⟨Z3677,(R Z7166 u74 74),Z3677,Z3677⟩⟩,⟨⟨Z910,(R (R Z5137 u84 84) u127 127),Z910,Z910⟩,⟨(R u68 Z1848 68),(R Z5559 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),(R Z6328 u80 80),(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,⟨Z4083,(R Z7453 u80 80),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4663 u120 120),Z7781,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),Z5275,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2055,(R Z5725 u109 109),Z2055,Z2055⟩,⟨(R u126 Z3204 126),Z6911,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4964 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u12 Z1414 12),(R (R Z5393 u109 109) u117 117),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2241,(R (R Z5811 u117 117) u120 120),Z2241,Z2241⟩,⟨Z3527,(R (R Z7075 u74 74) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z707 7),(R Z5062 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,(R Z5479 u91 91),Z1723,Z1723⟩,⟨Z2472,(R Z6104 u74 74),Z2472,Z2472⟩,⟨Z3733,Z7220,Z3733,Z3733⟩⟩,⟨⟨Z971,(R (R Z5165 u84 84) u109 109),Z971,Z971⟩,⟨Z1873,(R Z5586 u127 127),Z1873,Z1873⟩,⟨Z2830,Z6424,Z2830,Z2830⟩,⟨(R (R Z4187 u84 84) u127 127),Z7513,(R (R Z4187 u84 84) u127 127),(R (R Z4187 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4727 u120 120) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5300 u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),Z5755,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6938 u80 80),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u12 Z497 12),Z4995,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1496 u94 94),(R Z5418 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2269,(R (R (R Z5832 u109 109) u117 117) u120 120),Z2269,Z2269⟩,⟨Z3570,(R Z7098 u74 74),Z3570,Z3570⟩⟩,⟨⟨(R u12 Z770 12),(R Z5081 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1756,(R (R Z5499 u91 91) u117 117),Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z6180,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3782,Z7256,Z3782,Z3782⟩⟩,⟨⟨Z1070,(R (R Z5184 u84 84) u120 120),Z1070,Z1070⟩,⟨Z1937,(R Z5635 u120 120),Z1937,Z1937⟩,⟨(R u57 Z2940 57),Z6508,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4316 u91 91),Z7578,(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩,⟨⟨⟨Z295,(R (R Z4920 u84 84) u127 127),Z295,Z295⟩,⟨(R Z1312 u58 58),(R (R Z5324 u91 91) u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2173,Z5772,Z2173,Z2173⟩,⟨Z3375,Z6978,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z569 12),(R Z5020 u127 127),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5435 u91 91) u109 109),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5853 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3635,(R Z7133 u74 74),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5100 u84 84) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,Z5516,Z1805,Z1805⟩,⟨(R Z2637 u52 52),Z6256,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3833,(R Z7303 u80 80),Z3833,Z3833⟩⟩,⟨⟨Z1106,(R Z5207 u127 127),Z1106,Z1106⟩,⟨Z1976,Z5670,Z1976,Z1976⟩,⟨(R u121 Z2959 121),Z6644,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4440 u109 109),Z7639,(R Z4440 u109 109),(R Z4440 u109 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25955 ok25955)
