import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s36715 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 7674737335355692335136) (lf 57349)) (node (lf 26940786663461) (lf 1117012562409111563) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698504387) (lf 9150666019036560490540) (lf 14698504387) (lf 14698504387)) (node (lf 1859779) (lf 1103472078725873686) (lf 1859779) (lf 1859779))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 999900284157935664) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 1035930175722176536) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353741) (lf 1144040757645852724) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 720660611901685786) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 963864887586111532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532539) (lf 102258474123304) (lf 532539) (lf 532539)) (node (lf 8191327264458147414166) (lf 7896161332227578953792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800679) (lf 6493920523659648335884) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966595743) (lf 1008908577555300363) (lf 14966595743) (lf 14966595743)) (node (lf 11953868503918561476612) (lf 864785690750517292) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 69825498701911) (lf 8412697199984778100822) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 7674755343157132083220) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1138823) (lf 3227993) (lf 7010528450110397169700) (lf 1138823)) (node (lf 1417261) (lf 1117019160485757030) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 981890277923356724) (lf 130305886871693) (lf 130305886871693)) (node (lf 61029808365639) (lf 1103478676869480486) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 647215) (lf 102258473893895) (lf 8191246185913173721150) (lf 647215)) (node (lf 1080961229026328720) (lf 1035940071326973976) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916739) (lf 8043699252721969889338) (lf 14295916739) (lf 14295916739)) (node (lf 140203907735727) (lf 792723703497883684) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671546515) (lf 105557411659783) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117051) (lf 981886979388424232) (lf 140200686117051) (lf 140200686117051)) (node (lf 12691900407449987498068) (lf 8412697187890150195264) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 25233924184) (lf 6051252709085342334988) (lf 25233924184) (lf 25233924184))) (node (node (lf 15100813471) (lf 954868679756480519) (lf 15100813471) (lf 15100813471)) (node (lf 125907840311429) (lf 8264979109117012951084) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025162911) (lf 9372062999808240975958) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211559) (lf 7674638250666331865110) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3375461) (lf 8191210142822503530532) (lf 4630814725)) (node (lf 1062946280693907620) (lf 139646432772120) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 963886874261880884) (lf 6375989319) (lf 6375989319)) (node (lf 9076870067985174806694) (lf 1103503968455868496) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600842271574581133446) (lf 126450682494987) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819308723) (lf 1008926169741606936) (lf 12819308723) (lf 12819308723)) (node (lf 119311307530389) (lf 8412679170193105797178) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192107185) (lf 891809492369981488) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14698373275) (lf 123154362794036) (lf 14698373275) (lf 14698373275)) (node (lf 4362592289) (lf 963882476215304232) (lf 4362592289) (lf 4362592289)) (node (lf 52232909840411) (lf 9372062987713613070400) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204243271902) (lf 7969759128750899150860) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 11476983971) (lf 1080969471201902603) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 8043699245025388494892) (lf 127008023044291) (lf 127008023044291)) (node (lf 1843297) (lf 9371981942711529554020) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 6272613645666841002010) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3441009) (lf 855785095410728998) (lf 1237127)) (node (lf 11879702695) (lf 116553870114840) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192783) (lf 1026940568519524404) (lf 62128917192783) (lf 62128917192783)) (node (lf 15235375275) (lf 792714907404861460) (lf 15235375275) (lf 15235375275))) (node (node (lf 14027071633) (lf 125351036780551) (lf 14027071633) (lf 14027071633)) (node (lf 1107986675349635222) (lf 1117024657037197336) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 103367511432038939215151174) (lf 8486529196882861523002) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007251) (lf 936856483760046148) (lf 2007251) (lf 2007251))) (node (node (lf 120956615032972) (lf 139647037456436) (lf 120956615032972) (lf 120956615032972)) (node (lf 5033746499) (lf 1026938369496236072) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253867162) (lf 8855401042256591503444) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260685) (lf 7453223277486374420500) (lf 3260685) (lf 3260685))) (node (node (lf 125355869642914) (lf 1008923973335646294) (lf 125355869642914) (lf 125355869642914)) (node (lf 1613961) (lf 9371909854331165917228) (lf 1613961) (lf 1613961)) (node (lf 1013431976714698912) (lf 134703463071814) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260741) (lf 7674584212968361459744) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155659) (lf 3260753) (lf 8191264183819008819232) (lf 155659)) (node (lf 1400875) (lf 1035951068658057312) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 954865381221548084) (lf 44535388921869) (lf 44535388921869)) (node (lf 195719848542244) (lf 1103475377529241626) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 11611021453) (lf 3408255) (lf 8191246178216592326704) (lf 11611021453)) (node (lf 91880723694654925561987088) (lf 918839882200645656) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101206673) (lf 7527136375461634375738) (lf 15101206673) (lf 15101206673)) (node (lf 69826572574799) (lf 101165405634586) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801155093) (lf 1026915279751708679) (lf 46732801155093) (lf 46732801155093)) (node (lf 532525) (lf 117653515960360) (lf 532525) (lf 532525)) (node (lf 9076798001593970114710) (lf 8486457142587358347328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 7305577262904345001996) (lf 16712130775) (lf 16712130775))) (node (node (lf 12819095703) (lf 1026922976333217803) (lf 12819095703) (lf 12819095703)) (node (lf 15369543875) (lf 981879282806980652) (lf 15369543875) (lf 15369543875)) (node (lf 69825364418639) (lf 9371927891819419615318) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195163) (lf 828750302432985110) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204363) (lf 3473755) (lf 7305703376888051138596) (lf 1204363)) (node (lf 3288703013) (lf 1144050653854679160) (lf 3288703013) (lf 3288703013)) (node (lf 8707800064226900869260) (lf 1080969471201902644) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13208400242012121219110) (lf 134702926594110) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1302673) (lf 105557411430407) (lf 7969930297422576746566) (lf 1302673)) (node (lf 3959857203) (lf 1008922871206674456) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 9150503897146556252218) (lf 14430134419) (lf 14430134419)) (node (lf 17114718415) (lf 936838891574001700) (lf 17114718415) (lf 17114718415))) (node (node (lf 18143619768341) (lf 112159246352436) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200686117039) (lf 1080966172666970152) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709622509781) (lf 9371927879724791709760) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007277) (lf 7674566187574735667212) (lf 2007277) (lf 2007277))) (node (node (lf 15101075617) (lf 963875882433953856) (lf 15101075617) (lf 15101075617)) (node (lf 56630687883331) (lf 9371783753541599313964) (lf 56630687883331) (lf 56630687883331)) (node (lf 140202699612375) (lf 9371954915616207143002) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326247) (lf 936849887629803542) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3506533) (lf 8191264186018032074788) (lf 13221568645)) (node (lf 1433647) (lf 918828887084204056) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 1035944469373550644) (lf 14027448519) (lf 14027448519)) (node (lf 2040039) (lf 738667313829806092) (lf 2040039) (lf 2040039))) (node (node (lf 5435957261) (lf 139646432641031) (lf 5435957261) (lf 5435957261)) (node (lf 12819308695) (lf 1144034160575987736) (lf 12819308695) (lf 12819308695)) (node (lf 9003002018649834406084) (lf 9371909862027747311674) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057660081) (lf 999895883427070000) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805797005) (lf 125351036878859) (lf 10805797005) (lf 10805797005)) (node (lf 106115691389105) (lf 1117004865827602472) (lf 106115691389105) (lf 106115691389105)) (node (lf 1558295504352788506) (lf 9371900864724097204300) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1148553160883421374) (lf 882806691430170636) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 15235113123) (lf 1144019866924613643) (lf 15235113123) (lf 15235113123)) (node (lf 1630405) (lf 7896161321232462676012) (lf 1630405) (lf 1630405)) (node (lf 53332287299617) (lf 134699570757644) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506485) (lf 7674611231267590848538) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1138699) (lf 3539313) (lf 936849888703545382) (lf 1138699)) (node (lf 12819226795) (lf 125351036878872) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502292496) (lf 1144034160575987764) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 129757540335786) (lf 999880490264281108) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1543675923) (lf 94561490010123) (lf 1543675923) (lf 1543675923)) (node (lf 16644571321) (lf 837764092583575592) (lf 16644571321) (lf 16644571321)) (node (lf 119311441748119) (lf 9150620990736868098106) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 972891877848842320) (lf 2023603) (lf 2023603))) (node (node (lf 2214846487) (lf 864793392365174842) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 1008926169741606952) (lf 14161584323) (lf 14161584323)) (node (lf 14832853205) (lf 8412724220483030745172) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 6494019607249497178132) (lf 3211535) (lf 3211535))) (node (node (lf 125355869642884) (lf 1035945571099918422) (lf 125355869642884) (lf 125355869642884)) (node (lf 1777801) (lf 8855419034664868462636) (lf 1777801) (lf 1777801)) (node (lf 6913040483) (lf 134705073684574) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 828759099197227040) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 828753601907441700) (lf 548883)) (node (lf 102816082665643) (lf 1117015861950873696) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104460) (lf 1026922976333217844) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15369789637) (lf 134702523744288) (lf 15369789637) (lf 15369789637))) (node (node (lf 13758472325) (lf 117656804573195) (lf 999903583229689918) (lf 13758472325)) (node (lf 132503030849709) (lf 1008911876090232856) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 8265006138411358617658) (lf 1728595) (lf 1728595)) (node (lf 13503584177088541343790) (lf 747685508200841248) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 14295408773) (lf 1080958476085461003) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956079) (lf 126450682724392) (lf 69823350956079) (lf 69823350956079)) (node (lf 48934106603545) (lf 8043744292016778559552) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089207) (lf 8191020978444014092300) (lf 2089207) (lf 2089207))) (node (node (lf 53328528793625) (lf 1080966172666970123) (lf 53328528793625) (lf 53328528793625)) (node (lf 14295867589) (lf 1080958476085526572) (lf 14295867589) (lf 14295867589)) (node (lf 105785658228184424395685918) (lf 9371954913417183887446) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326235) (lf 7674584207470803320854) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597587) (lf 3318163) (lf 891813892295540772) (lf 1597587)) (node (lf 97318390292621) (lf 102258474024984) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 963882476215304244) (lf 1695823) (lf 1695823)) (node (lf 16040911047) (lf 134704671424600) (lf 16040911047) (lf 16040911047))) (node (node (lf 1433739) (lf 117656804573208) (lf 8191327260602071187536) (lf 1433739)) (node (lf 1466531) (lf 1117009263874179096) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 8265096210403906191418) (lf 1744981) (lf 1744981)) (node (lf 9372026984762097385646) (lf 101166210940966) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1269787) (lf 116557292929076) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 963875879145439272) (lf 17114325179) (lf 17114325179)) (node (lf 136904298930391) (lf 8486529200181396406336) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089087) (lf 7305649320498383061004) (lf 2089087) (lf 2089087))) (node (node (lf 2617548835) (lf 981890281211904064) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504854511622) (lf 8043645201829859950636) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 140202699579599) (lf 8486529217773582450784) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195179) (lf 8191210135125922136086) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3424615) (lf 8781587017975575740452) (lf 11074183301)) (node (lf 7449485359) (lf 1026915279751708696) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 981902372551442484) (lf 14966972619) (lf 14966972619)) (node (lf 2040049) (lf 101164466110476) (lf 2040049) (lf 2040049))) (node (node (lf 9731940489) (lf 3489988619) (lf 9731940489) (lf 9731940489)) (node (lf 16577405079) (lf 1117015860944044056) (lf 16577405079) (lf 16577405079)) (node (lf 9003002018649834291348) (lf 8855419042361449857082) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974931) (lf 108864000294982) (lf 974931) (lf 974931))) (node (node (lf 14832328845) (lf 131950455947316) (lf 14832328845) (lf 14832328845)) (node (lf 869299194036617376) (lf 1008922871206674472) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 122610379350171) (lf 9150593979034708475980) (lf 122610379350171) (lf 122610379350171)) (node (lf 3318163) (lf 7674521155976508391444) (lf 3318163) (lf 3318163))) (node (node (lf 29140078370853) (lf 1144026463994478603) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027382921) (lf 8486457131592242069548) (lf 14027382921) (lf 14027382921)) (node (lf 1585320401054597152) (lf 134700912934944) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309887) (lf 972878684917268506) (lf 3309887) (lf 3309887)))) (node (node (node (lf 614411) (lf 3375481) (lf 8191246172719034187814) (lf 614411)) (node (lf 16040583343) (lf 139646432870424) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 1117015860944044084) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941709) (lf 738672811387944982) (lf 1941709) (lf 1941709))) (node (node (lf 10403094675) (lf 837764098019508268) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 963864884028997672) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804250415255) (lf 9372062984415078187066) (lf 135804250415255) (lf 135804250415255)) (node (lf 1108019663920054450) (lf 1071975467697684568) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 4228112411) (lf 963872583899070522) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 1026943867054456872) (lf 15235342531) (lf 15235342531)) (node (lf 15101305037) (lf 9371954912317672259668) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 7969786154746709934100) (lf 3326223) (lf 3326223))) (node (node (lf 88859811084653856798556166) (lf 1144031962157006934) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175202411205714526218) (lf 9150593961442522431532) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 6913024035) (lf 1103472078054785036) (lf 6913024035) (lf 6913024035)) (node (lf 3162443) (lf 7969786161343779700768) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 8191102056431446442020) (lf 1138821)) (node (lf 12550774955) (lf 1080989263955099748) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 1144016568389681204) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676901) (lf 1103490771363348516) (lf 15906676901) (lf 15906676901))) (node (node (lf 253969) (lf 3489857543) (lf 999907981276201030) (lf 253969)) (node (lf 132503030833297) (lf 1116998268757737496) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 9150449853951027707962) (lf 6107619411) (lf 6107619411)) (node (lf 16175194319) (lf 972865489569775648) (lf 16175194319) (lf 16175194319))) (node (node (lf 10256524826167014998022) (lf 1144008871808172043) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11732696719620923834398) (lf 864793387331960872) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 66526963769429) (lf 8855401031261475225664) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 6493929530858903093260) (lf 2039929) (lf 2039929))) (node (node (lf 10625756950164884619280) (lf 1144016568994218042) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14295801989) (lf 7527109346167288709164) (lf 14295801989) (lf 14295801989)) (node (lf 140202833862875) (lf 9371972927815693402198) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277089) (lf 8191102048734865047574) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1071957877390688292) (lf 1409392645)) (node (lf 130304007577765) (lf 123151745089560) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 1035940071326974004) (lf 7449747535) (lf 7449747535)) (node (lf 131407143526567) (lf 1103500669115629636) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695879) (lf 123151744958475) (lf 1695879) (lf 1695879)) (node (lf 3557187605) (lf 1026938369496236056) (lf 3557187605) (lf 3557187605)) (node (lf 1531272257522516036) (lf 9150539925943575281722) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 202317723713584) (lf 999890385868931110) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12550660251) (lf 119855827861556) (lf 12550660251) (lf 12550660251)) (node (lf 17114325151) (lf 1035933474257109032) (lf 17114325151) (lf 17114325151)) (node (lf 16711885013) (lf 8855473088855513284672) (lf 16711885013) (lf 16711885013)) (node (lf 1720444884563509310) (lf 828753600296828940) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11208532131) (lf 1026926274868150283) (lf 11208532131) (lf 11208532131)) (node (lf 15503777987) (lf 8855301941074556616748) (lf 15503777987) (lf 15503777987)) (node (lf 9371954918371161194654) (lf 9371981940512506298464) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3440941) (lf 8191291199919214952470) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3309935) (lf 828759099599880230) (lf 188423)) (node (lf 4228243495) (lf 1144008871808172056) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1080981565829988404) (lf 16040845519) (lf 16040845519)) (node (lf 15906463915) (lf 675621317093015572) (lf 15906463915) (lf 15906463915))) (node (node (lf 10805715081) (lf 105562176487464) (lf 10805715081) (lf 10805715081)) (node (lf 16577454231) (lf 1117018059967332376) (lf 16577454231) (lf 16577454231)) (node (lf 65426915254343) (lf 8486511182484352008250) (lf 65426915254343) (lf 65426915254343)) (node (lf 679987) (lf 122058139828318) (lf 679987) (lf 679987))) (node (node (lf 14832279693) (lf 136348502523956) (lf 14832279693) (lf 14832279693)) (node (lf 106115221553312) (lf 1117009263874179112) (lf 106115221553312) (lf 106115221553312)) (node (lf 122610245066907) (lf 9150666036628746534988) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 6125057704176870785044) (lf 3383707) (lf 3383707))) (node (node (lf 88253503491431971867082756) (lf 1117009264881107028) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1712325) (lf 8265105209906579554348) (lf 1712325) (lf 1712325)) (node (lf 123710025113761) (lf 134701986676784) (lf 123710025113761) (lf 123710025113761)) (node (lf 3547567) (lf 828752502127362080) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1663115) (lf 3473785) (lf 882806693846089776) (lf 1663115)) (node (lf 62125695688745) (lf 963872580610506776) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353743) (lf 1117018059967332404) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177901) (lf 936831194992607254) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013723795) (lf 918828891312324652) (lf 12013723795) (lf 12013723795)) (node (lf 104466155454618) (lf 1035922479140667432) (lf 104466155454618) (lf 104466155454618)) (node (lf 122609976533143) (lf 8412634137495366893632) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 5903624713299868942348) (lf 2023543) (lf 2023543))) (node (node (lf 6375858207) (lf 981886979388424203) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 1144039658134208552) (lf 1613893) (lf 1613893)) (node (lf 1810637) (lf 9371972926716181774420) (lf 1810637) (lf 1810637)) (node (lf 3277077) (lf 1071957876316946452) (lf 3277077) (lf 3277077))) (node (node (lf 11745419427) (lf 1035947767908483083) (lf 11745419427) (lf 11745419427)) (node (lf 13758980291) (lf 9150611975841031946284) (lf 13758980291) (lf 13758980291)) (node (lf 15369789603) (lf 134702523645972) (lf 15369789603) (lf 15369789603)) (node (lf 3375437) (lf 999900283084193824) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 7969885240535582031904) (lf 155653)) (node (lf 1333091880732508196) (lf 1117012563684425818) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8043708269824413548682) (lf 9372026947921477763116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859747) (lf 134702523662358) (lf 1859747) (lf 1859747))) (node (node (lf 9887797121270329483274) (lf 3416479) (lf 1071957878195994672) (lf 9887797121270329483274)) (node (lf 35737416572945) (lf 1080966172666970136) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085556881) (lf 1117024657037197364) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826572574823) (lf 738675010411200538) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1220629) (lf 981879282806915083) (lf 1220629) (lf 1220629)) (node (lf 483381) (lf 105557411659816) (lf 483381) (lf 483381)) (node (lf 9076798002144061571222) (lf 8043735284817523802176) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800663) (lf 828743704692031500) (lf 8523800663) (lf 8523800663))) (node (node (lf 10671579287) (lf 1008908580441292858) (lf 10671579287) (lf 10671579287)) (node (lf 11953940561512599404548) (lf 918828887084269612) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 69825498701903) (lf 8486484176279750525014) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293463) (lf 7969930269934786052116) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204359) (lf 3359067) (lf 7969759141945038684196) (lf 1204359)) (node (lf 26941055131685) (lf 1117019159478976523) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 1008911876090232884) (lf 130306155323533) (lf 130306155323533)) (node (lf 65428391780423) (lf 134702523793446) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81605370723245044590002182) (lf 102263641554968) (lf 7969930293024530235454) (lf 81605370723245044590002182)) (node (lf 1080969475564880016) (lf 1117004865827602456) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14295916691) (lf 8265060181606887161914) (lf 14295916691) (lf 14295916691)) (node (lf 17114718439) (lf 101166076723236) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429642899) (lf 105562176487476) (lf 14429642899) (lf 14429642899)) (node (lf 12953575599) (lf 1008908577555300392) (lf 12953575599) (lf 12953575599)) (node (lf 12691792317210438565912) (lf 8486484164185122619456) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16712130745) (lf 6272613637970259607564) (lf 16712130745) (lf 16712130745))) (node (node (lf 123708011454623) (lf 954868683179196480) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182341) (lf 8412553061706957799468) (lf 125908377182341) (lf 125908377182341)) (node (lf 140202833862863) (lf 8412724223781565628506) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227943) (lf 7969786155846221561878) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3391845) (lf 8781505953182282924068) (lf 9463472261)) (node (lf 1062946280693907596) (lf 94561490010136) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 981901273039798324) (lf 7449731143) (lf 7449731143)) (node (lf 16711999717) (lf 1103503968992739416) (lf 16711999717) (lf 16711999717))) (node (node (lf 1187857) (lf 131950455947288) (lf 1187857) (lf 1187857)) (node (lf 12416606375) (lf 1026940568519524376) (lf 12416606375) (lf 12416606375)) (node (lf 117112149942421) (lf 8486466146488078221370) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194321) (lf 909823890879496240) (lf 16175194321) (lf 16175194321))) (node (node (lf 120409073868947) (lf 123151745187851) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356162593) (lf 981896874993221672) (lf 35738356162593) (lf 35738356162593)) (node (lf 1558297154224275530) (lf 8486457149184428113996) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140204243271870) (lf 8191120057635816423436) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12013854883) (lf 1116998269764829248) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 8265060173910305767468) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332690018385) (lf 9372026978707803340900) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309873) (lf 7674566195271317061658) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3457393) (lf 882806693175001126) (lf 1368199)) (node (lf 12819243183) (lf 117653515960344) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192781) (lf 1035947767908483124) (lf 62128917192781) (lf 62128917192781)) (node (lf 130857723248842) (lf 101165002981396) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14027202705) (lf 125353386082344) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974287171734) (lf 1144046255204073496) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103367511432038939215151126) (lf 8855464078357723643962) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007219) (lf 936857583271673926) (lf 2007219) (lf 2007219))) (node (node (lf 120957017686156) (lf 139646432870411) (lf 120957017686156) (lf 120957017686156)) (node (lf 5570617411) (lf 1080981565829988392) (lf 5570617411) (lf 5570617411)) (node (lf 999920078253801626) (lf 9150548947436481200212) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293453) (lf 7674584206371291693076) (lf 3293453) (lf 3293453))) (node (node (lf 1026915284114751620) (lf 1008923970718318603) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1777873) (lf 8265123224305089069100) (lf 1777873) (lf 1777873)) (node (lf 1013431976446263456) (lf 134703731507274) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3342661) (lf 8191093047033168429088) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3293521) (lf 7969930276531855818784) (lf 286731)) (node (lf 90067113590792198824411146) (lf 1035951066443415563) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 963872580610506804) (lf 42336231399437) (lf 42336231399437)) (node (lf 1603336999258325028) (lf 1103486372645683226) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 13758505101) (lf 3441023) (lf 8781541988576371720240) (lf 13758505101)) (node (lf 91882494582086001678942224) (lf 954868679756480536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16174948497) (lf 7822284280641524072506) (lf 16174948497) (lf 16174948497)) (node (lf 69826572574767) (lf 936833394015862810) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10182836929063844724740) (lf 1026915282100977708) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 434221) (lf 119852807651368) (lf 434221) (lf 434221)) (node (lf 1777753) (lf 8855392024062220468288) (lf 1777753) (lf 1777753)) (node (lf 2040055) (lf 7453151215494289850380) (lf 2040055) (lf 2040055))) (node (node (lf 14966579351) (lf 1035930177937129530) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 1008900880973856812) (lf 117111747289283) (lf 117111747289283)) (node (lf 105785658228184424664186958) (lf 8412724221582542372950) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3244315) (lf 7674566193072293806102) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335435) (lf 3490139) (lf 7453277329477995986980) (lf 1335435)) (node (lf 26941055082509) (lf 1144050654123114616) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 1116998268757737524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911075) (lf 134703329247300) (lf 16040911075) (lf 16040911075))) (node (node (lf 1433745) (lf 105562176487448) (lf 8781623065464292442182) (lf 1433745)) (node (lf 3557187619) (lf 1026937269984591896) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 9371864826031473524794) (lf 14698569923) (lf 14698569923)) (node (lf 17114718383) (lf 972867688593031204) (lf 17114718383) (lf 17114718383))) (node (node (lf 48929945346069) (lf 112155286732811) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200686117023) (lf 1116994970222805032) (lf 140200686117023) (lf 140200686117023)) (node (lf 14564384981) (lf 8412724209487914467392) (lf 14564384981) (lf 14564384981)) (node (lf 2007261) (lf 6125057699778824273932) (lf 2007261) (lf 2007261))) (node (node (lf 123708011454609) (lf 963875879145439243) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027664488512300269574) (lf 7527136367765052981292) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 122610245099679) (lf 9371972930014716657754) (lf 122610245099679) (lf 122610245099679)) (node (lf 3424553) (lf 972878684648833046) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000375941) (lf 3539301) (lf 8781559996377811468324) (lf 10000375941)) (node (lf 3288719403) (lf 954857684640038936) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 1080980466318344244) (lf 14966989007) (lf 14966989007)) (node (lf 16712081637) (lf 747674513084563468) (lf 16712081637) (lf 16712081637))) (node (node (lf 3288604689) (lf 139647037456408) (lf 3288604689) (lf 3288604689)) (node (lf 16577454265) (lf 1026943867054456856) (lf 16577454265) (lf 16577454265)) (node (lf 9003002018649834406036) (lf 8265123232001670463546) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16174948529) (lf 1071953477465129008) (lf 16174948529) (lf 16174948529))) (node (node (lf 14832378011) (lf 125353654517812) (lf 14832378011) (lf 14832378011)) (node (lf 106115691389089) (lf 1144026463994478632) (lf 106115691389089) (lf 106115691389089)) (node (lf 12765570287405265141786) (lf 8265105227498765598796) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162371) (lf 909828289194442764) (lf 3162371) (lf 3162371))) (node (node (lf 8338730055520019054755) (lf 981896874993221643) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277897) (lf 8043735273822407524396) (lf 13356277897) (lf 13356277897)) (node (lf 1585320401457315920) (lf 134700107628564) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522869) (lf 8191120065332397817882) (lf 3522869) (lf 3522869)))) (node (node (node (lf 106507) (lf 3359091) (lf 972878685722574886) (lf 106507)) (node (lf 16040452267) (lf 126450682724376) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540220432) (lf 1026943867054456884) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 130857051963562) (lf 1071938084302340116) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1812111379) (lf 94567328546860) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 864785690750451752) (lf 1531963) (lf 1531963)) (node (lf 122610110881991) (lf 9371981919621785370682) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859795) (lf 999913475613114448) (lf 1859795) (lf 1859795))) (node (node (lf 4228128799) (lf 918836583665713163) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 1026940568519524392) (lf 15235326147) (lf 15235326147)) (node (lf 14832853197) (lf 8486511196778003169364) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 7674611227969055965204) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 1035945568885194763) (lf 1368103) (lf 1368103)) (node (lf 972891882010476680) (lf 9150566939844758159404) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 6778806339) (lf 134706147426414) (lf 6778806339) (lf 6778806339)) (node (lf 3260743) (lf 7231916398394055458848) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 7010510435711887654948) (lf 548899)) (node (lf 11745468587) (lf 1117015860944044043) (lf 11745468587) (lf 11745468587)) (node (lf 1495237412451287052) (lf 1035930175722176564) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15369789605) (lf 1103478676735262756) (lf 15369789605) (lf 15369789605))) (node (node (lf 112711552835717) (lf 126452897726475) (lf 909834889216999492) (lf 112711552835717)) (node (lf 132504104607919) (lf 1026926274868150296) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 8412580091001303466042) (lf 5839167571) (lf 5839167571)) (node (lf 13503584176538181550126) (lf 792721504474628128) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 116558232961156) (lf 1116987274648551468) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216705583) (lf 131948911951912) (lf 69823216705583) (lf 69823216705583)) (node (lf 66526963769431) (lf 8265105220901695832128) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 8781316788803793485836) (lf 16577781975) (lf 16577781975))) (node (node (lf 53328528744465) (lf 1116994971229945914) (lf 53328528744465) (lf 53328528744465)) (node (lf 15369609413) (lf 1116987273641361452) (lf 15369609413) (lf 15369609413)) (node (lf 105785658223678075989245982) (lf 8486529212276024311894) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178785) (lf 6494001593950499291158) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3342687) (lf 936849888569327652) (lf 1597603)) (node (lf 95119232770189) (lf 105557411561496) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 981896874993221684) (lf 5436465227) (lf 5436465227)) (node (lf 16040911015) (lf 134705074077790) (lf 16040911015) (lf 16040911015))) (node (node (lf 1695883) (lf 117653515730955) (lf 1695883) (lf 1695883)) (node (lf 1466515) (lf 1144030862041055256) (lf 1466515) (lf 1466515)) (node (lf 48933972369429) (lf 8412670162993851039802) (lf 48933972369429) (lf 48933972369429)) (node (lf 1974385) (lf 891803994811842598) (lf 1974385) (lf 1974385))) (node (node (lf 10404224882845061103626) (lf 116553870114827) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200551866543) (lf 981890277923356712) (lf 140200551866543) (lf 140200551866543)) (node (lf 16711885015) (lf 8855464081656258527296) (lf 16711885015) (lf 16711885015)) (node (lf 69826438225983) (lf 7674584201973245181964) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2885984291) (lf 1008911878707740736) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 8265006130714777223212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140202699579551) (lf 8855464099248444571744) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309867) (lf 7674728322658879438870) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3457383) (lf 8191327236412815376420) (lf 13221666949)) (node (lf 3154468903) (lf 1035922479140667416) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 1008923970718318644) (lf 16040714443) (lf 16040714443)) (node (lf 136355549855972) (lf 882782501905924108) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 10805715085) (lf 102258474024967) (lf 10805715085) (lf 10805715085)) (node (lf 12819259543) (lf 1144037459110920216) (lf 12819259543) (lf 12819259543)) (node (lf 1761367) (lf 9150566947541339553850) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 111063023550538) (lf 974899) (lf 974899))) (node (node (lf 10805747853) (lf 131948911951883) (lf 10805747853) (lf 10805747853)) (node (lf 106115624272048) (lf 1026937269984591912) (lf 106115624272048) (lf 106115624272048)) (node (lf 121510733439179) (lf 9371954907919625748556) (lf 121510733439179) (lf 121510733439179)) (node (lf 3350935) (lf 6051252713483388846100) (lf 3350935) (lf 3350935))) (node (node (lf 55528357437477) (lf 963886877550231636) (lf 55528357437477) (lf 55528357437477)) (node (lf 1777863) (lf 8855392013067104190508) (lf 1777863) (lf 1777863)) (node (lf 123710025212113) (lf 134701181370404) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326271) (lf 999900282681540634) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1155211) (lf 3408249) (lf 828759099868315690) (lf 1155211)) (node (lf 1450033) (lf 864793387331960856) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 1144037459110920244) (lf 132505178595533) (lf 132505178595533)) (node (lf 1941677) (lf 747680010642702358) (lf 1941677) (lf 1941677))) (node (node (lf 12013707411) (lf 864785690750451719) (lf 12013707411) (lf 12013707411)) (node (lf 105015911211163) (lf 981879282806915112) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976631495) (lf 7822338327135587500096) (lf 122609976631495) (lf 122609976631495)) (node (lf 2040053) (lf 1071978766232567902) (lf 2040053) (lf 2040053))) (node (node (lf 6375596059) (lf 963872580610506763) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 1117015860944044072) (lf 14161633475) (lf 14161633475)) (node (lf 1843421) (lf 8486529211176512684116) (lf 1843421) (lf 1843421)) (node (lf 3178773) (lf 891813891221798932) (lf 3178773) (lf 3178773))) (node (node (lf 10847144904496058220550) (lf 1144031961552699403) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12175256455500754599946) (lf 9371954890327439704108) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15504023779) (lf 134702523580428) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 882806692772347936) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 8781397866791225835556) (lf 1204357)) (node (lf 12550791339) (lf 1117018060974129252) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849541) (lf 918839882200645684) (lf 121509793849541) (lf 121509793849541)) (node (lf 15369543845) (lf 1103496268921569316) (lf 15369543845) (lf 15369543845))) (node (node (lf 385041) (lf 9060122648) (lf 972891881070067792) (lf 385041)) (node (lf 132504104607889) (lf 1144019866924613656) (lf 132504104607889) (lf 132504104607889)) (node (lf 5839151123) (lf 9371810782835944980538) (lf 5839151123) (lf 5839151123)) (node (lf 16175194287) (lf 999887087334047776) (lf 16175194287) (lf 16175194287))) (node (node (lf 84023517438318590189256710) (lf 102263641554996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953575611) (lf 918836583665713192) (lf 12953575611) (lf 12953575611)) (node (lf 53332287332377) (lf 9150548936441364922432) (lf 53332287332377) (lf 53332287332377)) (node (lf 206716307161176) (lf 7674521151578461880332) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10625756967207516225552) (lf 1144016568389681163) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15369543813) (lf 7822257251347178405932) (lf 15369543813) (lf 15369543813)) (node (lf 123710025195679) (lf 9371981935014948159574) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326241) (lf 6494019608349008805910) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 7305766427282834440228) (lf 2483134469)) (node (lf 130304007577741) (lf 125351036780568) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 1080976068271767604) (lf 5302214727) (lf 5302214727)) (node (lf 135805726941383) (lf 1103496271203270726) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433759) (lf 125353386082328) (lf 1433759) (lf 1433759)) (node (lf 29140480991253) (lf 1080981565829988376) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531272257522515988) (lf 9371900854828492554298) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 202317723467824) (lf 792727002032767018) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14698143899) (lf 119852807651339) (lf 14698143899) (lf 14698143899)) (node (lf 9371810785588751483038) (lf 1080969471201902632) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16711950553) (lf 9150620994035402981440) (lf 16711950553) (lf 16711950553)) (node (lf 1720444884026638398) (lf 828755799320117260) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 11476967587) (lf 1035933476472012864) (lf 11476967587) (lf 11476967587)) (node (lf 14430101703) (lf 9150449846254446313516) (lf 14430101703) (lf 14430101703)) (node (lf 9371954918371161129118) (lf 9150666047623862812768) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522861) (lf 8781587010278994346006) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3342703) (lf 7305703377987562766374) (lf 319495)) (node (lf 7449468967) (lf 102258474123288) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 1117010363385823284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040878283) (lf 720657313366802452) (lf 16040878283) (lf 16040878283))) (node (node (lf 11879456905) (lf 116557292929064) (lf 11879456905) (lf 11879456905)) (node (lf 855785096216887446) (lf 1144039658134208536) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 48934106488855) (lf 8855446063959214129210) (lf 48934106488855) (lf 48934106488855)) (node (lf 1666396739890462770) (lf 130854232850542) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 87971266199692) (lf 136347495333899) (lf 87971266199692) (lf 87971266199692)) (node (lf 1597507) (lf 1144030862041055272) (lf 1597507) (lf 1597507)) (node (lf 122610245001371) (lf 9372062994310682837068) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 6272631656766815633428) (lf 3178765) (lf 3178765))) (node (node (lf 125905692565667) (lf 1117009263874179083) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027366537) (lf 8412679162496524402732) (lf 14027366537) (lf 14027366537)) (node (lf 123709622460577) (lf 16443179144) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178821) (lf 7010501426313609642016) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1155085) (lf 3506553) (lf 891813893100847152) (lf 1155085)) (node (lf 62126769446959) (lf 981886979388424216) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101206733) (lf 1144039658134208564) (lf 15101206733) (lf 15101206733)) (node (lf 15906676941) (lf 972859992011636758) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161207443) (lf 954857684640038923) (lf 14161207443) (lf 14161207443)) (node (lf 104466155389082) (lf 1080958476085461032) (lf 104466155389082) (lf 104466155389082)) (node (lf 135804653068439) (lf 8486421113790339317824) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523817079) (lf 6051198665889813790732) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805829787) (lf 981886982677020730) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021443) (lf 1144046255204073512) (lf 55531042021443) (lf 55531042021443)) (node (lf 1826911) (lf 9371981933915436531796) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 7674701299961603538964) (lf 3162391) (lf 3162391))) (node (node (lf 15503515811) (lf 1080983766396960858) (lf 15503515811) (lf 15503515811)) (node (lf 14698520779) (lf 9371972904725949218860) (lf 14698520779) (lf 14698520779)) (node (lf 1892579) (lf 1103496267847827476) (lf 1892579) (lf 1892579)) (node (lf 3391821) (lf 1071957877122252832) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 7674755349754201849888) (lf 548869)) (node (lf 162730472685604) (lf 1144034161180262490) (lf 162730472685604) (lf 162730472685604)) (node (lf 1679437) (lf 864793387331960884) (lf 1679437) (lf 1679437)) (node (lf 1876069) (lf 1103496267982045206) (lf 1876069) (lf 1876069))) (node (node (lf 9731940485) (lf 3359103) (lf 7453340386469849055280) (lf 9731940485)) (node (lf 62126769446953) (lf 1116994970222805016) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178579089) (lf 1144046255204073524) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856897103) (lf 747682209665957914) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 29138736029715) (lf 1008900883591462956) (lf 29138736029715) (lf 29138736029715)) (node (lf 483373) (lf 112155286732840) (lf 483373) (lf 483373)) (node (lf 9076770979996205891734) (lf 8265096213702441074752) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 7010429357724455305228) (lf 7986798679) (lf 7986798679))) (node (node (lf 12819095707) (lf 1026922976333217799) (lf 12819095707) (lf 12819095707)) (node (lf 13758931139) (lf 954857684640104492) (lf 13758931139) (lf 13758931139)) (node (lf 69825498701855) (lf 8855419057754612645974) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326231) (lf 8191291198819703324692) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335431) (lf 3391835) (lf 828759099465662500) (lf 1335431)) (node (lf 26941055131661) (lf 1144040757645852683) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 1026926274868150324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 61029808136231) (lf 1103486374122078256) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187979) (lf 102258473893899) (lf 8191327250706466537534) (lf 1187979)) (node (lf 1080969475564863632) (lf 1144026463994478616) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14698602707) (lf 8412634134196832010298) (lf 14698602707) (lf 14698602707)) (node (lf 16040911055) (lf 891802895300214820) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429708439) (lf 105557411659787) (lf 14429708439) (lf 14429708439)) (node (lf 12953575583) (lf 1026922976333217832) (lf 12953575583) (lf 12953575583)) (node (lf 12691900403601495457816) (lf 8855419045659984740416) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 16711884985) (lf 6493974566855176880140) (lf 16711884985) (lf 16711884985))) (node (node (lf 12953329809) (lf 954868679756480523) (lf 12953329809) (lf 12953329809)) (node (lf 8412670172895966150788) (lf 8855274919476792344620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140202833862815) (lf 8486511200076538052698) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260711) (lf 8191147084731138834454) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3424613) (lf 7453376408669798318116) (lf 10000343173)) (node (lf 1062944631225090188) (lf 837764092583575576) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 1008922871206674484) (lf 7449862223) (lf 7449862223)) (node (lf 1892581) (lf 1103512765085892696) (lf 1892581) (lf 1892581))) (node (node (lf 2214731789) (lf 136348502523928) (lf 2214731789) (lf 2214731789)) (node (lf 12416606359) (lf 1035947767908483096) (lf 12416606359) (lf 12416606359)) (node (lf 119311307415701) (lf 8855401027962940342330) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194289) (lf 936845488643768368) (lf 16175194289) (lf 16175194289))) (node (node (lf 8043618172539877081226) (lf 123154631229492) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362477601) (lf 1008918473160097832) (lf 4362477601) (lf 4362477601)) (node (lf 1558297154224275482) (lf 8855392030659290234956) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 140204243140798) (lf 828759097855049740) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 15235080355) (lf 1116998268757737483) (lf 15235080355) (lf 15235080355)) (node (lf 14027382981) (lf 9150503889449974857772) (lf 14027382981) (lf 14027382981)) (node (lf 53332690018337) (lf 9372063008604333998182) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391797) (lf 7969732114849716273178) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1630343) (lf 3482023) (lf 891813892429758502) (lf 1630343)) (node (lf 16040468655) (lf 119852807651352) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395921) (lf 1080983764853276724) (lf 53331750395921) (lf 53331750395921)) (node (lf 130857723248810) (lf 936830095480979476) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 7674638256168252833928) (lf 136348502523944) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989973884518550) (lf 1144050653250650136) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103367511432038389123694614) (lf 9150611983537613340730) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023651) (lf 999907978054975558) (lf 2023651) (lf 2023651))) (node (node (lf 1302559) (lf 864793392096739386) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 1117010363385823272) (lf 13356277955) (lf 13356277955)) (node (lf 990912328639266970) (lf 9371909876321398472788) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326221) (lf 828753600833699860) (lf 3326221) (lf 3326221))) (node (node (lf 125355399856260) (lf 1026938371845161046) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564335753) (lf 8412697176895033917484) (lf 14564335753) (lf 14564335753)) (node (lf 1013430876934635680) (lf 134704134160464) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162439) (lf 8781388857392947822624) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 8191291205416773091360) (lf 548875)) (node (lf 10994466657705893576714) (lf 1035951068926492768) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388872717) (lf 981886979388424244) (lf 44535388872717) (lf 44535388872717)) (node (lf 1603336999258325028) (lf 1103492969715548186) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112711552868493) (lf 3473791) (lf 7969930285327948841008) (lf 112711552868493)) (node (lf 91882494649641645491191824) (lf 963875879145439256) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132506252353681) (lf 7896071256936496496698) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826438291535) (lf 972862191034892314) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10182981044251920580612) (lf 1026915279751708683) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564735) (lf 123151745187880) (lf 1564735) (lf 1564735)) (node (lf 53332287348821) (lf 9150539929242110165056) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 7674512144379207122956) (lf 17114783975) (lf 17114783975))) (node (node (lf 14966841503) (lf 1035930175722176523) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 1026915279751774252) (lf 125907840311491) (lf 125907840311491)) (node (lf 105784551419033653416149022) (lf 8855446079352376918102) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 6272631657866327261206) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597579) (lf 3162463) (lf 7674638258362913259556) (lf 1597579)) (node (lf 11068262641749675245580) (lf 94560953106456) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854107422429315212) (lf 1144019866924613684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15504007335) (lf 134703463465030) (lf 15504007335) (lf 15504007335))) (node (node (lf 1695889) (lf 116557292929048) (lf 7969930299621600002122) (lf 1695889)) (node (lf 3557187603) (lf 1035944469373550616) (lf 3557187603) (lf 3557187603)) (node (lf 14698569875) (lf 7896161328929044070458) (lf 14698569875) (lf 14698569875)) (node (lf 140203773452495) (lf 999889286357303332) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 48930482233367) (lf 112159514787892) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819325103) (lf 1144016568389681192) (lf 12819325103) (lf 12819325103)) (node (lf 136903762043093) (lf 9150593972437638709312) (lf 136903762043093) (lf 136903762043093)) (node (lf 1941725) (lf 828752500785184780) (lf 1941725) (lf 1941725))) (node (node (lf 1008911880453079184) (lf 981890280943468608) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027736546106338197510) (lf 7822284272944942678060) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140202699612367) (lf 9371981937213971415130) (lf 140202699612367) (lf 140202699612367)) (node (lf 3457321) (lf 7305766419586253045782) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074117765) (lf 3359079) (lf 7969930278730879074340) (lf 11074117765)) (node (lf 3288719399) (lf 963864884028997656) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 1117009263874179124) (lf 16040730831) (lf 16040730831)) (node (lf 1974501) (lf 765688911594078220) (lf 1974501) (lf 1974501))) (node (node (lf 5436088337) (lf 94567060045864) (lf 5436088337) (lf 5436088337)) (node (lf 12416508055) (lf 1035951066443415576) (lf 12416508055) (lf 12416508055)) (node (lf 9002984002601856041108) (lf 8412697184591615311930) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919390896) (lf 104465953783870) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403094669) (lf 126452897726516) (lf 10403094669) (lf 10403094669)) (node (lf 106115691323553) (lf 963886874261880872) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610379350227) (lf 9371909871923351961676) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195139) (lf 7969930265536739541004) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 1026932874287022156) (lf 1351717) (lf 1351717)) (node (lf 14564335815) (lf 8265096202707324796972) (lf 14564335815) (lf 14564335815)) (node (lf 1585320401457315872) (lf 134700241846294) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211583) (lf 7010555466210603302938) (lf 3211583) (lf 3211583)))) (node (node (node (lf 221195) (lf 3391859) (lf 999900283486847014) (lf 221195)) (node (lf 12819226791) (lf 131948911951896) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473473078771728) (lf 1035951066443415604) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1974509) (lf 693636815114158102) (lf 1974509) (lf 1974509))) (node (node (lf 1812127763) (lf 837764097751072812) (lf 1812127763) (lf 1812127763)) (node (lf 4228341787) (lf 918828887084204072) (lf 4228341787) (lf 4228341787)) (node (lf 122610110881943) (lf 9150666026733141884986) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 1071971069651173456) (lf 1859763) (lf 1859763))) (node (node (lf 6375612447) (lf 954865384644313146) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 1117012562409111592) (lf 13624729795) (lf 13624729795)) (node (lf 1810651) (lf 8855446078252865290324) (lf 1810651) (lf 1810651)) (node (lf 3260687) (lf 828759098391920660) (lf 3260687) (lf 3260687))) (node (node (lf 56627600613411) (lf 1080981567373705302) (lf 56627600613411) (lf 56627600613411)) (node (lf 1663051) (lf 9371927868729675431980) (lf 1663051) (lf 1663051)) (node (lf 6778806307) (lf 1103463281961631756) (lf 6778806307) (lf 6778806307)) (node (lf 3293511) (lf 7305703374689027883040) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 7453232293481722200100) (lf 77978150488493595035746308)) (node (lf 102815948431523) (lf 1144037459715145824) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920055308) (lf 1080966172666970164) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 125909316706469) (lf 134702523777060) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 13758734477) (lf 9060024344) (lf 936856486981271620) (lf 13758734477)) (node (lf 106114751766673) (lf 1035933474257109016) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 8486367067296275890234) (lf 6107603027) (lf 6107603027)) (node (lf 16175194343) (lf 101165808287776) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 1116987273641295883) (lf 1237015) (lf 1237015)) (node (lf 69823216705567) (lf 136347495333928) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332287348761) (lf 8412679173491640680512) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023655) (lf 6051207673089068548108) (lf 2023655) (lf 2023655))) (node (node (lf 53330676293657) (lf 1116994970222805003) (lf 53330676293657) (lf 53330676293657)) (node (lf 13758931077) (lf 1144008871808237612) (lf 13758931077) (lf 13758931077)) (node (lf 123710025195735) (lf 8855464093750886432854) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211553) (lf 828753600967917590) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 972878685588357156) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 116553870016536) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 1008918473160097844) (lf 5436465223) (lf 5436465223)) (node (lf 15503777959) (lf 134706147819630) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302663) (lf 119855827861528) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 981902372551442456) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 8486457139288823463994) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856716849) (lf 936839991085629478) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10404368998033136959498) (lf 117656804573236) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200551866527) (lf 1008911876090232872) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101272277) (lf 9150611986836148224064) (lf 15101272277) (lf 15101272277)) (node (lf 1720444884563640414) (lf 7969732107153134878732) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2886000675) (lf 1008911876090232843) (lf 2886000675) (lf 2886000675)) (node (lf 13893165251) (lf 8412580083304722071596) (lf 13893165251) (lf 13893165251)) (node (lf 9371954918371161194702) (lf 9150612004428334268512) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3375405) (lf 7674737329858134196246) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221798021) (lf 3260783) (lf 8781650068370359042084) (lf 13221798021)) (node (lf 4228243499) (lf 1080958476085461016) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 1026938369496236084) (lf 14966972615) (lf 14966972615)) (node (lf 16040960227) (lf 909804099670196236) (lf 16040960227) (lf 16040960227))) (node (node (lf 11879456909) (lf 102263641554984) (lf 11879456909) (lf 11879456909)) (node (lf 12819161239) (lf 1035953265466703896) (lf 12819161239) (lf 12819161239)) (node (lf 52232775721031) (lf 9371927876426256826426) (lf 52232775721031) (lf 52232775721031)) (node (lf 811091) (lf 114361558433872) (lf 811091) (lf 811091))) (node (node (lf 14832378005) (lf 131950724382772) (lf 14832378005) (lf 14832378005)) (node (lf 106115624272032) (lf 1035944469373550632) (lf 106115624272032) (lf 106115624272032)) (node (lf 121510733373595) (lf 9371972922318135263308) (lf 121510733373595) (lf 121510733373595)) (node (lf 3482023) (lf 828750302298767380) (lf 3482023) (lf 3482023))) (node (node (lf 55528894308389) (lf 1026937272333533268) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564253833) (lf 9150539918246993887276) (lf 14564253833) (lf 14564253833)) (node (lf 123710025179345) (lf 134701315588134) (lf 123710025179345) (lf 123710025179345)) (node (lf 3350935) (lf 7674701303260138422298) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1269899) (lf 3424633) (lf 7969786166841337839658) (lf 1269899)) (node (lf 35737416622125) (lf 918836583665713176) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101206735) (lf 1035953265466703924) (lf 15101206735) (lf 15101206735)) (node (lf 16175177957) (lf 792716006916489238) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161191059) (lf 864785690750451723) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 1008900880973791272) (lf 102816351084699) (lf 102816351084699)) (node (lf 122609976631447) (lf 7896125303430559924288) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007269) (lf 5534689831825006821388) (lf 2007269) (lf 2007269))) (node (node (lf 4228112407) (lf 981886979388424199) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 1080989262411497512) (lf 15235375299) (lf 15235375299)) (node (lf 14832804045) (lf 8855464092651374805076) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 936849887495585812) (lf 3195157) (lf 3195157))) (node (node (lf 10847144907794660253702) (lf 1026940568519524363) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 120410416455883) (lf 8486529189186280128556) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876195) (lf 1103472078591655956) (lf 1876195) (lf 1876195)) (node (lf 3244363) (lf 891813892027105312) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 6494019616045590200356) (lf 1335429)) (node (lf 12550758563) (lf 1117018059967332363) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 954868679756480564) (lf 112713566560397) (lf 112713566560397)) (node (lf 9003074083391570215076) (lf 1103500666968145956) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647185) (lf 3489857547) (lf 1071978769453793374) (lf 647185)) (node (lf 864788446912544912) (lf 963882476215304216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150867) (lf 7822338323837052616762) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735783) (lf 747687707224096804) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10256777031044749778950) (lf 102258474123275) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 106115691405487) (lf 954865381221548072) (lf 106115691405487) (lf 106115691405487)) (node (lf 66526426865689) (lf 9371909865326282195008) (lf 66526426865689) (lf 66526426865689)) (node (lf 25233924214) (lf 6272586616372495335436) (lf 25233924214) (lf 25233924214))) (node (node (lf 87046201075363972919787536) (lf 918839882200645639) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377247941) (lf 7896044227642150830124) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025162959) (lf 9150666042126304673878) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195173) (lf 7231916392896497319958) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 7453340379872779288612) (lf 4630618117)) (node (lf 130303739076749) (lf 131948911853592) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 1117004865827602484) (lf 6375989323) (lf 6375989323)) (node (lf 135805726941351) (lf 1103500669249847366) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695903) (lf 125351036649483) (lf 1695903) (lf 1695903)) (node (lf 3557072917) (lf 1117010363385823256) (lf 3557072917) (lf 3557072917)) (node (lf 1531270608053633044) (lf 8043744288718243676218) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16175194349) (lf 936842190108885034) (lf 16175194349) (lf 16175194349))) (node (node (lf 12550627475) (lf 119856096297012) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 1144019866924613672) (lf 1581121) (lf 1581121)) (node (lf 1117015867454570708) (lf 9150666030031676768320) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 140204310388959) (lf 7453250294686092181516) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12013838499) (lf 1035933474257109003) (lf 12013838499) (lf 12013838499)) (node (lf 15503843527) (lf 9371810775139363586092) (lf 15503843527) (lf 15503843527)) (node (lf 9371954918370892693662) (lf 9372026976508780085344) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3178801) (lf 8781623039076013375510) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3375473) (lf 7969786164642314584102) (lf 581639)) (node (lf 7449600047) (lf 105557411659800) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1144031961552699444) (lf 1712209) (lf 1712209)) (node (lf 16040878251) (lf 738671711876317204) (lf 16040878251) (lf 16040878251))) (node (node (lf 14026940553) (lf 117656804573224) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974287270054) (lf 1117019159478976536) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 47834326425623) (lf 9150593969139103825978) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023669) (lf 936853185225162814) (lf 2023669) (lf 2023669))) (node (node (lf 120957017735316) (lf 136348770959412) (lf 120957017735316) (lf 120957017735316)) (node (lf 4765294659) (lf 981902372551442472) (lf 4765294659) (lf 4765294659)) (node (lf 120410684874907) (lf 8265105231896812109908) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 6493992585651732906004) (lf 3195149) (lf 3195149))) (node (node (lf 125905692565637) (lf 1144030862645379156) (lf 125905692565637) (lf 125905692565637)) (node (lf 1777861) (lf 8486466138791496826924) (lf 1777861) (lf 1777861)) (node (lf 1013431976714764496) (lf 134702926200894) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195205) (lf 7305649331493499338784) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9887652990688889487364) (lf 3539321) (lf 936849889374634032) (lf 9887652990688889487364)) (node (lf 35737416605737) (lf 1008908577555300376) (lf 35737416605737) (lf 35737416605737)) (node (lf 16174948557) (lf 1080990361923141684) (lf 16174948557) (lf 16174948557)) (node (lf 15906676909) (lf 999881589775908886) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 963864887317676076) (lf 12013756563) (lf 12013756563)) (node (lf 102816283967642) (lf 1116987273641295912) (lf 102816283967642) (lf 102816283967642)) (node (lf 135804116066455) (lf 9150503900445091135552) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 6124985642184786214924) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805829783) (lf 1008908577555300359) (lf 10805829783) (lf 10805829783)) (node (lf 55531042086981) (lf 1144050653250650152) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690034775) (lf 9150666041026793046100) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 7674728321559367811092) (lf 3211543) (lf 3211543))) (node (node (lf 15503581351) (lf 1080983766665396314) (lf 15503581351) (lf 15503581351)) (node (lf 13893198019) (lf 8855473077860397006892) (lf 13893198019) (lf 13893198019)) (node (lf 15504007363) (lf 1103512760522489876) (lf 15504007363) (lf 15504007363)) (node (lf 3440973) (lf 7674701306558673305632) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 155655) (lf 3244369) (lf 7969903254934091546656) (lf 155655)) (node (lf 162730942472228) (lf 1026943869403299936) (lf 162730942472228) (lf 162730942472228)) (node (lf 44535388921925) (lf 918836583665713204) (lf 44535388921925) (lf 44535388921925)) (node (lf 195719848542276) (lf 1103500666028621846) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 112709673787525) (lf 3383707) (lf 8191210149419573297200) (lf 112709673787525)) (node (lf 62125695639569) (lf 1144016568389681176) (lf 62125695639569) (lf 62125695639569)) (node (lf 16175079633) (lf 1144050653250650164) (lf 16175079633) (lf 16175079633)) (node (lf 62129856897071) (lf 792718205939744794) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 29138736029701) (lf 1008900880973791243) (lf 29138736029701) (lf 29138736029701)) (node (lf 532533) (lf 116553870114856) (lf 532533) (lf 532533)) (node (lf 9076798002144061472918) (lf 8412670166292385923136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114800375) (lf 7231790286609372577804) (lf 17114800375) (lf 17114800375))) (node (node (lf 14966579355) (lf 1026922978682372154) (lf 14966579355) (lf 14966579355)) (node (lf 14295802051) (lf 963864884029063212) (lf 14295802051) (lf 14295802051)) (node (lf 69825364451415) (lf 9150566962934502342742) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 8781587009179482718228) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597575) (lf 3440987) (lf 7010555471708161441828) (lf 1597575)) (node (lf 24741897609229) (lf 1117024658043895920) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 1035933474257109044) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13208400242012121219142) (lf 1103500667773452336) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1187975) (lf 102263909990424) (lf 7969930296323065118788) (lf 1187975)) (node (lf 1466419) (lf 963886874261880856) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 8486421110491804434490) (lf 14430134467) (lf 14430134467)) (node (lf 16040911023) (lf 909817293809729572) (lf 16040911023) (lf 16040911023))) (node (node (lf 963857191810515078) (lf 105562444922932) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17114341567) (lf 1035930175722176552) (lf 17114341567) (lf 17114341567)) (node (lf 12691900407449987498008) (lf 9150566950839874437184) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1121531563521802424) (lf 828750301761896460) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15100813457) (lf 954868683447631936) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 9150422824656682041388) (lf 1630279) (lf 1630279)) (node (lf 122610245099727) (lf 9150593986731289870426) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309863) (lf 8781442895090918227990) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3457381) (lf 8191246171619522560036) (lf 11074084997)) (node (lf 1062946280693858444) (lf 864785690750451736) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 1026937269984591924) (lf 14027448523) (lf 14027448523)) (node (lf 1974503) (lf 666609719791747084) (lf 1974503) (lf 1974503))) (node (node (lf 3288473613) (lf 136347495104523) (lf 3288473613) (lf 3288473613)) (node (lf 12819308711) (lf 1117012562409111576) (lf 12819308711) (lf 12819308711)) (node (lf 121510330671253) (lf 9150548933142830039098) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175177905) (lf 972874285662797872) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805797013) (lf 125353386082356) (lf 10805797013) (lf 10805797013)) (node (lf 1441187619047604256) (lf 1026932871938015272) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1558297154224209946) (lf 9150539935839179931724) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 140203706269886) (lf 7969786150348663422988) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12013887651) (lf 1144019867529101376) (lf 12013887651) (lf 12013887651)) (node (lf 14564253893) (lf 9371864818334892130348) (lf 14564253893) (lf 14564253893)) (node (lf 53332689952801) (lf 9372063014101892137072) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 828753601236353050) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79174032212100) (lf 3506545) (lf 909828290939273254) (lf 79174032212100)) (node (lf 11745452199) (lf 123151745187864) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192721) (lf 1117012562409111604) (lf 62128917192721) (lf 62128917192721)) (node (lf 130857723052202) (lf 972858892500008980) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1204243) (lf 94567060111404) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 94561490010152) (lf 16711688377) (lf 16711688377)) (node (lf 122610110882003) (lf 9371972912422530613306) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023635) (lf 936859782294929482) (lf 2023635) (lf 2023635))) (node (node (lf 2214846491) (lf 864793387331960843) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 1144031961552699432) (lf 13624713411) (lf 13624713411)) (node (lf 15101305051) (lf 9371927890719907987540) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 7674593213570546450452) (lf 3162383) (lf 3162383))) (node (node (lf 1026915284114751620) (lf 1026938369496236043) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712265) (lf 8486484153190006341676) (lf 1712265) (lf 1712265)) (node (lf 1859683) (lf 134704671031384) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 828753601639006240) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3375445) (lf 8191327234213792120864) (lf 286739)) (node (lf 10994520702000933650442) (lf 1080987064931844192) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1495239061920104516) (lf 1008908577555300404) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 195719848296484) (lf 1103472079396962336) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 11610988677) (lf 3506559) (lf 8191327243009885143088) (lf 11610988677)) (node (lf 106114751783085) (lf 981890277923356696) (lf 106114751783085) (lf 106114751783085)) (node (lf 8855446076609906966672) (lf 8043645209526441345082) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13503521126143398363182) (lf 738678308946083872) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295408787) (lf 1035922479140667403) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956091) (lf 125351036878888) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526426882133) (lf 9371900858127027437632) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783959) (lf 7969660049559096819724) (lf 17114783959) (lf 17114783959))) (node (node (lf 1318945) (lf 1080966174210916410) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 1035922479140732972) (lf 125908377182403) (lf 125908377182403)) (node (lf 105785658228184424664121374) (lf 9150593984532266614870) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293467) (lf 6493992586751244533782) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335443) (lf 3277151) (lf 7969786163542802956324) (lf 1335443)) (node (lf 97318390292645) (lf 3489988632) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 954875276826345524) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577847527) (lf 134704134553680) (lf 16577847527) (lf 16577847527))) (node (node (lf 1302667) (lf 117653515730951) (lf 8191327257303536304202) (lf 1302667)) (node (lf 1532083) (lf 1080980466318344216) (lf 1532083) (lf 1532083)) (node (lf 8043744303020015894674) (lf 8043735281518988918842) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452463) (lf 792724803009511462) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 48930482233365) (lf 116553870114823) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819325087) (lf 954868679756480552) (lf 12819325087) (lf 12819325087)) (node (lf 15101272279) (lf 9371954901322555981888) (lf 15101272279) (lf 15101272279)) (node (lf 16376496348) (lf 7010501415318493364236) (lf 16376496348) (lf 16376496348))) (node (node (lf 1335331) (lf 981890277923356683) (lf 1335331) (lf 1335331)) (node (lf 12027736550504384708614) (lf 7896071249239915102252) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 140202699612319) (lf 9372063002007264231514) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162411) (lf 7969849206241004863510) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3408231) (lf 8191291207615796346916) (lf 13221601413)) (node (lf 4228259887) (lf 1008900880973791256) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 1144030862041055284) (lf 13893198023) (lf 13893198023)) (node (lf 2040037) (lf 792710509358350348) (lf 2040037) (lf 2040037))) (node (node (lf 5436219409) (lf 9060122664) (lf 5436219409) (lf 5436219409)) (node (lf 16577405095) (lf 1080987063388209176) (lf 16577405095) (lf 16577405095)) (node (lf 9003002017000365523092) (lf 8486484160886587736122) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974947) (lf 107764488667204) (lf 974947) (lf 974947))) (node (node (lf 14832328853) (lf 126450682724363) (lf 14832328853) (lf 14832328853)) (node (lf 106115288670369) (lf 981901273039798312) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610379350219) (lf 8265123241897275113548) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260675) (lf 828744804740546580) (lf 3260675) (lf 3260675))) (node (node (lf 55528894275619) (lf 1035940071326973963) (lf 55528894275619) (lf 55528894275619)) (node (lf 1712327) (lf 8412670155297269645356) (lf 1712327) (lf 1712327)) (node (lf 1585320401457250336) (lf 134700510281754) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277119) (lf 891813891624452122) (lf 3277119) (lf 3277119)))) (node (node (node (lf 352267) (lf 3252619) (lf 1071957877524906022) (lf 352267)) (node (lf 16040452263) (lf 136347495333912) (lf 16040452263) (lf 16040452263)) (node (lf 14027448525) (lf 1080987063388209204) (lf 14027448525) (lf 14027448525)) (node (lf 1941733) (lf 720658412878430230) (lf 1941733) (lf 1941733))) (node (node (lf 10134659219) (lf 837764092583575563) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 954857684640038952) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441649815) (lf 9372026955618059157562) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 999917873659625560) (lf 1728691) (lf 1728691))) (node (node (lf 2080595991) (lf 954865381221548043) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 1144034160575987752) (lf 14161600707) (lf 14161600707)) (node (lf 15101305045) (lf 9150593983432754987092) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 7674638249566820237332) (lf 3293455) (lf 3293455))) (node (node (lf 10846892702916925472774) (lf 1117010364392734806) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 99739700883462732043010058) (lf 8412724198492798189612) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 6913024067) (lf 1103466580496564236) (lf 6913024067) (lf 6913024067)) (node (lf 3342663) (lf 7674638256163890004000) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 7674593222366639472676) (lf 1106053)) (node (lf 11611234467) (lf 1035953265466703883) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082885) (lf 1116994970222805044) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676933) (lf 1103489671851704356) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046280383705464964) (lf 94560952975371) (lf 972886383511928902) (lf 7527046280383705464964)) (node (lf 132504104607917) (lf 1080969471201902616) (lf 132504104607917) (lf 132504104607917)) (node (lf 5704933395) (lf 8855301948771138011194) (lf 5704933395) (lf 5704933395)) (node (lf 17114734831) (lf 936836692550746144) (lf 17114734831) (lf 17114734831))) (node (node (lf 47830433718291) (lf 1144008872412823596) (lf 47830433718291) (lf 47830433718291)) (node (lf 11732417495893935505438) (lf 139646432870440) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66526426882073) (lf 8486466149786613104704) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023639) (lf 6272568601973985820684) (lf 2023639) (lf 2023639))) (node (node (lf 10625612834976808763408) (lf 1116994971498381370) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15369674949) (lf 7084387488397454164012) (lf 15369674949) (lf 15369674949)) (node (lf 123710025195727) (lf 9150611998930776129622) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 7674593214670058078230) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1089541) (lf 3408225) (lf 999900283352629284) (lf 1089541)) (node (lf 97318390243469) (lf 117653515862040) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 1026932871938015284) (lf 6376005711) (lf 6376005711)) (node (lf 131407143526599) (lf 1103500668712976446) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433735) (lf 123154362794008) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 1008923970718318616) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 8855392020763685584954) (lf 48933972254741) (lf 48933972254741)) (node (lf 202317723713616) (lf 972868788104658982) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 85232590957989897410068490) (lf 117653515960331) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17114325167) (lf 1026926274868150312) (lf 17114325167) (lf 17114325167)) (node (lf 136904298930389) (lf 9371972915721065496640) (lf 136904298930389) (lf 136904298930389)) (node (lf 1720444884563640382) (lf 8781388846397831544844) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3422871587) (lf 1026926277217255488) (lf 3422871587) (lf 3422871587)) (node (lf 14430036163) (lf 8486367059599694495788) (lf 14430036163) (lf 14430036163)) (node (lf 8265145767599913156766) (lf 9371972933313251541088) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391789) (lf 7969930271034297679894) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3285391) (lf 828755801064947750) (lf 1105927)) (node (lf 7449468971) (lf 1116987273641295896) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 1035945568885194804) (lf 16040714439) (lf 16040714439)) (node (lf 16040960171) (lf 936825697434468364) (lf 16040960171) (lf 16040960171))) (node (node (lf 14026940557) (lf 105557411561479) (lf 14026940557) (lf 14026940557)) (node (lf 16577454247) (lf 1080989262411497496) (lf 16577454247) (lf 16577454247)) (node (lf 52232775720983) (lf 8412724206189379584058) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 118759604944984) (lf 811059) (lf 811059))) (node (node (lf 14832377997) (lf 136347495333895) (lf 14832377997) (lf 14832377997)) (node (lf 106115624206496) (lf 1080980466318344232) (lf 106115624206496) (lf 106115624206496)) (node (lf 122610245066955) (lf 9150621000632472748108) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 7674566191972782178324) (lf 3514795) (lf 3514795))) (node (node (lf 55528894341157) (lf 1035944469373550603) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630345) (lf 9371900847131911159852) (lf 1630345) (lf 1630345)) (node (lf 123710025179297) (lf 134701584023594) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522881) (lf 6125057710773940551712) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1400971) (lf 3449251) (lf 999900283755282474) (lf 1400971)) (node (lf 35737416622121) (lf 954865381221548056) (lf 35737416622121) (lf 35737416622121)) (node (lf 16174948559) (lf 1080989262411497524) (lf 16174948559) (lf 16174948559)) (node (lf 16175177933) (lf 101165137199126) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403111059) (lf 918828887084204043) (lf 10403111059) (lf 10403111059)) (node (lf 104466155454634) (lf 1026915279751708712) (lf 104466155454634) (lf 104466155454634)) (node (lf 135804653068487) (lf 8043699256020504772672) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007253) (lf 5682263784414951669772) (lf 2007253) (lf 2007253))) (node (node (lf 6375596055) (lf 981886982408585274) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 1117018059967332392) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1810645) (lf 9150611997831264501844) (lf 1810645) (lf 1810645)) (node (lf 3227925) (lf 999900282278887444) (lf 3227925) (lf 3227925))) (node (node (lf 10847144907794593103878) (lf 1035947770123173978) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893214411) (lf 8855464070661142249516) (lf 13893214411) (lf 13893214411)) (node (lf 15369789635) (lf 1103478675661520916) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 936849888300892192) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597573) (lf 3178841) (lf 828755800930730020) (lf 1597573)) (node (lf 6862972516324592599178) (lf 1080990361923141643) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 963875879145439284) (lf 121509793849485) (lf 121509793849485)) (node (lf 1892455) (lf 1103503965503078436) (lf 1892455) (lf 1892455))) (node (node (lf 647199) (lf 9328558104) (lf 7969885257028256448574) (lf 647199)) (node (lf 1080969475564880044) (lf 981896874993221656) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698586323) (lf 7896125300132025040954) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735759) (lf 765702105733611556) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10256777031044682629126) (lf 102263909990452) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691405471) (lf 963872580610506792) (lf 106115691405471) (lf 106115691405471)) (node (lf 66526963769369) (lf 8265123235300205346880) (lf 66526963769369) (lf 66526963769369)) (node (lf 206716307161176) (lf 7453178237092054122508) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12953329823) (lf 918839882200645643) (lf 12953329823) (lf 12953329823)) (node (lf 117111747289221) (lf 8043618180232095678508) (lf 117111747289221) (lf 117111747289221)) (node (lf 140202833862871) (lf 9372026971011221946454) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162407) (lf 7305703369191469744150) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 7674701308757696561188) (lf 4630683653)) (node (lf 792728653582860428) (lf 136347495235608) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 1144026463994478644) (lf 7449731147) (lf 7449731147)) (node (lf 131407143297191) (lf 1103500669920936016) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695919) (lf 126452897726488) (lf 1695919) (lf 1695919)) (node (lf 1387137825643986964) (lf 1144031961552699416) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522401300) (lf 8265105217603160948794) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 132507192107217) (lf 101166882029616) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14698111123) (lf 123151745187847) (lf 14698111123) (lf 14698111123)) (node (lf 4362592305) (lf 954875276826345512) (lf 4362592305) (lf 4362592305)) (node (lf 1794139) (lf 9372026958916594040896) (lf 1794139) (lf 1794139)) (node (lf 140203773386943) (lf 7674611223571009454092) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15235063971) (lf 1080969472745799744) (lf 15235063971) (lf 15235063971)) (node (lf 15503909063) (lf 7896125292435443646508) (lf 15503909063) (lf 15503909063)) (node (lf 9371950412022486253726) (lf 9372063005305799114848) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3211569) (lf 6051252716781923729434) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122439) (lf 3408241) (lf 8781442903887011250214) (lf 1122439)) (node (lf 11879702699) (lf 112155286732824) (lf 11879702699) (lf 11879702699)) (node (lf 53331750412365) (lf 1008926169741606964) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040681643) (lf 747678911131074580) (lf 16040681643) (lf 16040681643))) (node (node (lf 11879587985) (lf 123154362794024) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974287270038) (lf 1144040757645852696) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232641372183) (lf 9371954898024021098554) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007267) (lf 909834885995774020) (lf 2007267) (lf 2007267))) (node (node (lf 120957017735308) (lf 139646432870407) (lf 120957017735308) (lf 120957017735308)) (node (lf 5033730115) (lf 1008923970718318632) (lf 5033730115) (lf 5033730115)) (node (lf 999920078253867210) (lf 8412679184486756958292) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244301) (lf 7010501419716539875348) (lf 3244301) (lf 3244301))) (node (node (lf 94569074278532) (lf 981902375571374166) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564237449) (lf 8855401020266358947884) (lf 14564237449) (lf 14564237449)) (node (lf 1013431976714764448) (lf 134703328854084) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227973) (lf 7453223284083444187168) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9887797105876965343236) (lf 3187075) (lf 972878686393663536) (lf 9887797105876965343236)) (node (lf 62125695672361) (lf 1026922976333217816) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027432081) (lf 1117019159478976564) (lf 14027432081) (lf 14027432081)) (node (lf 15906480301) (lf 1071939183813967894) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161240211) (lf 963864884028997643) (lf 14161240211) (lf 14161240211)) (node (lf 855786745484361882) (lf 1144008871808172072) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076798002144061571270) (lf 9371864829330008408128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 6272559594774731063308) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819112095) (lf 1008908580172857402) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021381) (lf 837764092583641132) (lf 55531042021381) (lf 55531042021381)) (node (lf 69825498701915) (lf 9372062998708729348180) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 7674737328758622568468) (lf 3227927) (lf 3227927))) (node (node (lf 1035923583015338118) (lf 1117012563415990362) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698537163) (lf 9371981911925203976236) (lf 14698537163) (lf 14698537163)) (node (lf 15504007331) (lf 1103469879702585366) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 7674728328156437577760) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p36715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d36440874c8f3b22043ee474f91021e7236dc86b0db500563a780148e9b1d3400a474b8e96005290ec2ef02e2095418b521982ce4862886c0772219100e03c8402812f01cc04b41ff80c607fa10fc077043d432603b90c889971bdc265412780c2049a30ec6f50c39134637b84d0899b1bdc26644c98dee1322267c6f7099d1c9e3798726a4371e5c0cb514580c2010c8a2521980da03ac09952178c0200d290ac67b0e5d455e021806122ad484e33f8424878701941e15211830216fa907c5bb0b7a48362528564a41719cc12147d190621f423fbc7d50fed1e1e43f8786a41301ac063822b007601f2903c0e902520462902c0310749480e03a818723e548060ea90c6a3ff00cc1d247b183720792107c7b1041d1db622a864081471db405151fd8086017c8ab51fb808e43828fcc52f0bc947de02390f6a3eb038c22480c0a3e7038c8f8c44b018145d68ba8080a3df121c2f251ed80c2049c00d91448ef3215c3bc51eb8d6a11aa8f4c343032d479e2eb8504a3cb01bc8bf51a58c4e21b4427419da34a06728f1c36107e507d60fa80a2a3c3038c8ee51df8fce1fce44087f2a3bb01dc12f80c0a3b70a6406045938e66164a8b4c0a322d2046a8ecc0d523ab018c13080c0851305c403691d483b307641838288a3af112c2df51d581da45fa8e9c47f0181474605682a28ecf028c3b3887f100611aa3b8c771014546ee2e391baa39f1d9c05141e983d207c2436c88310da1b6a8e6c6cb0545459e2e3846c83eb459c0fa51cb8e660c623e7c8570f9d4536051914d033947263bf878a8f6720c43d951c780c2062c2768126a38305c403691c08fbf21bc3ef51c58376090a8e1c6c521ad1fbe3ea87eea3830c5c09987d110621e3a8bad175014546fe0268233237b06ec0ef47698ed2028a8b1c2ef0146458c09950d58146435423451bb814611b486ad0d50ecd46e61a482e4a36f2a0c1818a6ca36b0c0c671516180a24582105c2ef041546ce24c857d0a8946c62be8db6a35f098c19d51ad892a12e28d5c06f041546a68ca8203234f1eb443c51a58efe1e5a8d1c05f008a451287ac05f008a43d28d0c72505d1467e40687d50ec946763d988310ec51eb643287aca33702a405a8066a333125428e913aa32f43fc2e651958df61c72412c8831049464e2e69191a1fe1c7a43ac87710e91dbe3b780a2903b207441f888e9023220c408518f83520d5a8c6c7030b021ce2442c887110a44da8c5c44d0181462622c85baa2c306e40ef47b1814645843d847af90fe1eba8c3c303172946162ea8504a30706340605181836a18940fb47a390de1e8a8bfc059014645a408f45db81c2176c0d6475d91021d728bed0b91081454e30486db22a621028bdc7a122f322043d85167a2ce1e8a8b7c05b22dd45de0b380a300fe45d63b3887f0eb51d4e3f780a30ea61dc23b5c76b014545ce1ae917181460eb43b587e990de1fa23d3c7a710621fb28b7c1b503e145b61b084df07651f0e07687c28f7f01f4144875d11021efa033c04500cd45ae03c844701811f0e3e180a28eff21bc3bf51698efe459e437876a8f871db487781188ea31d443e15165809a077a3bdc87f0ef51e3642b878c8f1322043c447e590fe1f928b1c78922c322043b4515f869a0cea8aec7930331456e0658197014645368a68792a2b302a414e515781a2019a3c0c78110ae1e928aac7950eeb22043ba5153910e21aa8a8c7510f4d453e066819683d31e9c05187510edd07860f0801d03d1051603a80f702891ef614480a30f7a453643f8766a297018c13681b903fd218e44686b90eab1d5443151498df61d6439b5147803e00cc0ef514581b2019a8a1c075028942ee37d90baa2831bec89fc50b0e3d44f637b83910aea13220e1c1c3038a1bc289dc4bb0eaf205c38f875710f51d663ac8884a273022c21751378df61ce289ac8730f8b220c3e247598eb221c438f5133817e16f2898c70b0de60b9c393512f8df61c7a896d0eb006944ae2e68493107244a640984baa24f0a145fb51258b9620444418836a24712642a25121860e2e3288fc495097544762b5872e902721dc409511b8e0e1d0a88cc80f1047221c41151179046221c43851158352179240cc8871031444e1ab911185360a4c06046bd8d7a1cba887c6df21954436134821ea21715d433d839d084944261c080150fb621fc3a551078ce215ac1fd8424a20b1cd435b8885110e2172881c71b2203172c87fc87510ee20e287ec493097143ee0de81bb05f943e627c84f3020143de02f90f581b6019a283c36d0a0d1e7e3cf887f0f7943ce22a818b09f216da001c0050006000421a84db0756046c878c7eb21df215c3c050ed816602e401a50eb837a06fc37850e988b20302873c0f5095d43960c085b6a1c715fc2e750e181b2437e02f8066905b21fc41650dd8ae210ba86dc67f0e5d436637987070e4d435e06f834f0545435643f8802a1a70994358450780f2113c20145018a0e1b9c28045b98ba61cba20bc07906ce105a2dac5b9017a16d2868c1810bb2112c2dd4417882e111c20150cf8cfe433637090cb8af21cba864c1c1043d431e38e8609218b21cc421c8831085430e33f90c18ae21cba85fc4750912030285ec6fb0c821a0485dc71d0e6e21c485cc887110942de37f85170e3d42d625084a3006942ce2be84990a85) (ReplayFast.packedGroup 6 0x26342b3889300d201b4035894f060e0c2c4de890f25e2050470585611bde0c7c18e85970112030297bc21905f944ee08191db144a1bec248849f094a275c4f5850f22754bd62fa8662a5e30c342b3814105f24bbe371872ea5cf06a41aa5191a5ce275c28c81031072040c8c892e713ae146497792e913f201c403585cb0af64bc443987fb0822273c961c56b25854bce2b692daa5e3476c51292e713ae146489752efa5d227e48ed8a250922129425d89eb1022160497652e7a322476c51292e7093e127496689f913d620942bf851325db20dc2e552e7a322476c51286fb0aee253c460851f0e3e21ec41e83030b9626342bd857f13f24b6e0a08560a323464428f88c0a32346444eb91db144a1bec449806900da01c438d887310e2209485c92cd25b6151c39c89f9061a15a40878111129e0c0c4c681410aca4b9c17c52dba322275c41292cd23b628942bd857f13f215a496d52eb8e2e1bc296ec9f925b315fc2a352cd80da01c4248849f259946468ed8a250df614648c881030a324ba44fc92d925b94ba6036807125361254894d129104d4b6696c856d0b8e063c28c91db144a1bec0a0815f00961c7c08191db144a1bec449806910e621c440890b909761ce4248830d0aca0be407992e7856a100401a52dd8a324b742e652e5a3b644bc51252e3872610ba970c79d10094b768ed8a250b0227ac2bf92dd13f14b7e439871ea5bb12942bd856d25b715840a092d9a53a263241cc8371072204443a84bb0da21c7a96bc1950ba14b561bc8606a5a7044426745f78bf217dc01a52d188ba172a967c519097612e408183792567058c217818f08ba1742955c49f0abd476e9598a0b0ae64aaa148c29123b54b362a489f8a5971a8434f80c1258e12342f052c98d420302963c1a703420302962c66f0e5d4b0e1fd855ea58314d42ee43c5878a132295fc06d00e2159c2b792bd93f24a6c4eb52bb852e0d5a95cc2190cc94ad6038806b0ad215ac4eb89cf255a104c95a8a1ea5674acc955d2a925561cbc371894f06060c2c4c6890f256f086417b52ab929e0c0c18392aaa56701b4038806b0aee15b42bc92b313ae27e44e78a1f253620a43ff8413256b0df43268a16a56701b403885770ada15e44eb89f9139e4a6c95692b18ffe20a2957c2970d994ab6038806b25494aae4c6832113794aa6339890f254f0c2c4a752a588c61042951d1b32543209c43a871ea53f112c24680c0a53b0c0c4a7529b892a152294cc05b0fda1fa48a8876b001607c294bc071087e1fc294ac07301a60302949c01b03bd49062b58564832f065c920807ca52301440f2528f8eba1f9a946c18101c247c242cc05909be2164878811ea5171bd40f252898bf6198a943c76f0fa20c5a942c57302c54a0e131834923994a062d384a50abd49fe33f842c8ba702b42fd92288aa315442e985bb0b6e49f63878742a4f701f49208198a4f312942b385950abd0206064803d081a020291dc66f2475485e26b811e8c77180c90b46378c6e18ec37852778dee1cba93ac07302c149ce2bb872ea4e347f40ad526f8af2025a936c59f0bb90dc629d82e886df0dc41b786f0841f01bc12a82ef041d49ae34f8740a4d312542a151cd81c64732824c4550785411682484552089499e21b87f0a4cb1c3c2cf8744a4c719c433452618036437a92fc66d24bb1a5c333525b84ca1b14150476788721d9a364c6c90e5d496633b872ea4af0cec15782fca4ab19e41225253863e0302928c263031a47ca927c18d21d14936358924b8bf619a2924c52b093a44f2923c5c908d149161ae83aaa4871a6406052418eba1e5291fc013075948de22c9236a47b0b6416986f0a1d309c4874523b8bea19a291cc66d0cd148de39f9228a46b103403f52338b920662918c631078548be08d8015a1de0052916c6f30e5d48ae26f811ea2bb1fc48ae522984e21ac2913c4b70219489687d81dea4470d941e15221808e437a90fc35d0759481e3878740a3eb19cc12051eb8ce21cba8f1c61b03c1473e0ab872ea3030dac1b486f0a2ef05cc3f851758e1e167c3a0516d808a437a8b3c83d0b95221e08988838aee057a440c1270e2e0b72171c031024d0b6e16d86e905c51e9e3d383ac8f7f01ac3df487f80d645d20f4c05b03d107d602d81f490ef03148bb486f819e47aa105c06f041521ae21b916690cb01c48f14593888a164a144c2590511216e02e918090b310f48b6485782d2481a429c06523e904ce036813283df016c0f7408180d60202106c06f041904d60368134826f01b409b43af80ba0eba1d6c05d075901f6035807c87e301c41f843ab80ba0eaa1d9c05d07650ec602e83b083e7016c0f941f780b607da0f8c05b03e1047e02c811e8237016408d411d80b2047208cc05902310fbe03883ee80ff01ac03f408380d6020a428c463081d0fce03883f280cf0184033484590ee214240dc87710351eae43b87aa907f21dc42247fb91061fea3dbc8830f6d208643788208eef21bc3bb47f190fe473a3a5c87f0e951f6643f87f08faf1f643eb47cb8fb21f2a3ddc7d90f7520f641f883c905720fc4154817907e205a400c83f1001213643288528fff21943ff484790ca211a36dc8870db520ce443884c8fab1f5442d48318faa20ca406c7d510191f8e3ea87e2905f20c442c47dd90ae20ba3ccc8570f31)) (q (ReplayFast.packedGroup 6 0x4a149d0c0f122850f162cf85290bba12741e284fea73f4b1c9c7539d8d461d0a4a3c12705c9238e9ce88e303a2251a9cec1d703a6233a9cdc06303fe00ac060539990e6210c30353978e1a1d029cac6fd0e354e4e24e92eaa7231b5c15f538f8ae617829c6c711064e1d1289ad38d108e182436786d70e3a44d415f538d8f8e21e415f86d30e394e2e0ea82bf0f8e1f2442388170c121b5425d53898daa12d430653878e5a057c0ae804b012d4e161fd842ca70717d41098664a7031c5c27f537f8afe150a9bec67f012a090a9bdc389073600d2902c01b2409492e03c807724954d8e13986b8a6b320fc43048f1a6c64d6447853799032138a79dc22b1e754dde0e9860ea66b14cc99a537580f201d42b68562a4b7496c1ac53738a624cd29b1c30526c5005600a8856a6e311ec2f2536fa1721cda92ec66d24b94db640b84b8a6d701cc014801900ea044c0b046758cea1cba9b4c57908554d9e334866b0cda1ac29b2c6810e6d4d562b39354a6c70c0c475536180e6006403b802b03ca09129afc53509914d760398077052e4d0a9adc72d04854d4e039807526a54d66185891ea6af15bc2948e0aa6ab01e403a85990ac54d4e2b981a902bd4d4628d911ea69b01e403a856926994d3e24985110975221e0398029003201d4443815aa69b127c2b2534b8e5a057a9a4c62b0de14d1e039801900ee00ac3979345a51609129a1c67904854d064238606a67f02c405282a2a67b091499dc0190056079292ec07900ee497299cc59f0bbd4cde2bf8544a66b1c2439353338d2e1b32998c267038207fa0e4c04f012d071e0e381c90de14cbe0dc81fea3bf10ec1b083b323be0fca996c5d70b794cae071848ea653037c1a7829ca64f10fc1b0862507654c9631283b0a64701c421e87f0a15f09640bc876aa013170c2c85007a01242bc2e39006a013170c2e49008a64303541188096a63f1c0439b531d81be4c6e0bf80c0a633037c0c080c0a62f097c11793158376087a442c88510e14c4e24a8544a623183c862871ca60f018498352db894a4b6a987d303018201d417e530d8812101c783530b8d724c263aa8878a60f019428053058a820fba8cec225233946ae0288112a33b01f48ce91aa826705bc0768132a44f00fc913530380ee09a406053018ce21992211c423012e19e424752ff81fa450a8b4c05922d14bf602a8034a5f717f497cc7150de14b7612581b304460832152c2f322190a7e15280ab053d4b3618d82af05ed4af62bc809502c5454e8a98358a5531a0c35c5251944616048edc80f21721cd25d4cc1906162ea28a9d2510bc9275e4eb850d0b02288c186881106aa20dc0c785cc944b17a43044a238926143425d4a1f89aa12ea50bc629106621024ebc49313ad282e2f4915293f320f444749d78a1a463425d88131115273e2b7872e921f15bc264431fa5520c7a414c57324590c7e18f8a0b0ae64b3218fc829142e0c7c3278a2290534af44fc807100da476c51292d910521ffc50f890f13ae01ac966857913d6273a50fc66d0ce2287c95689cea59b0c7c9168a22921f0c7c51186f30aee243a95fc49f22794af618f8a230ada1bcc48752b5893e1322959c66d0e5d4a9e22c86b0a4f3035c247490fa54e243c4c6c6730e5d253e06b8096918315fc2e648938ad2127c265454b87f649e218fc31f10e6476c8ca8a24863f152c336882500da01c44498a0b257e1cbc37086f7063e4af2449c54b0cda224c41291db144a01b403892d913f24a9c487872f00da01bc4a78303131a08640a08e08912720943fd91db144a01b403888928a9720943fd91db144a01b4038854b257e282c449d2b525b9152e50f88250ff6224c038854b141623044eb92cd099e0de44288391139d23064608a170ff6224c8ed8a250df61464956871b254e273c43d890f0ce220f44de8379256526f640888430c0e1b5425c454b9182285c3fd889300e201ac2a589cf137a275c4f5c37d082526f641292cd0a6a132a2a5c8c1142e2094421889323b6289403680710ce226f44eb92cd099e132c1bc85290c0e27ac2f386d50a9627e41fd86690cc6157c13585970d61152e2c3854a937b20940368071253627e41fd92f906f226f297cc071104a01b494d89f924f227ac28792e58926204425c51918cde464289dc49f099d230633788c110e6209489d8a0b257e464637a872ea277230443987fb2276273c956864d143d44ee89d837900e22304439882500da224c8c889d7253627e4337851910f620f42b592a7121e4ace04a92b2a27701c44608873104a01b4449919113ae4a6c4fc866f0a3221c485c881123b6289425c849125ca44ec4e752f18ad602540a08160a27715ac37d85f507f6157c89d8662a5cb230443987fb00e201ac2095191a3b628940368071259a4b644fc8569072e133a8a0c7170a1144fe38b82de9183476c51286fb227e2304505889323b6289437d871f0a32144c4eb89eb072e133624e84cc9183224c8c8914111824a761cb84d0a283476c8a08a24a32315bc460c9d711824b9289dc6810af61cd2705c49d0995230628e88c0937b11ec883439d873a1872449d2a9112627e48c88a0b020601b40388573129e0c1c4de81a90e5e1bdc37a89d7142e4a6c24a92e9104e142c40985e5097a11ec1be89ce91274aa489d91911416159c397831fa53a) (q (ReplayFast.packedGroup 6 0x9fc46847b78a5613223dac535295108b6116866d12a508b6468822d12b619cc33787b711d225243dc81d3107e2894324831e845b234481587b50d0208b23dbc06b00de529a3dac06b00de19cc35c88e910be1edc33794a4845b01b4038806b00de528c339866f0ce223a44a4892b03a608b43dc87b50f7621d441f882310d21c6c9bb86090d76142c1bc837d0daa118c2a48933128624eca54c49f121d529e339866f11d252964a481d30459528e37c86fb12c60c9c3a154a1864e4ef2815c8d100e201bc33686730cde0a7c474894903c2074c80e86592055527e0e98a24a93b00bc00d81e4a937100c91d54998d764c2439054978dde0b82a4ac34f28ed0ebe1ae83aea92711640c6873f0b754ea60da93a8a9230c0c1808a5ca91f15bc2654dc58e0a1bfc3818dc4a91b036c151548b8c1e52269ac86b8a90f232c8a488c4a77303fc9dc50e980be034487454858b9211b2a41c49f0ac152062ff8034a8ff31e41818ce48eb31bec3ac547d86be101c1f7547b88a2156c2dd54798ce218041fc8662a8ef037c0d6829d054651d62b99444a8e751cc682850f1a5951ce28685131a1951c610c8240942f17a45128683142d51be37286df0dd6070ca36c26103fd4b86206803d019210d41ae92e1248a1f9c3f4879d100e0e0428d8468a5c3103401e80c90a2214541c092e108d151ae28885150a2e35ba3a9c06d00ba13540b9875324894e6637e85e927321c72a1cc5e928721c7245bc8b700ca0184286851911622314280857b11b94f2631293c8a4df029c00b926ea8d315e40b154678dc21b7428454658cf61bd486047598eb21cd29e9c1b127a5518e8a881f0a8c31754a2fc53f0b6d065e0628196a8bb2374462545ba60e2782a2cc6e728af1bbc17254558ad610aaa29c0c500fd49662b89258a8a31bac267544f90f21c82a26c1b103dd512e3418626a8931bfc38f516f84a645baa23c8852329511633c872ea7a708049e95443816e029c15154418046005c37b8112a87f3b9c2058e56a87b05049e853db8e224f6aa1dc303132550e636d8870a86f1fac3f490ef0ed6002408d54358dd61b94282487780da21daa19c61b252150c637d8734a85f0fec331542d8cfe0254217542ba32e1c82a14c5690e5d509e43d818f284b20f42e65405816a029c0d693fe91bb2374a029423a7be22aa46ec8dd0e4a501405a80a70046005c0d693ff0a72044aa10c57924b150161739404a82717a4303540591ba14cc05c80b500be3b649eb85bca7ff017c9ff53f78c4a1ae289ed28f00fd28660f289d58cfa1cba4e6c109097d237646e80b7016a029c031805f002e009475b9131035a3a64328864f05463b1c0f28eab04024fdc44a48dd939a237c44a851528261c2446e49cda26244f400b80250e16275432889cd0c9e0794a0249d59136250428a851b126a505449849cd88ba019402f83eb0c9e281c50c8463139a0e444ea851b117550160ea80b5014e018402f8e71035a3a3c0969404a837248c0ea89b6a82f1c24a0a540f860e24c2a05c06300be3ad2a03c2011d8d44f6a05913d280b225445580b7014e017c00b80251136194432782a31186079445d828503aa3a829ecc0b9016a019403085bd280e16ea89ec64f281602d405381ad281e50149ec80b700be005c01281e5282e44f4a0d8ee91d324fdc10091cd1d8d506e02f8eaaa27b5014a0b8017004a0794030805f0046504ca0d913d0226507e72e812b1ce144f6a0280b9016a029c02f94150b6e127c328913d091e3aa2a09c8df28261454a0a88dca83702dc053806100be008c00b82012836044c32882a3283b39d40958e60a837501405c80b7016a029c02f94150b6e127c328913d0546123c7625417802e00940f280232836506474e8113282a505c28a88df12820754503541b80c6017c75b541980c6018402f8e7300c6017c0958e5e9d3b018c02f8e9ca82f005c01281e500c6017c46e893513ca075474e541580ca018424e8504a827237c28d88daa80b02e405a87092809504624f856907b21322a05c2e72815503ea0793d91cfb0194030805f1dde39f426d8ee4a81f502c173806127b2019428089a9281b0c1c49a540ba7b250263858726a80f129428254058e0e16f2a01ced7025a39da9ffd3ff1cc6018402f9401825239da9ffc05f1d294ff60fb8781023d4fee73c81291cc93a6e0118017022539a6030805f1cfa39a474d53f985ce06b2734c1291cd14fde46f819511b1426684c862521394fd64e3830712c14fce39c9167a2ce223a9f8c56d028205729f7c8d9060e233a9ecc72527b14fb61908356a7d7226c451c30311454fa6181896c91c7238c473890b83a2075448553e792da246c08488a2a7cb15b439753e392fe4f861818940a7bf0c1c44d53dd860625929edc06300c20cc415782e4a7b30f8c02f8ed4a7af018c030832705b5447633f911ca7ab042451153d3849a07a29e8c2af05f14f3e0c184ef024d4f362b68162a79706c49e4c25b03e14f1e3ef87f4a78b17ec33553c3817a02b40d653c1883a4efe1b38402a77b1c443a153bb84a2031c3b553b98ab2450a9dbc5a922854ed62a08136a33b092c8ce53b382de03b408f53b186960bda9d7c4a706eb0dd437853ad814e02941b3805300694eae2ad8506a753094c0fb53a7860e30529d2c52f0bba4c1c85f53a382be) (ReplayFast.packedGroup 6 0x44ae286912aab9b1bd433d90ca85ff0b5417f4d818afe3602ae5c1d703aa2bd2ac8d591185517fe38a85ff0de157260eb81d515f9571e2c3857f1b1d56fe37586e72b7d0e7e2ba8091073e10baae2c30b176d570e0eb8af2ab830abc9c955bf83f619026c5c5871b1556f637682f6ab77074c58b55b98e261bc2adbc1d116e156d6157832d05ed56ce2b4849f00aa014426755b1a9de44daad7c6f3055e1c2c37855ad89322f22ad5c1d72afd4abe33c92aeab53075470a5101a20244baad3c2af05fd56961848b84a6db4db442455a383ae075457551398af244e288cc37d223156860a88244aa7754ec38d4bab860e2eaaacfd19914a156761838bb0ab37309c1848b8eab2b0c1caca558fab1e308aaccc37d1379565e1858be4ab2b0c2c5dd5593860e0c2c5d8559186122e4aac7c30917155636610958b86122e22ac3d5872b130c1c1858bbcab0f2e541848c2cab0b0c1c5485583860e347aac0c3071a5d55fe0e88b52897f12fc424557d83aa2bfaabdc309183555e62c08734aaef1c2c17382dc906720cc43855758bd21bf48635573a93e2c52ab8c51918d955be0e98b06aadb0abc38a82e0a70312949c0556b8aba1bc2ab4c30718f1559e1858bb4aacb1c1c3a055638dfa1c72ab0c45d0d021b321bac37306e9557e28785191b155576183955b86162eb2aacc2af06360be2aabc4910975555630390c5225d12fe40b84beaaa71bfc68e54d9888e5362aa8c1d51449553e198954d8e221d12895c5812255552e1be90fcaa9315b40a094c30ac1279e4f38744aa8f04c42a35545855e550e19782f6aa8309c4366553faa7e24caa90d52112c554fe181896eaa7b1c3c378553b90e6209485955398e26190288bd1170a9136062c08d80a5a715d41cf92d2aa6f051c2ef5535860632baa99c303192d54c60d493a2a5db2094976552f86023032a96c0952a5714649678720aa530c046095527981e0c046115525860632e2a91c30706063242a90c307193532661818c9899370c0c64d551f860e54761818c8eaa370c0c66a5519981a545e1808c20aa2b0c1c54d5513860e3482a88c3071a4946660849198aa1f0c1c6874d29860e34a2a86c3071a4d542e018801f02254b3e2bc887310f6204441e92ceaa130f742ee550785221b32a82c45d0d6d540e2b8922caa031c4c27f54ff897a53f640b8848a9f71c3432052a18df6146495094e4a9f353b4a5ad4b5111553de0e6861ca9eb1b6425d54f390e61c72a78c8730e4153be186813105f153b638086830e6953ae51286b9040218a2a74c0e30545539e7bc86b51ee941f683e8fe90b8e4202a72c49526fd538e25486f0a233125494d9119097153864de8872a9bf15fca2354dd803e0792a6dc17b06ad536622986cca9af146425f54d583aa44d2a69c01d022553465128cd8a99f0a5412354cda99a0c0c1838c8aa99b30241808c1ca99702ec0d650ff8ba243fc39054c986023062442c8850e3d531e1878cc4a98b16048928a22a9871b8439754c1902e21ec89754bf88f614ec2ee54bd87261872a5dc055085d52e61d094b783ba1872a5ac875232952ce341931ea96305ec06054af84be0a8aa56c3cf0c82194aa55c7070e8952a62898aa6a94f0e5421754a58a32143462d547d8a32146c53753a38ae64e8a93dc0c524f5083e0b8820e8f7f031c3df475388821d4a9a2c7292689512e380944aa33b031c8ce53bb80d64eea857c05b215d49463819250a01310dc8044551830e154242cc17710b121be21c886ea1d301cc87454718ce651c29dac17327694e162b59384a7271bdc9c9521782ee485a211c0d708454c962219324a46b032491a531d84c64c72996c181265951ee01c807c84170954105486b819a21aaa37c43b10c9164e0bc859290b7095c42d535f8ade4d7a50ec56d1439254e2b48952a8a710cca3e542d830e51eaa0bc03928a54f3e2bc942ca38709948e153838ce64e0a9dcc17d024d0f1638783c4a70f03dc9e752db8ada4b6a42bc05910ad4bd633792f4a193061c9dc4f1f8c5a51ba761c52d282d244613390c88eaf08b43ab866d0ce62442753c6d50a9128760a08562921b158437782fc91a3116413580c090773a9c1008ec28fff118c2e547578eae08b43398a1d0af61cb4036807106060c2c4778f1f0ff21ffc411883b0a8e240c0a088d111f6127c2b286592599234648688d1080a52a49c394a508c6172c28d8896a70f1cb40d485e502be035c9c34f1f921a19cc468807100d6104c78f837d11f53c7e038806b11a2104422e841306f24ab4a52872d00da01bc29a85e509a2054c0a38f1f0cb23c723abc22d0eae28729c7c3070606259a50ec6730ffb0c1c18588f48eaf08b44688757294a4ab43fe87f910ea208c50e86732956529c190874506164e3aa55c72d028215842b186ef0cb20bf2a53c30b00da01c448c92d9120528763398303061623ba4f3c6e905ed1d5e116872d0eae22f60d485de8eaf14d4a5394a90cde142c29d852f143a22f44f386ff0eae1eea486c6730cde2432a54c50b11a201c4035837d08261ff441f8813097e12e415e9388a94f19cc18588faa94b19cc1858906a94714d42f2538f8df21c1c38e8914a05706a49c749538282520a488c30b1221234618586730ce223da434c2af05b91eee084934e8f730754304422d8cda254c116867311d2)))) (q (q (ReplayFast.packedGroup 6 0x5cce38b9616ae630884ac354e38e2e538ab94c2b12e515cbe03180b72dc113c627884e989d21bc2b96c30317415cae25296f2ae435c8475f5729856600d2b93c26f03fd5606ac08c72ae4b1b4425c56f9adf257ca6c3c5811b0d5c8e0c4833aae4308047584d9d942a28142be89f0951b2a346ce571fadd20c1c9ee571d8e2e12a415986f0ae3715dc85a8035021e132ab69d6d306020c1c58056d3ada62c0ab8cc57b29695496a928c4cae135c2465d571799e20c0c6435715812a4da2b89c6ef05b95c46532858714c52b0654d81091a1d2ad655a8ac10b0e2adab87cac92e1b15f455f570b80a6044a64ccc99060e0c0460b4c99993230aab84c303189d5c1e2b6813b0ac934b609291409a4f349c2bf8d2c9937326c61657058e165bfab81c0f301ea1bc2b80c673245944ae084912aa5c715e497156ff85660b72b7ec1810b795bee0bf833aadf306040ae56f78af249fab7ac2e905b95bce2b6855eade306b40ad56ef86062352b76c30313155bae4bf858112e15ba648d830112455b9e1808c14adcb0c0c65150958e4a4252107c1b5041d5b8e18794b2adc3018405a833b05b55b7e044815ea7474b1c060808927455b762568560ac2f0ba4b0b56db8dfa366ab10c71d232a5882b6cc30319d95b4e1818b1896770c1c59d490d8bea19cc10c86652d9e5b4c0a0856d121a0bec138873f031a495ab69c6f50bea19cc10c86650cd2114cae6840306e65b4ab6bc6f513195b5637a96c8a96b52d4a1847af8f5e1e4ab69c027043219cc15795cf2a8a4bec17b832d24524c3c36296d18112090ab5bd6b71a7d5456a8a8a70ad9f086496656cd8ce6432a929c6f527c90c7618e9252ad9704e417d56c98ce65b1e2b9872ead7f022414a82429b3b5afc6864a8d9b3a143c6ce851d15195b1600b802700be01941d283eaad8745f439a5667acce2ec2b60c517155d36766808517151535f66be8ae10a223672b5fcd1b0a222a62b5ec57303525acab5dc1410ac95ae617482daac1717742f285a3258d467601e919c9773582c5dc56b7860e3212b5ac495092634429b8c52f26e15ace29791eea3f306a42b991f8aadf55bc5c256b198020c2c64156af8e06207439a56ad86162beab55c0ad0b7d5aa619a813905f15a9e19986a10e854b2e2b992cb0e8156b624a95acabe30cccaf882f688e3120c23880c0ad4b144c6af5481a2220d622fec5fd290151cea398d12ad47050417c56a18b0e56c2b4fc51715a5207640e84e295d70c1c1858aeaad3b4a8c5f0569b892a56c64398871104a42e4ad88544ad334a8c62e48858df62212a27d44f0c115a5e289851917914de69bc8870ad2b543463352a38a264a8a705c52b1c155a4e58b830b15fd5a465eb830b189d5a3e03d8412ad1b11f4b45c677085d467e8cf8468a89f211ca2756898af61a043a4568797e20c2c638568586163112b41c30b18995a0628e850f156d59feaf180c0a6df2fbc1858c6a9aa74dbc42e4d4b9a96161c6a955d5a95659ac2db558fabaa563aabec1d72af9570e0ea95c2acfb04c40ae5597ab2e3182b3dcbfb061631eaaddd57d061656eaabed57d172959e6286954aabc3578463256778da21512b3ac2850d7159ce3dc8a40ac170c1cb054bb9977230a2b38c30b184159be1838c7a956b15fc2c08ab4acdb074c5174bb986162ee2b35d11b08b252aab34c4510b6d474e23791d2aacf00cc2575121a242559c6125667860e2e22ac9d5932b195996aad8c1ca2430c24890566386de0f0ab30c37d235a53f4307565f97ca0c24690565d82ba057cb2dc04b0225596605685bca5471bfc95156578d0259562bd9564aca302fc1359650aca70a14a4c5651a4fa16dc3a3564f81c206b4b26c0bd091d592e140827f1665592613f86b8ac8f129c378564588c609fca4c564387da4a6a3bac7750fcd590600e802f022558fe4138813235958f62c094ecac7720f44335639809e0582b1bc2c705ed58d6b1a8bb3050a2bd2b1ac28104fe2cd2b19c879109a18a2b18c45d0af6172ab17c6810e81574e09895d2ac5b04249a8562b8a36295ab14c74b0fb60e0ab13c1390296444a069c15d02c2034c04b561f89ea1bc297cc6f50be64be2acac495266d0e361c6861cab235654ac8555daaba587a6b8cd710a3e2acab12c27f2615588e15a82f6ac431bf4640561f970a0c2460e43f588960fd4212561d88a216f2010c0750042580ab0dd5f905ed58660709138ac2f049c16d52eda36615f4976561588a2114cab2557baaf62e0ab09cb870612307ab08d61118d215f462e56118b0215fc628560f96060c24573560dac12299c28b8c52ac172e441848c28ac13147c2898a62ac0f57cc17c817f02b9581612f80d50541580e17c82fb00ee57e2b00c07500ee0beaaffc45921c957f605280af035a221aafdc0ad0b6d57e615a82b7006949d603a9274abef06b40af55f5817e02b415055f382ba058406981acabe309ac3a155ef86ee00d2af6c4590e8557ae05f85b6abd30bdc32e86f0abcf04348aa81988ceb1bd433a47b7893a15dc3db47c380b21f0aaf2c49d0f6d578e0d28356abc30c2c5f4494786360abc4a355df8b0e50c2985d30b2329577624e852d0991576e34186b6abb316042898758abaf43ac0ef55d586160c1c5d9454982621522ae9c18f02b95746157833105f1573e157833105ed) (ReplayFast.packedGroup 6 0x3a424d84e291231c6408b80b500c6008c4488885061a5cca45ac3071351224608b871127e9045e01387171442422c388898b022e27c450292a3026255649844117a82a4f844c587172572422c0138a21067a1be402b8117112222c438f88850eb221ec12e883d0b9a172c0c881930872028c3e78303062d045e45a8715110a1d6412e833d0df21b7408b89f70d0615dc95989fa822f42dc438881909324a8c27181170606470245ac8b50e2a22fc37c86e50e3e1d6443986810d06209446190b30cda516e1f68662a82b516c9f0c7171442263ea0a80269317009c5108717282a02e438b80b50e2216f484586e727c202e438b80b50e2216f4373945b14421be438a871f10e242e4979856925721b74a5e898b29da263aa5ec3032115516e05c8717016a1c442de92b914421c6402f853d1ddd514697989709dcb019402f8ee50c4a3bca95cc711257127969cc89e4a82b144c9fbc51f11614f8e1818970a573422c38b93f713e24f8c95c53f7804e1604845930927c71c5c4ef857b0dce4bca9f0d2f326130c0c4cc52b986065baa845c711004e1c5c49a80b9016a019402f85bd12c2160477280270e2e24d44b085811442144c8458027126a25842c08063017202d42de805f1d71422e84587151299464e3408758a11718943ac4a218e2e009c5108959126a23743838d9d8b0225824efc0271b3a16042bf89de944f232c2c088b094431c2c4728717004e02e405a805f002e0094510864d143607940ea87110b7a420c7564a21944e1c5c01380b9016e02d402f87150e2228842de8a2921061ac43418ef2a10728a42c089eea0bf14648c9505d8afe5a6a4c7d2b3131d28560e68a24941f1c3c0328061094a283a508c52b2829283e2d4850894131ae4503d3090e3926ce0318061120b1bb437282e091bf3ac43128ed0804f237c01389050ca228424bfc1cd218d250615792b6920b009c3268a07120a28242f486fd2f3d24163238027928226cc3228a0f004a005c0f2905d1422009c34086a3142a58949858905060609cca38897ea0bb19244d9c027017202dc35893db27c5009e0138a0f1366284482e864f140d417646e857b2aca28543248a090e021a0c7d394b3061a018c03082e705b53e9e2f488891116223442188450eaa53aa4d9c027141e26cc5048fa7294228527d3c6fd0e3a21c485c868329660c34b1293e11f4d416e33e94510c393e9e482897f1f27278410c95bc93c319cc95c4027804e26ce03180650bf61c543204027941e26cc05380b70546282401389e114221bf438e88790eaa4fda4f0c28500ca018446e857b2aca2854341908b21063e9c26f872528b5009e5048a0f13660a1405380b70546018c82f8683142a009c508965511b9009e5048a0f014e02dc151806313660a1482f8683142a019482d862300c23e4c05c80270e324174329871d0a16136c97a85f50cde21e44f087ad260e16a41018403039a52f282eca0f1366282437e871d10f21d543d680a7016e0a8c14280632f46281c2fa866f27ee417410183dd29ed4fde142806500be4fdc76057a38e325e863028652af3f48044a0579d8c7e5c9aa5fc571297d285e3808a168aa3112c2a856f782525e7283ac66d20e95b7604a96f6ad7715b4b5d54b98cfe52e21cec67b073943a60c690e8a70b19c49c2547b818a51eaa1bc56d2db94ad62b492b4a79303bc9dc43c58ade0f12214c059286d109e214872d084d1e9e31287a727915e760b49754af37011c8965799852a0a3c06057838ace5e0abcbc8430c1d5e563f483acaf271c343578742af231a0435b578f8b4a1782bc6c0e123154b260d597888d3f1a7c964578baf121d0c3a2835506a64c661329318af130cac19480c0af0f0ca43a18265231d5e160d58356af0716642f054cf8112533abc0c04f00a6056abbfd7630541408e03a807320455df603a80790ac95deeb9494e2ade301d403980a5015e5bc2080c6e70dd20402010c07500ee02bc058925700415de60688096ade715b4b795777825239d231ec63d0de15dd60d49284aee7063419d56f3ade61594940818701815dc624f84a32285571e05594ca82f705ec8a14da782c6057c07891aa9b0f571c6c38da6aedf00d409e9602adb7129c1bb56478e2e591a6e2cdc52db55db662291ad18bd58feb1f94e4aed71a6cbb186ccaeb70c045bf54019d2a500473155f7860632aa1c7c38f0942133a83ac6950cc941ce0bf97350359407e03a807705f93cee8398f3b203d408e05280af2bed3d1e03c975a9e83063417c4f359e6a41d47a38227205d3cd679a822304563d0279acf35044a408abb4d72925d5483690685632ecf112c2de429d814a02c414e56dd827e5b72975c4a525d55d969078562aebf02fcbaf576384be099433257618306049a8acc0bb22b15d7e056829ca46b00f491a575d830a450a949c02f25255d6e1b38034aeb30c145c4572d86165cb28c3c305230d5d5e1818cd29cf739ec733575581d2046aba9c297048d5d4628c8a769cf739ecba7c1291d315d361828b8a86e70dcc20154c985c20b740c481269937326c18394c8ad5702a4b55574b84da07faba4c307181d220644082daae8f04ec2b057458e2a5ca4378574399ba16046635721ae423a8aba0cc1d2e7f0c0c645573d988a5cee1818cb0ae730b84b9bc0fb0de15cd605580a90675)) (q (ReplayFast.packedGroup 6 0xbf23a7c5fb20e907663d087a30e9e1f040ec57778aee133abb0c6830e024412b99c69525115c7e395815cae271b9cb8956f789b65bdab76c16b019a1dc2104c20902620bbc17d8cb8acef15fc85c88232cee1cd2b75d7890e89531e68c94c71b3d1e9e22181b106ba1e9ab74cb77162a075c57e56e183a2074c63c4a07940e1aeab2ace75025a3b1ab15ceab025a39c2167c1ff059e070aaabc0ed023553de8759290a4ef15bc93b54eb838e087aa6cc80d08d1530622893bea8bb070431981fe9d1b517474654bd84b21fc2a41c36108760eb2a2ec12d1cd951468ee92cca84f5ddc730541580de01b478e411982d204620cec169282a04660ce8118a82b04a478147e38fc61d92a06c67310514fe65338a630b0229c29fbc0d902fa06b2919c0cd24654fae07b9760a7c7011408953e181b206b20f4c44f06da0f0a009c00d002607a29eec68329660a1443152b984ca47448694439888a10e42e548dd8cde2372349c4450d2549e633c8240a4570fec92051ff8ace16642b046898d12160c39a51f190221eea0f3c05523fe079a8e0c43308d529260848a48a31b124c28794c10975460e2b6922ca2fb1c3c3a085a922bf1144201508ba116293c28c8a4aa1672f54b158bf0a117147c28e8bcca10719c491650718d6e4d643034f99a16a1322777d4d90d32198a772c48523053a6e200855e9cfb12a42824d9da96645f45124a29819e10dc3de4a2788fa19dc148937d279e02541ca8247037600d2510c0551e8d281620c927893f7210c408860f057a12f24f8c671219527b6946844909fd277e0bf915e933305dc26b975493271104922498b886a136c922498781ba017c0c691f092e301dc13380c092db10ec1b083aa923705dc91548fd86ba23b625b838091bb17d433248b78d2e199245ac56929051886310893509ba4f6c9f1462189ba1884393d3db2e3d1886310857b016a02e42db84dd11ba045c031806127b60c9c17286e30e4e246c2b688b48e4f009c9ed93eb022e018c030832705ca1bbc1818993216e21cc408856d27aa1c9c4b648b58e5e0c1433988e68e4f1bdc031806127b60c9c4c982e511aa42dc153887310861f143978727099e040c15f830b03aa23b433e89868e4f0de41cb898703aa183a310c4dd271a1374310872711234f6c9ee472789ba0c1c310d3db2dd1137608b802700ca018c03087270a1622dc38c8891289221c485c84dd12c216048c68759061a1a0429e86f70aee0b943768641129a53b4959895089bb137408b8727116e224445a850b004e512443890b90e3202d4032806300c2008c1748947261216048c68759061a1a0417286ed0c825bb226ec1170e4e22dc44888b5004e1c6405c80b50b7a018c01182e9128e4c24285944910e242e437f806300c216048c68759061a1a0417282a71dca0194031806120e23e6431084dd0db522d628588b5004e02d4031802311fa251c98448fda89221c485c806300c24634461c30d05b522d605b806300c2230cb704891916e1c9c28589351122040c45a89f1004e02e405a85bd225e0c0c439887110f625c440890b9107a0c2c47e898b13be1d642e5868108ba4abc4f694ed13d2263e2fd89e0931725c44a994512aae274a448c727116e24d44f880b9016a16f444880270a1622c47349427225d224638c80b9016a16f44ef853d093e224245bc8b713de23744ef89350e4e02e405a85bd022e1c94031806105c21bbc44848b7804e22dc4ac89610b02237245bc98b116e1c9c05c80b50b7a045c013898f21062814734806300c227ec1a5899905c9281605a80a7035a39a24c7c98f0e4a50124c7c02711ba1604173898e93171c9c0138023002e044c4c585392105262e08b88dd12b250ec05a80630046251c4c549fb92b2018c03082e113330abca1d498f80c6018417082af2611262e18389c291870abc17048b7931e009a393c117004e017c45b88c30e4e262c4c7c8c5144e23724c5c5151dad1c9e39389ee9187017c46188b10a3e3b5a461c05f0a263b5a45bc0b9016a16f4013898b133222dc4c5898f225e21cc40888c3017202d42de893513f6277c44989d31162042418184bb092251424fdc05f1ddd263e4c788b7804e262c4fd88b70b021454a2e48b793f6009c46189ef11ba277c44989d30a3622da4fdc98b118602e405a85bd00c2017c4fd89ef116239ec05a80a727f127ee01389998b0239f24c5c8c312c227c401380b5014e018402f88cb0a2a39ec0c781ad05ce28a4a24887310f6204441e93d513ba224c4ef85cc9187230c4b08e9b13e202e405a85bd060626644a989df1cf9230e01180170226045c01388c313be23744c5893513de018c03089fb061a0b9415793e293f74fdc442498b9186277c05c80b50b7a39f2461c0b9016a16f44c58e7d093e230a4c5c49f017202d42de80270b02230e49a88918606514208bc027022e2244461871911ba1c1c38488bf144e1454a0648c3804e2244461851f022e22ac01388911186147c9ef48c39122262c01385151189224608b8891117e230c46e89f7860e2562461c89111861c2c4c5c71713dd230e3858891004e134c3889082917f009c4e188dd0e0e1c244e385811351224608b88bf11221c5c4d44891822e22fc448857b004e1b9c2be89ad12460c0c9798964917f0c1c44880270e2e1c446ce89348937) (q (ReplayFast.packedGroup 6 0x292e2ad90e4947f35dc0ea8b58946b2c3463581d3171522eeae595b717dd12ce11b81e0857712cc37a86f705762bba259c6f50dee56aa1ddc7e5103d0aee0ea8bce8413142c39586f3057604ac09782090a3a147c1dd8e111bfe374417482c906ae47dc707859d07ce17921ddc2bb0412147428f812f02060eec25988bb0b39289e0e98b84917747f437981a911760ba46f983e707ae27b671792e11c59167637a86f71ad22d440ea8c448967036451a8a3e8777142c15d82090a3a147c09797cf02061bd436e86f30dee1b846ed82e9077616740d28d5d188a12cc1f584ff13da289ca5086af0d42194a513d0d1060632c44e9c1412ab112ce37b8c450dea35a45a881d5077e55d46b543bb8de60aec6ed82e9069e082428e851f025e040c37a86f70b3a35a45a88c4503aa292a104c12f0256040c37a86f30dee274cbee8b59189a35dc0ea8a270966069410483bb069e28fc6ef8a4b9ba6078402a81e5006606ec9be83a4947f437c8fd80491c2d12ce39584b302c5082637b86f3189a1bd46bb8b5903aa28d46ed8dd306960d3c6ee8a3f029246fc6e782091bad28fe37a86f70de631346bb8b5903aa374c0f0872904860864a924a35a3fa47ec6f883e707ae386c9708e18944f1bcc1748e031c224fdc6ed49d382061bd437986f70b3a22ec17484b71c22376c5ac8c4d1aee47ecad448bb8de6167417483ba8b3b06a4bba84b3a3fa37421ddce2b07c2376a15dc6f305762af43798a6f0dee2ac425984b70dea2b6451f81d52f9e142c081872b0b3a2b4445d8ae10c1e2124400830b21660eec95e8163154601ec231841487771bcc53786f515b22b4451f81d50c1e0c0c5428849107a210441188c50e561b7439486e1031e5f6c1dd84ff0af6173c22e846315460254b8a92f102c20fb4aa38ac691771bcc081850b2f9e1bdc55884b7096629bc2ce8ad10dea2b6451f81d5118a1b74370864715ba17a4305884106062a1471297db077613fc4e982e9278622ea4e9c6df0e52274c22884590cc5274e0d286e31176030410d93b087771b8c37983bb2fd20ba49d881a5043603022cec6f314de1bd456c8a3f03aa2314395859d15c2274c0d097e48b3b1bcc37a8ad914de1bdc558860f13f60c1c185884910be2a6452b88012f1a06a4bba92bd0b3a01ec20a8aa293a71cac39497e3117648b488881a90bca177c1ab8323253d22ee37a86f71c5638540f0949d00aa07940198a2707490aeebe7850b0de61bdc15d8a6128fa226c5318a67096649b453897d50b2a29942bd86e3232a511c43995b1104a296c458c2ed0a890aeebe7850b0dba1b8c37b86e111760aec51a89d3154e0754185957514960c1c1818aad151629dc1df850509fe062c2bd88b1156616c4af88321149f5e64b3f48b18dbe52d434089e0857722ec15d84b3096e5f3ca798abf060629e4458954e8577146425984b711762ae45608ad3149e0aec5664ac1896612dca794ab98a1612dcbea85950af65f3cbe6926d0966040c37b8ac315922ae40d4830715812ae639593710bca058cb8f8ab915492b0e25b84b329e622ea55cc45d00f604c420a92b10a8922eebe7850b02061cac37a86e30dee2ae445d8aab09661464565926d15b6465443988252faa15ec2ca9447158656c42a28a7f02620c3c0ae81a915255f5639586dd0dc213fc1e785dca9e71bec4fd94f291631b7437195f11e821464285872b156e22c42d197d49c4b208c379971f27e204c456385452b2a15ecaa78ae48b3b1ca434086df0de623149368ae50cca1cac22e86b50bba17942d0859d034e06a496391dd26062a6410d8e25061e2a12bc6c6f30e561adc22e85e503520c1c54c49d38dee5f344e95339afae5f6c0d397d8a4db1cac932917524da4ce413897db2f1950e61d384fe857717a437e871d287221cc15d88430c155f6639597d90181518e3f681b1049a518abf7c1b103e309340f857ed8fca1f6abf5c41d074944f6064896d081244f2bf4c3c91c555f9e62983071a255f2e01697caafcb16842ef57e38e56167423c85dcafc306342ef57df8b6249aa4f6d7db2f9a1b7437089ed01815f76379851b021231c2bedc6dd0dc206040be8502afb316749d257d7af9a1cac2ef85e50b4242fabead2c7217e1792be9cd6b0a3e2ab2be8c5190a3a2b32be7c1030e5649d2567c5190a3a2b3abe6c6dd0dc201840328504af971cac37a86f70e52006403c842b07495f2628e8ab8aefb17a437e920091fb00fc47e570f8e561b84059977d0b6d2ad655a970f15a55f1e38a82e4af8b0efca9c57c38ce65f062fd8664af7f086410e81e2af73022412357b387da4a22939c6f724e5293e5278a66a14f5c0c01a4a4f8d4617ecbdc86650616293c10c97b2a12b425485357bd937a4b7abdcc70d0d4619cc3a18a4f2f720c1453e57b986425ee2bddc21505f95ee61848a90af6f1a8ca5057b594ce5ece1818a7caef75dec01a531988b24c6250ec3fb14395ec638785b30e895ebe22c845125113d060c38f409a9f15e42b9856d1a9d48b691682e8af5b2bbc1428bd2af5705bc0b38e6eaf53171c0cd57a783724a42a14c6f728515e962bf9430af471bfc2be9102903b1c0c40e8738abcf03a40b495e69f3315dc7cc53c786be0fc49e38382aef3010cbbc4b7f97462dfc0ea8ae8af3f4d5c2b785292ad7014c2645075aad6) (ReplayFast.packedGroup 6 0x262e03780712fd5059672398071e1a10d4c048ef503063bdc036816513163bf402d817d1df203340c48f0504b2028c3ee876b0fd2062c78880bd017646ec35983e91e1e135480483b1264a1cc430f86b11e25602e1f48e46b013391cbf89803300e3c340b2812d023a1dfc3cb9232823b04b408e580787ce391ac02c0cb30073be4c00c80b1c8d262ebf48e471dea202c77c97ff13163bd2bffc12d2fe1262e4058ef907d20f841eb83e71e1e3c1c7848f0d023a43c44c557fd8f0a1fbcbfe459189aa264c2c887dd0fd55ff626f83b0afef003477f83b30c3e4cc29fed0df1c8d47b622b83c2a1af5f9478243f188660d7c1f84e0386ba033421a805d100e20343f483ad0c3e4cc477f806f04ae5fdc3b8480b87ae3c247018f1327fa202c21a97dc90170f8478390d71dfa380c78992dd23da49143f69151101606c40f7820127fb3c0c8e18f00901747ec77d479f82ea0164005876b22fe1e8c00781f68017002400593fc85171ad4067824904da09a477e8eff10165f8c77d916f0f3e0a2abfdc24904c23bf40da97f983ee1e049d957f782d25fdab9bc0f92e6d5fde77a816b05aa3c128ddc43723755fce1e78f0ca79701e478583e71e1a4c361eb87f51e114bf602f80db01814a1603782550ed5478612682531e02478477f45d5889a1cfc2ea85bca1c3460497e47f5819a063c1b0805d086601c49868f0125ba43843fa88070ed605ac0b6816902ce3c147888ef51dee03dc9429485238e3c3a942c4330d6a3c4c1f9853f250a524a986d3cb1e220f849868f0701b6033421983e921be3c3c00d9247100e1fa44b6898b09a63bd4a2ec18b024d4f2e1f0930d019a10cc2e38469100e1fa4bf9896ca1c31fa44b684d321c205a40b38ef527d63bda870d2dd00ba01c421980cd0fe2200c1f480cd08663c3c8709246a5bb0924125824d04a23bfc77e945d1e2543861f0930c930f11044c38f10a1af380c789826f0c6607fc00e90e09c07435c7018f00a1af0f84783844323da49143f6915101b247dc86f8efb003a4b7413081ff0c8e435c78152dd9dfa096c31281b103ed380e06c90df01b20f8478391ed0886017c0238efb27963bf41f48f0f07ce491478687e70fd21ad40679179100e11ac2368e030b863c440c0845112e24b7477f53cb8402479c31287ed22a24f2abfac34f1e0547b626997f51dea05f48f657f589b65fc2bf9c4d52fe30fa478757eb9e16197c77f428b8446080414557e9859a3c0abf2c2c71e055f8e1008efb1c8e202cbeec3e71e19202e12d86250886033c35a8e4707d247ec7878ef9290a5f744054987887610d47858f0d00f2261abeec82f0d1d5f6e1648f02afb3063ca3457d7a2a2216a8f3c62506ba110c1d951c9a3ce1422099d3b3239204ca9a4c62f26915d962e485c31fc53e3e28e851f1ad113de5cb830506123012279c4f309ee070a78acf15044e088c78c4f159e2a08947c750b39bb20d0c6ee508ba11642caba3c4fd0de156a62bc842ea04f15b4ba34b97860e0c2c1818b96a04315e4212501da9223846539830714b5380e7018f8108163c32701c40d080e3c2a51fca3f203a093c8104a3f849609548134299852e569c379829705d20a641f48e3085335f5c6fc95a91c22017c51f820909a64ee4ad48e110dba1b8c70182df09b6135c0bf8e2d1c66115414c4e019c3a380470c97651be95f5e51f97d6ab530a5cad383e92b515f566ef804f1bc556a60c78a3f052e5f5437b93e32b515e7622b979c8f631bd43d8579daf3a18fc01983c2ab531cac37982e923ee56a471891ef1b6a385208ec16909b60472bebc6f727c55f5614b95a6a90b10d4a4257cf8dba1b8c170526b8b4649aabc6cb37060e2c3abb2c4db04115c7e02a83a4abcb1bccaf2567f8de60ba46f955e585d238aaae5c6c50cc956deae5846a809f013c37a86f72b6d470620391c12b972014adcc7f307e156de1b397eaa383101c8e0533da6621992593cb1106062c9a14cc6f5053219e414891dd00e64cf2ad5c5410f1a04d22edc17d0bb556a637982e91bf136d62ce8208947f006c14c82972b55167637986f7147e167428685131899167651f86f32b52167251fc6f50de628fc2ce850f1b6a07545b94a3f8dea1bcc37b850d0a2628faad8ce2d09be38caad5d0df2b4d56a62878c70ab4f1bcc1748ddaaa8f45a42148011075553ce25c90b90da21cd2894c4952252150aa5bc5bb218a03022a7cb032b462cda20dc41b0a9e53029e2c3010606249a9d8c49d2b714d9e4fc90e2a6c319e49b0534580f201dc91c52f188c6174294ec4930a1e12ea936c53523dd49561cb95e4a49715bc29a929ca45b01dc80f960106421bb43a78dfea45301cc03b9254a18b02cc057807900ea5d927aec227044a3d7274fc6732495393e03c80772789393603980772685392692686669ad735ac7268e490446393a726c225044e3a82712c0a50032437a70bc07700ea0cc4ad34e0f8f221fdc1f94dff816602c403c807726cd37c624e85290a0935de3f796ec9ad7393474f822b1d752b86157901e95b308c413182fd030a0302566c5f50062086415b89e124760bf4229814308052b1e03b807924752b0e33e83a3296d2b069988f1f0cc912ce37a84b29573114c9144aa7954e3132556d0c514492a9e1be8c3c95471b8c0158077003201cc80f934511e1))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4c4c597ff22d1082ec0280a11dea05dcbf58f0909be026c31297e3002504de073917e80274a6400983b28203040431e8f130052059413281f5301e18f478980a11dea05bc03697eb1e12016404d843108a611643b88f0b1e221fbc1b084df0755040678081012fd63c2409b8f050416261c723420b9e0204dc78298050c7a3c4c0508ef502de01b4bf58f090136039c011802902ca45fc26984df09b63c447878459249e1cfc2ea932d07d2039209bc101300a18f478984451dfa028477a816f00da5fac78480590136008c0148165026e1da43b782890c6e1fcc3e884d309be136c77f8f111e1e083c060865f1e160d841f9853f2d5616dc39885d706320d0c77c4137afd63c24011802902ca10c421a84488203601431e8f13088a3bf4050813102023bd40b797eb1e12026c0738165017e09c41358f051dfe0bbc1058637026e110421a853f1e223c3435585bf231212a48c2463d8ea63c04c02863c8ea71e0405f97eb1e12111477e862501423bd40b780e702ca097c1318eff1e0a06d4bfd82ef0ea6134c26d885b0c7a3c4478787a130121e247869461026d18f6bf5863d1e111e06bf58f090886111477e862501423bd40b7806d00b2026c31f876f0ee245443f7923f03ed18febf58f0901423bd4073802300520594061980901823c3422584471e2221647854445805e18fc222980528da3c02222c4450f02099c1368eff0c6e3c123c0c63f13bd1116bf58f09004600a40b28431088610d47898f0d04de1114060463f8c7e6024c038f0c8c7f18ccbf58f091e2618f622180a11dea05bc036809b01ce45fc31cc4db30163c3a31bc0a11dea01b40b780e7013601648b144fd82d2600a21fc7812751082e3c787d10f661e2c3d181b5041607bc13e921c8143028400d80ab27f90b461eb8f08814302848b9420f8862115c22c84531e123c441688f0a81435fa477e805b01ee3bdc036809b02e202840fa820f0862115c22c84530ee23c247888f0b0fee0b462a08864841f028407d80f91bda4d24014802302ca030405081f501ee3bdcbf48efd01f603e4018843f041e18dc785420f8062028416885931e1207d407b8ef700da026c0b897e91dfa016c07c80fb0052008c0b280c1087e1dc43fb836100b605946f683f30a7e13f4378865d041d13f639e84fb0b7d0b4605081f501ee3bdc036809b02e25fa477e805b006203e407d802900460594060843f0ee21fdc168878d01ce37b478886391e1615049da82ef1dfe197437883f306c23c2427e91ec8c733bdc31bc05b0cbe083e1078efe887f37b421f8f11088210f47848f0b23da196cba3443f82ca37b42c98f09086a3c3421f843b1e1510fe21f848d0cb61a5c37884fb0b79164e27c91ec85a302840fa80f71dee05c4bf48efd00b601b407d80f9013637b405182d11e22164c21a84331e123c2c27c863703d1164e05080f71dee05c4036809b2fd23bf402d81f5014600a40118165086211260608f0d088b0374723443f8d62196c39e86f085a310dc22097f31e1107d6011802902ca030cc0480c1089a3c32050c0f71dee05c4bf48efd0136039c011802902ca3c4c05080c330120304786844908963c2478886250e6607d442a869283eb6024786844b1e22111cad58f0a81433c4c07b8ef702e25fa477e805b00da026c050843f01461dac3ee87e903ea134c16893251e110b4626980f71dee05c4011802902ca13e42778f111e1e1ccc2c990090a7e15047868f0b23a6141a0fac0f71dee01b404d81712fd23bf402d843f0ee21fdc3b7882f03ea3c4416886251e1207a41e78f0b07923c342a094531e0d0b46399809b0d2507d621f803120923c2478197e91dfa189402d80f71dee01b404d81710ede454407d80f9003637b416893a903ee07d43788eff03625f8c77d8f010bea5efc98b443f81f203dc2228443087e3c447848f0b21f207a2050c71501f603e46f685fb0de1026e31e8f130c7e3c2404d80a101ce05946f682b31c1e187c31c86a30d4a0674a7180fb095a3bd42df8f112ffa246a707c09b0492277e01781fe8c7b097431e8f048c7f026c86b82b3013600c46f6825d04aa3c4c77f863f0cba538c8f6463dafca026a16cc11f21e225b20cec6390c79026e77e824d1e0205940148249301e008c77e91bb1e1a094c77f824d1e020964782825b1e26026c12480e702ca37b422c8f1123c2383c4ef833b05663be419e83490cba171cb9c82d9033a3bd2707c25b1e26114c78584571e120d8422c8f1104a63bfc12c8f050142039c17582f31dee150470793b4a3c3096c3548f12a377096c7898165089a47828b9d7db1e09380e0b2812693c705b48dd45ff856256fc2ff475384b6137c31297f88bc7171c0b68f09086a178c3128efd07d23c3c2c88e030d0621aa2f1c5c702da063c2bd8f0906ba10d4c04845d02ca0eb43f587e90fba201c43583e91e1e178c26a85910b1a1a2c399853f22e61d4c782806f13c63bdc77f850105e605128eacf071e120d7421a805d00f260240b2845130223c4cbfa8ef91c8e017c06d92fd23aa47741318efd1dfe3c14312816b2f2a4a12bfac45d02ca202c06f83eb0bae5fd40d6581182ca1144132980fa5fa391a8c5c265231545cec04805d10160f8477c8f0702da45cac06c257041910a621483aab0130334c01416582ca3c24bf5c3d71c8d) (ReplayFast.packedGroup 6 0x102476f4e9180f63c547c6822b1f35148e03d82251e75027e34b94a0813b148c40f88210fca1e5c1d5809f013a06621ddc4410b8a13541d583bb0a4539de28383eb088e100a723c12f246645549134e0f887a4c12701c15f009605726f6c051009a05826d6c679285136a6802840b1e5136968c986409b1f19a41228453278136266c38dbe9b07166c8134d678ce250ba6b1c033043e09aca3c4d5d8c060c62696ce8f1d2608047484c018d065224a4f4bf18e0655e4b579251111e04a4a124b6f8ce608641224ad188c61ada55ec8430f8a4e443044ab198c22c2c5c4949f18c52aa634b874294971a544c749f38e3a469c102498b8d36490a48dc37d0c0d216e4ef898b10b6528448d8d1e93bf262c42d86ff0df245d43a18331064e32f41808d1093171bec4c5485b8df6216c4c5cda90df631a437e8dad0dfe36245b789df13e6359c9ab8103131653546d5498b8be6262a4f9c6fb0a3a2b224efc6fb16de1bf46d686ff1b121b3c3908873108620443dc8dab0be6262c6b384bb02122b2225dc6d10975262eae0951a930f19fc123491b860e317a432c32724c9216e37f86fd0d4636946c1859f271a553c6918301199d21662d98d2c901730045f8846317891f76a3587dd0a3a147c6ae47f7afa25f4a3eed46b0fba363a3fac47b21b91f76a35851b1ac51e0e3c18ad11562143455e47b3830e59a23cfc2af25fd1e3e76b8e770256398a3c1c7832d022aa23c1c51929511e0652f8753860629d239ec6e70dde0b7a31fd7270cc913a6379870b226255dc16f83531e3e13a49f5463d8bd241c231cd4031d2918de33e861c8bc71264b5045d587da1a0497a44fd8a1e552a254c6732f860904340936288931b743974445860a303a21fd2f32d763d04b0e43f3831a16f21d9c673043219a218cc3fb24c50b5e33f971485a309c498d428b81aa0134865809681fb032c07e4289819a499a133c6b108a619a2107c3f7041719c494441f58a660ba20b2c5130a323402005c00b1c8d04de0e181fe8203012486f40fd84a21daa005c2d102023c0496e83e71e1a60244058ef900163bd4bf8843502d204b426d80fd001a551a07ec12d01f904064058ef9279604dc0808f12826f0f9c786880b1df205941eb81f51e121fd4785410187c23c1c1f38f0d10163be41eb8f090bc61fd478891d51e15002ebee813710163be400581651bda04040b6816b02ce3c447828ef709f213ec78487f51e161144bec855b0806450c17893ae820304dc0808f0107c2083c1058f1109f24752107c80b1df24c34785420b82023c044058ef9279605940fa8f1307ae0f84783880b0bc63be20fac45304ca4bf209bc00b1c050406168810107c23c1a080c43510163be4c04800b06ba04dc8e38f110b8e040209bc35d10163be421a98091e1e1724080cf0310163be40058165024e0b242698f0507560d0c3f58799033503f60b484db0851028621a921e813717d430e40998ce6091a009c0e32315002e6f680312fd63c240808ef701fa03fc00584310886110421d84351e263c447858f0d0ab6100c32d86f10e7a11eca16400bb0023be404c80131e26262c0058f1103ea083c0508ef50136039c0b491692ffe391a009c01b00263c0487b8e4680275fac78481371dfa18940058f11013207d410780a11dea026cbf184fd0025026610781371dfa5fac78480a11dea026c105809904ce3c4c312879f1e0a098c1348f011dfe5f8c145916f1e1a1ea43f7932723ce3c2c20b8f068133083c09b8efd2fd63c240508ef501ce0264c028f0104ca097c08f8f131dfe5f5c3c14267841e028477a809b01ce09c41358f051dfe05d48f2420b841e002c78881011dee028477a809b01ce156c78580710416099c78982711e0a05d48bf426782023bdc0058f110ab63c2c29f820f026e3bf4bf58f090c4a477a105c20f00163c440508ef501ce026408f877d0fe6082a107d7eb1e12028431c8ef4826f002c788820f04ce3bfc037809b04c23c04c0280a11dea01641368f0502ea1dc43fb820b0ede1f4405f80e702ca04dc77c834322fe05d426985bf0e620c62105c1011dee5fac784853f0ab651bc7854137841e099c77f806f01360984780980501423bd402c826d1e0a05d43b887f7017e002c78881011dee5fac784813709a6136c78785d704164394785853f28dd04de10782611e0260140508ef504da3c140ba82671dfe01bc04d8136841f040477b80ff0062006c0118029005e37b40ff862d2e89082e2288a4a83eb008c014816501866024060844b1e19002e0058efd03ea09b40508ef502ee5fac78484df02023bdc07f80fd0136039c6f6820b22fe01bc0388eff1e16198416b86f0841700bc10541f580163bf401781f5300a3c04130820b8c7e187c0ff41f59e0a07d4bf58f0901ce028477a817709be040477b80fd013645fc4c58f1305be44fc388873313e507d6bf58f0901ce028477a891b0f0a1fbc3bf800b1dfa05dc26f8059013607d48bf92852fed07d60808ef701fe37b4c028f0104c20b3c30f863e8017082c78097eb1e1207d47898625041e028477a817709be026c073863f001645fa107d7eb1e12028477a80e704be3bfc21f891a83eb082c78080a11dea05dcbf58f0909be026c073826503ea262c8bf420b81423bd40bb97eb1e12137c04d80e7300a391c4058ef90416)) (q (ReplayFast.packedGroup 6 0x36ba785c5fb1e153ca60708f28a39705e48e55371819a52129b1c7032af14d2637b93b09ddf19b477752e38cf64b8a933c0bb24cd0fc620383f0a64f10d492249df8b82277a98dc2312c0913de11084f6a3b301cc8ec5279852e49e298bc0af2e1d28162238a04933304ac4cc499389aa264a45bc66d116d25c60318970804300b40104dc58e323712986c6792ea54aae2b492aaa6131c3cbef53058cda5cca973c06b28294b7624e979ea59f01ccbe5414583060512960c05f2f354a661599738a50b0704b1152678652594292dd4410e5d490e095974e80430064010523f8cda5daa6e2c6fb1b8948e62b8937087eb15ac1fa521f83c207940dd935a8f67156c3d9512d80a244b290ec16f2aad0a2e11b828aa43715c42f251cb84ba472a8f3c6e7292d14de2b785370bb94796088810f0bf947861be85192f7943fe2e5854308ba0fb48104345868a43fa8efd4e10e41475624992cea37709cc22e86baa34f1d5456851978bd259e4a7e891aa31716049f951858cf249ca2f8c5e90be258a234ec69d294145ce8cb9448a2df15fc9f94d538d06354a8b4c4930dfe146438f905f10e621c443d8811103220f494e90fd09c6126c2e5803f02d204a408580cd0eee486a8b1c6b51ff5455634094b4a2a7065428d85cca2a31c0488ac6831f4e53b287cc537024e03bc07d948ea1ef15cc8a992e6a1af4de438d50cb8ae64452838c495223e1514081967ca01315bca514f9b9b4e091a7c6c3bf0e26127427f48bd8ae622f27a0c56f25813ca622682d09e2f0df4aa594fd0c0d3c5619b93bc837f06fc309929083b308040d8822b018e00ec0ec4f138e261412788c16d02d62212787d6f307fe0304786c5ab204d300613f8c009e171a8c944866b0ce62442784c4870a7935966b2851d157d3c1e334866304d61ac26a9cd530d6d3c06341863c9d233a4478a8f169dff037c0d64efd843a072a664c53725692f262b985e484db0b7c170826d026d2e9e82b82ef20c11f8e2f4891a86a70d4c3a247098fc61c24431851b148e244e1838a4290c7142c89847098fc6218c285864f0c922f3c5778bd10bd21c245eb8ba70d02446c18689130d7617245c287b910961f5c181834717360c845d64ba78bd21ae4489c85f10861ee45c247098bd21c043418fa70d7255e4a768861179215ec2bf88450e122f2ca2584a52871026e337809a90c7218c48987e296530c0c5d349138a36244a50dc5a9122f129496149138a1628b41429131148d218e28586b32f5a2eb489887e38b82422a208c465018e1042235c43508d51b0601e83810fc601fa35fc5e70d9e4d9433246bd8a3e44ba317c513289113160f081e50cf24712238c63b2471078e22c8eff031a057c360816303c63bf4262847100ea444437b80f127c6122c0724471898a1bdc39481e31dfa09c439f8eff02be058c07884590c5e11c49b8942d2e1610b2238c075031a0fccb5584710ab65152317c4c50dee1ca40f18efd04e21cfc77f815f0d82058c07884590c5e5aac2ad924d022646ac00e94cf054918be91b84c50dba1bdc39486e103c63bf4138818d0e7e3bfc0af86c102c603c403a84590c5e0efca16924d0d7a5e64a6982a48d7b0d64164850527c60f8c072462f8dee1ca4078873f031a09c422c859522860bcc780924c898b078c77e818d0e7e3bfc0af86c102c603c403a830d08b21a042bd831b219213141f98f070e5e1c5435f86f1058252041ac80e32f321794285862f0c92244c8a496b08c5f09cc18d830d0c9218bc431873a8c5f1ae44308875230e332454390b719e1174e1818b288ab30c0c59244c59dfe1af438b818d0e7e3bfc0af86c102c603c418d975d0ab643240f18efd00ea1164340857b246e174c2ac863126920b4c1588505098a18ba472d6d9190518be28593e307c60394bcc862f0eb21c8443c8755230e4d8c677462f8c5e2392489cc85060633ba472c5332d6118be99a830d26c6217485c873b2e2d131608884c52bdd078e0c6873f1dfe057c18684591226078c8c485bd02821c5c9ec850b0d0218bc8a4943b12b118be984896083c73bfc0b181e328823c1a0f1ceff02c651043608eff014e1cbc339925b031a1cfc77f815f0d821cbc0b1866f0ce6195c489862f00ca018400b830d08b21a041a489170ab216fc6f88025002e078c47245598ab20b049a4491781e214d408949139dfe1bcc3248f068d8309c40c6873f1dfe057c22c833b028204f40b185bf29261c5c360801700c201946f8811291cb239485d89dd1196245c28e8f3491cb018c030805f1436244c47288c503a658ac6964f07a56648da360c271031a1cfc77f815f06760504a49845902c60bcc09e80750d8248dc94f92b30cda49cc36f970b0cd2542c782d5a908051b0677e873f08b206341388eff02be0cec0a085bf0e2e058c09e82af00ea3c1439486bf1e0e1bc235fc5fd0ba6011435f86c101c93c1e39f8eff04e206340af833b028211642df94931dfa139c24485e49e0b09c40c6873f1dfe057c19d8141292611642df816305e604f415780750bf64e4c3348f0108e25c2c2174f0382d20662780d50b08053bfe2b6857329253bf639f818d04e21164927930300ea495c0af93530ada462277dc6c10e5d3be609792269def5e24bd8869e9deb1c342d18edf8d5a1d021a9c35506a64c643a14e939dc2) (q (ReplayFast.packedGroup 6 0x5104a3b8153028e131c0fa806500c6017c02b811f1d5e3acc7428e4b1d3a0a0c13b806d02de48243ad87f1086a25342ec940a823f02dc48793ef016a23644d4944128ee054c0a3806500be26ec1008ec11d0e136c076816f00be019476093ef023e0b643be8785107645e43f793251d96197c6b581b51d7526ee05b890f27de02d446c89a9288251dc0a384c703ea019402f8ea51d423a0c26d828304ee01b40b780ed22fe110421a8ead0bb23aa24d4d42327de02dc05a806100be5064ad3947713520804a0f49a980c2017ca0e48d9804a005c0f288d90265243ea11813300c2017c01289bb1352500c48749bb8d8e508c9f7806300c2017c4d9cd2d2caa04b4b1582011ce526a694888d98c9e0ba2363c4c7016e510c8e6864d23de49b42b896c4898f508c9f781f5016e02d4053806500c6017c01381ad032a26a428f851b121e510446c8d2d28861b1c8e6865107d62764263872e935307d4a118027032a02d405381ad00be3a6246cc133004646ac46c82e8930f10d41d549658a7e100a4a6c06500c6017c75c84411d6524d633e9272921f018402f8e6f0256396a461c06300be080475b48aba13e3ec23c7c57d0ffd1c9e455894c8c7302544c344dd89ba2052099c1f502664f7a26ec5e9268104ce46181f500ca018402f8023002e04cc25881130f1e5004a0285d70a5e13744ac89ef02123d3c7b984df1eed1376030805f002e008c25881130f1e14bca0085d7060e01842588063126a479c85b887310220c0494e93e727b60abc97989610bc624e2099c727118607d44fb81f500c2017ca0781330c7214ac29a84dc826702d4053806100be06b429a878f028e018c16d91e713665cbc186890f05d65704ab68379072e04cc28b89e513d104ce0328061212e3eac7e8813309be22149fa492380ca018c03091e72281230e031806123ce26ccad788c32e5d2366761862091874364448c5330a7618820fac89103ea02dc053806300be005c01288c31386193c46c82a303ca5c82461c8c3112207d405b80a700c6017c00b80250e32236415186532e42077c4918303121a2592461c891016e029c00b80250c8a236415181e503ea018c02f97209123224432389ba912307d403280631122230c4d489ada0624044312903893531934a0d88d89187005c0128d3e912301840fa80631186224245fc5e92c6522463408923112222fa4d1c56f0bb922feb7990bb138d07d60fa89c71122248a455c06500c617ec35194fa8be317bc2f841f5937e22ac45f970f03ea26a245fc73109ba1cc40328061260e50d42bd93d9134622fa455c8ab137e26b417449b7a13e3eba4d6c6b30e6202e405b806500c2192429d89bb0d6226b43808683135242ac7de84df136d22ae4df850b135a22ac4d449b78c9e26dc88a88d8935b01940309307286a15ec4d189c30c92193c46c89bb22a226da4d1c9a329f226ea4d1c06500c64554a9c48ab937e5c544559717138522ae2b9850b0c92177445589bb08ba14444d1864f136e3c04bb083790b0e4ad44d6571589a6142c4df8731017202d42bd85bf2e2e270c32489bb29da222442188ab0a22268c95a864f06f2504c4db49bfae2a26fab8bc51711555c5632882e8ae1f1cc426984dcade719444e1526d8ade49b2b6fc1a52dbd58e610e82fca9d7014cb1c52ef8ce64bbc97b42f58de20bd4a7556978aee1342b08c3392f613bde77b978924f92f66b4b8bd90a1e2f3251ac519170922ee45d8a34a96301d4a585541ac22550462f55478e561772796c3031735088e1118f2c8853103401e835d01425fb41c1400daa8e003421447c380da1f0a2abc55708a20dca69fc64d03c9300e601827d1a7d5b6622183b0ad831c5c28294350dde42823cec77d0f3a0e0ab50c53522e315bc26844cfa16a133a852c35d22e14286b23977a8f071f743c1508989b6135c844509fa142137c26b909ea143428426d90a4a2e301742219170877712dc1dd56818932340ab3ec6f12cd312b42558034a2c7458c7f45651808e437c055932f037219140f247f58cfe1fd2b18c7430b7d58a6287851916bd5876077919b024d581602381e4abdf17940c085dca79717d49e58f06ab57130c8734f298e8a177c79485dc8977204425d55a98766114c4f04e81809a0792246c48d0d99094e6d98d950b02370a0dac1b504a60832736d7ab1d0205a473655798ce6180c10b8664aaef086490555578a1e5b02947d327251e0202468c07711a145de03691768c1717a40ea860aaa8331cc2c38c529b17362c6db551ba20e58c496154e3a8ba0b92853c05f008a429aa70c1d303aa2e527aecf5d0015534e6bf851b1b7d4c663a193190e8948760ad81630ada5d72878d0f1243952a6037824b0ed5528e5e6870917a5525e10c88dc897f0df425f891a85970d6416583569f5b135426b8faca91f1c442cc8744a913085c0e5548587f6082aa40c3372f2551be380857f0e7151b61f3842ea8d7118c35d54618a32447aa29c6a3251150e6b9480350c064e4aa17c3ed25b150961c9809aa82b114c201535782064d5aa01c12f1cb304b472c433b8676098caa053fd83fe4cc4130823ea7e72c1c62593dd18914f2e3539288a76b127448753b1854608fa9d7c68315a109b6376826c9947327428c8ca284ab096412a9056a7230f9c366537998aa0c0c6604daf9b0e) (ReplayFast.packedGroup 6 0x25de00b91f292c3005c88840c1802e03024acc017217d00d600b803492a3005c85a42cb8d2e08641658740912b0cc49324531802e1c1c2cf8531112924e60a095d092634fac16f49298c762782491c57d22e5243e00b960a92171c4416c48e7802e1c3477a96ea91c71b5448d46d186fa26f441b885f0ffe595c56846cf86fa478436786d126da181a46dd59925bd236628e889a91ab005cb6682991c9a4df436f86dd0cee1a5c5548eef04261b3477287408a930254b6e816107da1522467c579210523363389452919719fc04a8244918b005c935929f2a0d0b2e92f82cb116d22b600b870d272e3bd43a2868104e254149cf48a3805e559a44dd59929e12256794917482871c349ce4087802e48ac0a192c307f619b417984710cce493c242808728a9224610c95bd07650c6618c82f324550c6633883fb0632199c2fd923690730df431e4727802e59a474d80348ceb1bc431dc0170c751886351898e85b316643a042cb8c02457a0bdc56b23d504ceb1d8ad0822f19c486692c2817316642ef40b78d464e5a053c17b02c5018e33b90dc80c3137c947405781be52ba013c0ef024d0096b9b812680473a4c72940178046005c89880568047224400bc117004a015c0318061002e0d3c05c4017804e005c46d856f0266510401280b7014e49b416c40178266008c00b84b1022504ce013889500ae045c09981a927fd04ce08b802500ae018c0308349059604cc37182e48597009408b86dd0267015c05b80a70ae65dd409986750e5d045e01381170596233a05cc34d05b5009601388cf004e02e401286f50cfa0c0c46a88392d8e045a012c0270172005c01281e528e25bba165c8392ddd02e618588cc816b15ec45e40658ffe2b442bd962e80bf101c2a14027804e0b2c08b889b1072228a013c2cb022e017c0138057016a008c00b86211422044c41c88ad228623144ac89310a3e0194193938d0af602e40c7905f0dfa1c9a05cc5791252015c0ad835724de09cc14b895108c65262032c939004e02e405a806512c1231616581170c4222b441c8a11004e23149f440658b7615fc0328e68918b146c084943b060625dc8cc84bb29e122b62b6805e9073015c0318061055e0c6c17247858a265e8a02fc05f0596045c50886208d8f3f6481b85c720651af61008dd484ef3a5476c85c71da9017e165827700be4f6c02b80b9016a01944e985ba80bf09dc0c782cb004e1b1c02f86bd115a1e1446546bd80be1b1c13b818f0596009c28f883913ba1af443d883d0b9a0b2c462827690730b2c013805f0d8e09dc0c788390f0b1bec462905e80cb015c032806300c21e1241cc0270a3e063c46285cd107204244b048c580ae019403180610af61e1631089230e2e45041a5945680bf015c13b805f069e27644628023002e044c46c895902121e1202fc05704ee018c030805f05b60d3446c97208d8f015c9eb86c70596009c4ec805704ee231428d818f069618843878a0f0e8a27fc2bd85cd106e2044b1689588d8f015c13b818f0596238c1a586c70c42009c28c870f0e8a15eca1548e3a7ae015a46cc017004a243c0ef46c7a7d224c233ac23b0541108e993898706c612e213bc2cb0172008c00b86210226058c13b842307c65f343974277802e008c08982cb0c42134cb2e811704ee19d4487805702c602d4032806300c2017c01186c70f0a34b41ab830d064e0c6c8a184a5228215ec4d494270252047a363c05700c6018411d872f0dc646e446c467580ae005c0118113016e029c01282a103be1b1c3c2835700ae0c6c485427782c6029c02f8017004a19d40f2827711c6025c33b8dd30e5d09de02b806300be0a5c33c92af257609dc3c28d2d0e5e1a0418689bf0412521a165c05700c6018402f82cb090e239c14b86790ae6243c92d872f0dc61b7417281a920560c341938d2d0af626fc4d448e78ae6239c165494d9c2a1cba3c2c06300be1e1472f82011cc1239e02b80b5014e018c0308023002e00940d4926d2d66044cb2e81332eea1b8c36e86df012e0b944a382a50632450a165c057016e029c2b988e705420b2c44d81a906ae0c6c45142cb8ae6239c1658103004a005c0ef80b7014e0a8402b81a906ae1b1c4a6831b0a6a242e18193e68597009400b81df016e029c1508057004606a41658357064e270c089890b0d8d270e02b81a9017202d403280610a6a37c445e85e5282216fa485c06300be015c0d48d2d014e005cbba8785137e025c90a890a91cf015c473806500c6018402f890f0ce61cbc37186dd0dbe1bd4a2082e5061a0d2c1a483271a5a194c4df88c5217a232a4dfc06100be37344ddc1291b9526a6462944711952536031805f1a5a0184b2a962b1cf60804a0c490f802e00949458a1891cf2364b6480b7014e018c02f8017004a0a840ef972091b3018c03097ce918715cc8c8483b8dee15bc4c6478580be3972363c0b7014e0a84031806100be005c012889b03be1b1ca138d2c8d8f254413f88e6898f09cc50342d9931a0a82141c53b226104ce02b80a7002e5dd4a3a813284ef015c34b92ae8267496404b40578266468402b41f58ad244ea02bc8d900ae4fbc09980b7016a017cad38eab11863b1ca4a86c680af02dc48793ef016a23644d4944128ee018c030805f00ae39d408fce73040239c202bc0b7121e4fbc05a88d91352)))) (q (q (ReplayFast.packedGroup 6 0x76612681d886e30dc48f74d8f9b1e1992274c2e709d1470621991c095b301cc56c4a0fa45a283a787c4a51e1d148e1398522851305b4144459188821642757c52f1d5d491e21a9246aa5305b4bd44e9bac023a6a656ccad0a1e147453c4cad94ee145c6565507a30227a602983a486670cd419989e8aa0b5a0468054f598960c0c65b54f1860a0c2c60a4aeb95d6583aa5bd27d0b623a4a796cf2d170a0c146044f2d86163cb2984d3092b8a566aa58ca97060e29b276fcc55060e34522a4c3790a911c4e38983211dbe57c452754afa23e230490c9594a92b4e9ca998c28a74f0c049d354879a560c1c635530fa61e324c1818c24a8ef147c51d54578a5e3ca27c6c52b1f193d2e0d58f4a9577555c6b0851d1575514e5868519160d3e2628c850f18a5239e62c851714d911d623a84891d26239c2d2979312b13c9e63785191895133629584cc80c33fe47fb8f271fe63fd40308f88a8a30e4421752df873201442684d819b024b7aa21c18b03121d12a20d6231d0150fe6358519188d50eea948c26a8730c0c1838c949ad3557c6b4530786160c146084d7b9af6147456f5187aae231227c7cf8f260d2ea68c38ba8972f50646088305171913de5cb84f72eb62e02a1accbf0a2e29f2a13c37d19fd508e5c883051829507e8d68c64a837067c95d541986060c2c5d1541195ee0c2c587540f81de5172a05c0bb2bd550168f690490e81500e46e923b0d52100a992d33126494ffe046842aa7eb3a64bc253ef81f60b7a9f4c04d00a2058a9f3c18b05c935b601a85f72c8d2b3e19b86a127792abe5678d6d0a3e2aba9efd1a30bca12248b653db84ce23729ecc71f10e620443e293d7a9ea0afa9e6c30316394ed607a970a96772cec58953a386162be29cfc0bb01520a829cec0ef05c9174e2e98b12a64b4c940ff5397815602fc247528dac524a329c1c6f50bea5c729c0cc0f061e308a31fd3310c7d4dee0c793cc997b0c0c65e536d966a0c1c586534197fe0c2c6405339983e0c04605532584c2090298ec1ff2e4e4e0a98cc3031891474e6568513196105960b28d130a1e34128c9c57b232512162be8db887eb0fd42de4473890a11cc060509f8e220ce484f4d5fa3a65f246af530f86020c1c6085309860e566a983cacb0a322aaa981c3871ca54b96198871115511cf639e8136a5bf362c6d14f0d894a3c32580c32306ad2ba6580830306162ba2580cb01060a2b9a965c0a92cb14b26192832308ed4b1e37b849f0de14a7e37b89511d7511de23b848b01814a569728888a51f157c39586f09ad35a946b4528d969a144c5a8526f866e0302197c32d065e030292fcb17060e2cf27a7c5770dd63d3c2654931855e24c2740c2411d02090a92dc58117b5493e23c80c0a2b30a648ac5237aad6132a881c6fb0afe440a901d20314c2145c62052038a1e14745314d659aca2ace2878517156547fe8ff8d910a3e2afa8ffc5132d3d13961818cd6874f0e9c08a84e4a3e74e3422c94a0a3cf16048b44fd182463f42794c59f1e5147962ca9380a3bb0e1421251d38a2e143c55551cd98f646ee1818ce6903b161c24c82dd05c20c3408a881c96d746641818b6b13a62c92498c93105f146e61819199199945fe157917f05f1165e2cb83ff0abd468615795d1066245fe9f582e4a2eb1bdc24f977707320e1c8b9c5fb1d751ab635786ad018145ae2bb8e0aa2ab4a64a645141864a030289dc3792a3543de24a90f6898f0c3435f40b5835215cc37d80b50bca0c3422e84c7231d44b64c786a50d4e0c74b6580c0a22b04a4af345298a524ed2889c4010cc5444604a857902bd3d1e0d493531e8e22f287bc57f21fd02d605a94468a9315e42a450e18d4a1a9c06050dd8dee42fe2bb92b29247144c49150bd8e5a091a794cf290e81224e2b7849f112647fc2cc9536a16b1174bc850aba66219a2850c1391d31424e2d880c09e975e4c0604f498aee224c26584a3014d3a3eb158e8e9cab395420484071e913956849840d1e95008e011943f080e103472a509f8b4a1d1276fc70f0b623b7a053c0a702c1425e3a295ff0e85420e1938356a0bf5d74bd891428653168c2d283291be140e615783312d525a8caea503782824bba818d1bb279d23361fd88cc9d970904122897781aa0a8a487d3091d95133e45e84cf0b4a25da267c573121d005e00b84ce91a3005c4684fd9802e52c27e8c0172d813ef600b978a9f63005cb3e4faf802e59a2794c0171e513eae00b90a09f33005ca1c4f77802e44b27b9c01726313d3e00b91e49e1f005c7874f47802e43da1a9c01706a511c600b84709def005c9cf45fd802e17f2772c0172225262e00b898a9d97005c77b4ec7802e45aa761c01721c1288600b8a208027005c00942d1802e0b4256cc01715b1293e00b8a4e9d77005cba245f7802e17da75cc017296d3abe00b93389d5b005ca284e9d802e3e6274dc0172c353a6600b97989d27005cbc44e87802e4b2234fc0170d3d3a1600b976e9d07005c7a34e69802e5da218ec0170639394e00b971a9c9b005c9654e4b802e5ca26f8c017274534fe00b91d29433005cafc4a11802e580a507c0172c4d27fe00b937a93ef005c8ee49ef802e4c0a4f4c017261d279600b931c8523005c14849dd802e4a524ecc017258d271e00b929e9387005c94649bf802e493a4d4c0172405) (q (ReplayFast.packedGroup 6 0x517416d4d8f8b524e3259fc09b072e230c2fa809b158e19bc37a8719167e1934b01864507360e24ba78e4b2e2e1e0cbb1971d1f56363cb858aaf2bd60a8482f94faae2f0e6c56383891c965d3c2fa86f524a64bac8e9830517b1580e38c864d167e230c2fa809b158e19bc37a864507360e2472596032e2e363c7d58782ae2f5d3c56387190f062abc19394a12f625d42557c7f70dfa2abc38c908b15d22ea43419266ac07026c38c88c3167e0e6c56383891c9617d437a92eb0f052cfe2fa809b158e19bc322839b0712392cb0194cf24a6363c4ff863f167e528409096b4967f580c337809b0bea1934322925307362b1c1c48e4b0dea363c7d5890d11860de46e2871b10e65c5c4088303167d580e04d839b158e0e24725866f0c8a193446185f50dea5d3cb99976305425d14b0183270e224e34a0186f122f64cc4b17573381365d3c1c486450c9a5d14b01832729424e34a0183572bc606044685603813617d43379603017e099c998973315d15d46af196b4ae9f2b1c18d92cd2e7308745a84b5783f2099a2eac5d516ad587e38b961f227d4fd619394a123e6427c9fa96b486a70c9c3888352a9a70f74a694ccb8cde49ca5b4c21516a30e6c1c48e84967f332cb9c45d590e6204459f85d516a246b45b4571790e62044bb697170baa507aba3c87310222cfcba396ad0616175457a574790e62044bb685d516255d1637a866f27c95426657810914f5416e1ec95088c6f15dc31b952920b5332e43988111996175465091ad1939332e66591ad19615ce666891ad196d3c3e78694cf0ada36247878e9904260902b9bc303173d5cceb0183dd07c257d4755541fa83e312ab97cb83060a301a222c4451715175643c875510e61fec2ea57298a3a29b2b8dc30319395c5e61791ad1865579e0d195e6939f1bd433789ceae2b312c88f8c64ae27061c0604b3f967e46b45a145d590a217545684da18a323682b87d33103f23b2ab79c8bd07c640aab77cefd13fd58de9989636a7b717d4337864d07ba0f8414f8eab266218fc0fc93daadd74cc4755564d8a3a236aaf4c0a92c99048638881209d83573c19887111d8258bcaf44d8f842e363ab6ec51b16b1435e37f90d6ac5f1c44b89962f05c94ec603b8073014a02c49d856cb958e5ad2090c33902420b92b62c47d07d557ee8fe91f7048545ee05495fa836b45ec0da4ec182b60bcc3a14eb39d66080476048b787ee0302165c219116e0b2ab60ccdd1972143466356b58d561aa406056b3963a2c9459186cf16355a8e41b885f00c953ee06a815aa453147cba84b9d8cf248a23c7cba117321e3c5ce53338cda4ccaa1ac51d14f93c2eb5194349d0f1a8c2fd83bd08a23c2ca7d447588ea3a1ab52c28f069e25642f256a38a3e144c53c569f88ee4aba5afc397013528e620192f4946f28e428f8513146d28e65af851714714a369468b7316ca14345ac526784fe2822099c13325e135be93393149aa335bc1be8d50ad031294a9e567d86ea10b2b34c6690cc61aac98a56598e220b7ca2e8744acaf500c1b3923a916f1b9445b565586f24d7ab1dc17f0e8958c610f910d017602fc35596310e9158ce33286670c02100ab17c4f505921d127adcf5d1eb51d1e20194c10e8d4b562f392d4abff57fc17c562b93161992889ceb700ee18ec8898034ac530f842644d938dfe1bf46c9562788b23c1a8e9d1d30a1e146465f50c18ce24302a7fc3792061360e1be94ff123535f66c180c095772aec6be561b88b216fab07c57523d5534e1ec85e4a1db180c31d90ed00ee3ada255c1410ada12ac2008564a65b05fc9f05281a7864cb26b1c6011ac636ba8d8c0ab015a1ac2876c63b0cba195405890ec876b0db41da8f0684d719c4931826b0cc52b763fb8adc8e8f1aa43a34daba36236aa6a9c7011aa537fe6ff8faaa1db180475b90ed0d6136be1fc92629b4314745694ae5a9a62b926c4c3ff2501361e6c38d891b5e15f46d0560b8dd21bbc2844d4d8afa3532284c50307a61422b01d3bf1e0d397e2fd93489cbb39741008e5ea43b48741ab55ffa7d60b6aafcc263054157c657e8af515e2576457f426784ce1992af5c0df2efd09ae135821ea80f3adc86982670c0243b275bc6650cce01e431d4eab9d6e501c75555e783561a7a8a6c0c52299523e22585de9e9701cc03c842688eb3bd423a85e52bde0d2c7a54e878e1a3bd423a83531d0e179225fc5e9097d4bee2fb8e4b27253d3e1d1811103e920ce419871c9d770cc4a4745fda5f617f475d4a8b9e9e57022b3ca8b0a3e147468240b98ace02e2aeac8431022181c4fdc6d50979238e47189faa2b7118c56892f10ffe1aec21c825102da456aae2c50f11b556f688f91ad0a93040c2a455ab80ee01cc12255a386063222a8ed51d1841494e33e9252a45348a414897b901813e267c48c410a263112a82d6b52a09566e2b79254aae30c24521556d983e0c2c5d74a8b95161464548556b94c214645335567860e3112aafc6d52a55244e1848912aaaf09f45ef553784fe2ebaa99c63900ae232a456c599115954a6088810f0bed3a0e9e78e8305ad515ead1854f03a62e02818d0310c714e069c08c72a76b15cc38750938b66424a88ac0cd22291c3e38794569e531c3c79446cf8a321b3a923c0cd248d48b606695288903130c9da40638902018a1b4c3692b55) (ReplayFast.packedGroup 6 0xa5c8c7830d04d20c94a238b9d0af611e48154aef8d023e4a557d19510f21d5437d9471043209cc557947104e608648ca88790eaa1bec5768a09095251ac3418c6c95db31bc3678c4a955f30ec2548a090d0630e2524cc4b2c9a29b2102c1f502ca465443988790ff61d5461b82050dee15dc41d8c6b0ce64acc63b946b08c62b4413995db0d02091c63a8971a512252e03d83ed254908160b28c37129646544398811067a311c1028c6b287e479c62a897118c219cc7874971a542440c20391ac840b0594623919510f21d5438c81a90ae6081463b80b50a1619ccb6494cf0dba1b7c2978c55231a040c0ae96f30ca60f4c2bd81872f5e12a44b88da48f1f0a5ca3842058ae64d4c0d48679090e4aec2f094cf137e4aba0fac1f517b22924abe82050f1e0c2c5f9957517fe2ea415795590262274c5f68e5f2d3929265ec81f5040a2c5ca70878f18e655d46408ba9055e556409889d318d2397cb4c478f83ea2f64102856f0dee4acc7568ba8840b08143c7830b178d1e3e102957d06162f5c1be860f1092205c3c7851d14b1081658b8c4f172a30fc1be93771092205c102878f86fa5c9446d42058a3a29c20facbd90df62924577830b155e07d45768bc3060648045cc85e72ab2274cae0813116bd07d6557830b03ea2bd457489d321ba28b457996ad0a3e595a0facaaf0616465443d883d10e6210c18181d5157a183c081837903ea5ddcb4b849d0a1643741028b9f0f1e2e92102d777093a1b9c8ca88790f5a0c6c8bf81eb04092d7e5e092a3177d2abe0d4830b155e14d493680b515f52abe8ca88731086075455e860f02062aba577ca490dee465443c87ad17b22bbc5af8577170a2c140e992b3187609fc1034b85a32a21ec41e8b85161a2ba44e990dd16162c4c2bf8a2f0a3e1ffa5c2c5770dee4654439884326ee0de495987b72c1a46544398843293e074c1828b8504fe59148d48c6d088a07ac38a831b22fd2e1660a8c59055e274c2f18c6496bf29242b78aef0dee4acc29a8ead016a53c2577c6f7232a21ec41e88790eaa2e0c5778b8b0aee290c28f92b317222b443ff86830af616045c78f8d170d2bbe0d4853524da02d45c84a49a32a21cc5ec8165170a0c2c5248aef06164654439882510861bec18181d52402183c36a8b5f06fa2f0c5cc82af13a641745e04b5f979a2e6caac89d302624cdc5e54a4997b205945c2830b232a21cc4218b5f06060754aba8abd0c1e2f441be8a4897a32f445cd86471d592e168ca887310861bec5c29307264a2c148e98b06a64b46544398305104a210c37d81d326ee431c36a932506fa30d4b9782af13a64174619532598123114aac89d302624cdc6215307970a4654439884316be4ddca4f830517ea191c756972f06fa3022756c31b259a556409c821b231e53ecafa8eac97eb30e41be8c48970b1bec5c18b8511b614745214bd982ca59ec0b28bd917ea0c2c5fa9307161e4c940d4853524da02d463b5307a32a21cc412930706160abc966955913a62b8409c8c470262565caca969b0bc631ac2bd8c55043615cc9d24bf5971a2fd45e7968117de5064157955913a604c4acb8e5f25462f6a5facb8d0df650644e9959f2b2d2f660b28bd917ea4f6ca08830b264b465443c8755186e31ac9929488a7b705942bb8535035202d48f7830b18ed2fd68ca8873108605945fa919510e6210c983830b055e0c6c966955913a604e48c78ab104be178ca7d8c5497eb4c1c18582af13a6311c635905d15612f665fa8b8d17b25a045f7941921ba4f6ca7c8bf6ad0314d405a81a924da2fda5eccb8d232a21cc4088bcf17b22fbc528962d2832274c5f24bd9979e2e348ca887310225a045fb8a5117b202d2b40d6bd14a21eec5ed565788c6440ab01c1d51721522686e8c76a7b715ec2bf895317c94c9613f946aa3c3042455e51d3a3c20df445d860e96bf465443988110ae65044577830b160e2c14acc84fd06fa142caea80b504122d7a577c84315da2b9c57788e386fa238a7d5c3bf0a5e3c4a6bbc37d0c1d2f663dd852f17b52d7e9598b12967f35dc1d54aaf86f25a8251ac8bb03a6075451a463780ea01e42b145d5866224c20b2c64502c912e615784f682cb2cfc46184b902ca0e5cafe863682cb026c1cd83890baa2abc59f88c30c9a12e433e86f5158e17d4725932529123eac0b24aaf81362cfc38c970e8bab243425ccb5f01362abc4618b3f09721754b2b84f7158e0cc4b9c45d5ad022f6225ccaaf0e221bd41cd8389158e392c2fa86f10922193459f829f07ba19bcb01837911861c84439881123a6595c99884b91d5617528e9caaf167e24e427b4aaf8c9a230c1cd93db2dde2aba0b2c1650602474ab77c8c3167e5bbc5ec53db8cde2cfc461864d06f21bd439093db27ca5d1abb6d17b11a15dae44a84f6aed34f24a2e85deae1f0f741f082e91dad4c96b879324a91f523c2f256ef855e17d437a93831bfe17d404d8ac70cde0abcb7781c116ad5d4e18197518602306aa2dc68128b55d3e1818cc4ad034e0c2fa8ac70dea5a0415889fe97b305941848bd8ae67198c2ab8748ae2f1a0485d56ff83f60b92a94c6eb2a525ddaa7dd35312b247e2756cead29f61224815426d8dd609b2affc7172bfd580e1f0861cabd715dc00d8111014d53eeaac813913a616fa2dec5bd2ece1164366505fadfe))) (q (ReplayFast.packedGroup 6 0x31326bfcd5b06fa35fa9a9c2af06624ada9a6d765209d470633892c307f6470299bc1d72cd94c969fc8a670ffe297a2eac7110ba94c1e82e958ca6071becaa952d5855e17f295fc60528ad4af68709300a55719b4b1542d19d6e19a422982d0a543085c18c5279811e57aa937c98b2d3d49b603a807700e64d2c12246a5af8619a435283728e831b8cb6344738d2e4ccc5548741031a11ca5afc84f11122d7a89dc4a5227521a618d88689d3b4c0c74e52418ce20e7c5ff867107160fe481052298af20244a5d5175812a15e495e917502bd48062bc8091294d083e870820ea3c304f417e51d38dd618ec09f922aa383589c33151bb87f200d28dcc567060e22da8dac0950ce215e4a9988cb0c724af40af8213042e53a407882a326d24eb42174eada87250ea6d0c6710af2530c75643198ada50dc18c4d719b4235c28d4c4a5105d4686252951aa31b0de48ef447f88fe44e28c5c3d30c810ee633883f7089a40821dac3b9076945d6078970aa14336bc7bb4a49949255da7c7c3dd07c64f3a787c677221d133e87084ce9dfb0fec338808b08fe5152756c3fb2d753116845830b116f55ac28e851f1889133e33893010cc6086c45b40b981720a3c2674daf80665372658d6bf06390ca69149435196102e60d49353117a463c05c93ed06513696b5a8f929afb073418686bf0c11337e43d883d10f21d5443987fb255a456a5ffcbff1d092ab61ec83e309910fd60f080b486672ab49ca4093a57e14d41fa408d8ce208645b78093011a28740398a191d36550c19996b507ee199a5ffc21d1d351a6e33f856b07f605ec37086df0abe49046b381870d36262c23993fe97db024c1ca938497b31a044c74bd7af4a516c9bf408787f60ecc44886eb010d0fd61fd8671093e49241c892ab2456061c1fa4bd1893e20be6b392c30d025c62349c82f0d252c7615a8b1c97971bfcae24bc7a13e1c44b5a8741277a168c9374bc38a524b549c94ba586fa12f2462c711213e1a5c92e8acf118a1d025cec20114112e6e3aa946a973331cc62786cf187d2d7ea7684d528951116b968444963b180c77e494b8cde252a090c2b302412b6637b960e943b18046d748c58cf223124f1c0cd13c525c61af91c08e4f4d348ba46378e224682267d353099d0c6631b8726810f021c18c8a1c8f8705bc3e1494b817e4f2a44dc70323150a2e259828a8f1f427c6f845978ce63a7cbd78e9889cb14f471843258a320192103c59f016d02d60b280b5040b027ca5087190d46194a0fac487266502d61038325016a08140fa841315e657dc1818cdf0d9e32ea102c325040e02d40fa883b040a5b241818cab165a32ec0ea889b0a1e082489a4325840e02d40fa8165082646ea103c1f515e607d42cb8207064a02d40b284e512965c6c181878f2d65252e0b28673232a21e43aa88730ff61bec4718b9b060653d4b598ad128d6480434082730bce091c4a5866289cb07d42cb8207064a02d40b284e512e20c0c65249718ce6465443c875510e61fec8da8ad128d61a043418273060633844b882468b2f07d4209c67328e22dbca678073011e292418e95a90dda18ec09e92f6840f07d441d80b5040a165c10384128f1f4654439830303aa478453a4207a32a21e43d6887311c62e641398303163a07541034597840a02d40fa81650ce65b24a6786e117320a3c23c83030df632cc8dc8a7e88f34d4c2b985971af908160fa93532d921b8c36f8204864b07d48c281f5016a19e456c878f052e465443890b908f20c945af971b0a322e141818ca096bf465443890b910e6238c1818a7716be32ba192d279042619e4a67935d052e4f9436f8eef01820c94a0d447983ea02d423c8ad90f1e5b945cdd19510e6238cb9d4b5f8a3e2e1256cd0dd03ea4c348fe878f0cf202d423c935d052e465443890b902ca1c647c784e5170a2b641818ccc95b33c3c9f28aaf8a7a379a3c7c78f03e924b61d995a90805238e42188e28ea70754bcb44138df61d4cb8d851d02120c0c9ec81d5163502d605a816518f630fc0fa867324e6313c1be8a710a3a477a102c673299e51c45b795a915b2292205ac0b516be07d4102841315e630d44968673232a21cc412833d155e30bc60391e718623c3c61995950afe0bb4a23441383ea19cc05a8b5f040a49cc2094af38dee2bb62bb898c9493086444882fb1f26114c8504413a32a21e43aa86fb15da104c139946b15e5104e8ca8873108621e43aa8aed173619cc40887fb0df60904123807b08260fb4524868115a22bca524ca4925124cc2209d2a508260df46224b9b8bd2576c48d8463188929265768a490d9e4a94bd98c489493311463684fd0bf65f1462940b596be07d41028a49107602d2524c1f526a615cc0d48b5f0df630ec33996c90dbe2e641398a09140e1a04341845d0cca2e6c61c40b5a6a615cc0d486fb0ce65b2436f8a49016a142c46d8b9904e6282450386810d0611743328c49173740ac11897af02be061c74c4b99a31e0c34a23857b2de52e56339821913c2550c870826696bf07d423c935d052e19e48ca887121720cf48c28b5f185e30d48f3851918623c3c6198b85af4a55848814b5f83ea08148c29279052e11e49868679299e4d7437d91fd15e61b3c5838a610a3e2d7c4c5819f064a0d5a5afc6cd0c8e0f8cb754af3988a59345334479a4f2) (q (ReplayFast.packedGroup 6 0x5ac7f18f211fbe154427c8fe1227a3f723e6c25d08621f343e987d10eba1f54348868f0e6621a480a8f2b20323f5ca0b85510812405a434c25d0862016c312904500e221a47f184f91fb921a60b5876f019a031479983cf1e61202e7af8f611eb2002c7a9825d00e2016c278c16b018a4a1a267c64d041f083c27484cf0dea194a1d0c3a12dd1133e27884cf0e5d19669f481de899f083c274866f0ca50ef618d82af2bfe21a2107c4f1259a0abc80f96cf2ab20c6c10783bd099e1ca437a92891ada078487080b52bc64c6c32bc0e30855133eb6783bd09e24b140f091eb0169116e0888950877b0c6caac96cf1ada274cbdb84f1259a086c1de918f03520a8407185e129f65aaa1dec31b2ab25b3c6b6820f0bf60abc80f83bd0ce2082c26795e30116004c9b443bd89d20c6caac96cf1ada274c27892cd077a195c39792730dea2d421ded7b709d2083c4e985fb0e2a13c4966821b043a0abc80f96cf25ea4a245a8872927261bc42da89510732044426883bd018206940428162877b0ef41f1845a841f274c27892cd04360abc80f96cf2ab20c6c274865910160a843978d6d0dee1bd406081e1041e02d48c78b519d0a3c941d0894706162fe45ea8bc52cc22faa4a3cc3d189a319cb308c7887430e84b7095c91725202e966865913a613c4966955906361cbc37b80ad027a578c0d2931b01c6058ca85970b1e0913c64e9831b2ab25b3c966821d055e407c0a8814f02960d5cafa84f10bea1cac4f8872d055e202c8a384030c8a18747838ec10c6d202e5a8809a89e30c6caac814b06ae4b3410d96cf0542036c396872b2d8e57d44f8932b04e649cc274813d1ada04c415781e1016a3e7438a85fb2f6e1bc41b992890d0218cc31897c7128e13c41f583792d621ae442f8843101631e45c993771629202e1858bf917d6202cae4914a9f3b13a43294f2595fa2c52742cf251f3935b69cf94da87432ddcb708bf8871b0cc4ae895cf027a0e8410e838c8bef1bd46b6438d8cf617dc1c68e84a257065489545318ae614c21a9c2e706a554de0e680b4a2ff0abcb1b917eaa6736bc49654518dae1ee25bacb7528a1532e37786e72dfd51466998b3704fe2ed2a26c4f71ae307740ed803495cb35c457252ff94620c0c517419d84de0b3c161819ca5ab0174038843b0ed54afe12682012899184e309949c88d71d94406875f0fbe1fa41ae80a108d60e0c30f86b32f414a560d881d9040207c2921c16302be03c49f1508f917606542a7d2bf0a9e30940e88bb4979f2f3cabf8c46a1130624013502995c24b52769c07300f210aa744c6f725a645ca6d5ced31db215047444d819b5636046cc4fef8a2654ea524c32114913fb697b86ed0765215e91d894b26291e7637182fc89c3124c38085810a1a4d8c94a96af1112222c4478811103620f451184e10b9a00fc42b83a90f392fc6286858109262fc27d2c47b28a13e7eb6e8b729f3b29bc638851b18993c96185908a9d670c0c1944bd789ea13ec8754b5790e621c441290b917ad18fe9988b570c7d10a605087e70eba02040e984289d4b0bc497f4e75914643aa6d5cd811b5539ce739908e94ab3fb452a8a469ce742247d284d51f3d39c673a8e7104023acc26d8e729ce33a9426d8e709cf705fc0c094aa9cdf4f0c8d894cb0d61396e05d95329cb339ec72c9243025e39ba72cce591cb52956142827d14a92f4e5e9828504fe2eb25e9cbd304fa342a78ccf251f3e3e8478c92e11f393c960968f249fdb09fc13e8a969f5b0dbca024e75a052136c73a48ab9f5a22aa7f5c3eb0bba1154b314f259fde3c947f592e11fd954ce05482a2936726cc755551b84260912a75c239053d2d8ea648af116620a045b154c9a99254dc68c51d1817e4742a73ceff01765372a70c3750805537606f82a2a99f098c88d50299d6640a2a64c2852aad3b4602e8ed09edb539c7b642ff855e4fac17f444d889a1ac2a5dc711064e417c9c6515587d258a2260c6e722a90da6260836907d5214e42986408edb11643b65127a0ca11048364b7596ea09f48934b7595ee0a045ba4a3d8a163d1c3c14a2d947a28b41408a32a93f17e4a4f935ea94f14e489854a5ae965c9c88d461da6625d2c17b43a18742026a2fcc67d0bf2076c30e549f8dd62b0c4a851258afe449488f54898d061c04a2dc57b2209515e37996cca7df4fbc3785455a2ea4f3aa1fc5f504cd50ee1bc90fea86b16044fcc5cb13f253b2a0dc1b90c7d5066612819514d150460ff88a3026d501ebb19406a2971aeca45885d1afe59dc6a84b13a79e0b5c1bc83ed2c7d2bf61858afd06065b3c5954a2783aa289a12fc8cb0c720de412f94e9279d2bee142827d1721075e0eb960315f5075e0e981d716253da6a64914b265e0b7c05d81268f7753f43dd49058dde0ac491b8e9c8c5b18b4482473d8e161bcc39e82da9ebb002c7ae822b1ed14cde99b8a2d03aa290a514c02f0562596250bca250d06367450b88411086096485c885f29da1adc35c8585145113a6157831b09d255629f6d1f30b6e4e329edc52b07823a729e5c577022253acbbb53ad87ee40821e0c11107325dda1c5c39501224e121bbc5fb07820fe41c58376a74b15f463251558dd61bbc8aa4b2996522e4c1828c1696530c2c5945295a52a4d8a69dcd3b060e31fa69ecd3d060e320a9bfcc71294a) (ReplayFast.packedGroup 6 0x40808eb081074cec850407f9d623ce41f483d720d64b848324049881a1b0201dc00124c20f7c83191c720da0f941ea9069224e03342e38225000b47f479c400199d201248368beb1fce037483485c7086e030c035800508d2201440188090eba1e64916807f000200ec14490111d6247dc82c82750105001606e9069081a418c00280dd20d202b42028409277e419a002c53f17f231fc79c80dd20d201248368437000a030c2e3816d03c641841698f95044a418c125858d10621e6c0cc8eb1025a1e42125c04920da137c26b83c720c90896206919f2469078e024906d01ba41a463f8f3903c648b41a18d5683c70124836816d01ba41a42e3806b086e030c3c9879b105a20342c784690e66102483790670cbe09545e287f1033701748324049844a418c0028beb1fce22a406e9069018601247e38eb101b6034482c8f39269600f4206923522721d843b28799101a21bc83781e320c20d441a1824f133a066c43b85c9086a41ac02cc3d520c90126758822520c600140248beb1fce22a437686e901ba41a406180a91c46036c06890591e7200f4206923504961d843b187650f321d44406886f20de078c8308343049e066c1468461004a016443f42259d621e442758eb101a23ce40028beb1fce22a406e906924661e6c40682250fe60d941b3906520ce1024923422581ba41a42758beb1fce001445492330f2a1d742e48eb101a23ce406d9059018649ec03f822508120d9c83348a982d605a445490608fe7034479c80050dd21bbc0528e23007600e48088f6501e64b02275cbeb1fce012400286ed0dd202a4711812d004a3e52112c00501560294110822b044a404482b81bd00aa286410f424b800a1bb437486ef0156388c1108225167d01267588d590092418c06e90690186034406c87f31e723f9c83284eb09f241ac7ca85c904961d843cc8f029ab33ac406c8fe70fe6419427584f920d604b47ca47f38092418c0688f39007a0374834840d09a64c9c3f3875d0fe5012606e9069009210d45a8c3c920c92cfe17a90568093012427dd06b07be3ac2024c0491d62142c00286e90dde13ec1e5850491530b4c7ca44fb85a60012024cbf920c2063c75880db00920d4427d879187be41aa27dceb101b641641a1824f02d631fc79c806b09a6001406e9069014a172427d812d1f2a13e48328e4b00ba0d6c59f44fb80d622a48a64005800a3ac213dce230e5d092e06e923520d1001600283d720c9039e1e59064800b034479c806b01b23f9c06d905915c641ac12580dd20d2030c0528e231ab2418c0248005080a102483383670aae5304348853f1f8e059c13d813501ce03b433a8f9509f6517213dc43500ba17243c8878d0f0e2034051879326e209ec0cd400581ba41a421a80d91fce034479c8ae320d602a49238807100a1fa43ae94171eca1fcc00283ab09a6136c5a847f381a21fcc79c4d5981b23f9c0688f3901ba41a4061840d007a491c402875d00fd2b8e1f48eb093c7134c99347f3818601fa125c24b20da037483485c717f1092e8368bc520ca31fc79c8bf900d6017406e9069086e030c1258289100611a4758840d07df0f84831424b93c6037483484371d62036c82c824f0496418482b8ae3100e20143f487f30cbe419c1b0840912da383c1f784df1f8e14fc7ca82f302892b8e06e9069018611a42048ae293c741bc4f18d57a0b2036c7584d3b8a7e4efa4f1c06b00ba037483482510d6a278c5fc4ce99e7231fe0688eb0878f0f1c8354bf99fce2fae06c8eb0978b0f5c758405980b23e5206ec0dd1d612d460138f9495c7197c83347f58352025433f85711f4a45d43fa4a0f8e22538ca55494d834a3f6208bc67107f63bf408b910f219a198c334970711a1026604a9385027e0fec33f8d672af2199c37586ed0dbe1b94109922b129a3b0c04c49fb8dbe359a09fc13f095a48aa12fc6090c0e073412f41ad9cf606b24dbc673048e47d404792a093534f3c1bc948a92c35b2c358494d8af20b5c4d4855e8d93527477d86c9245224a2455c8ab1a75251e33f8d3f24023a0a45fc60d102e27ea455c20f19d20c0c63f48698c6609bc99748559ce23aaa405c8ab136d1f562b985dc8a931254a2488731022209494e854921f91f4e2c0916726c51f365528ae308c62b4a348c55b22bd1a3e5348a711e0229b230ec5110a1a299a2dac6fd117e558a2a8cf5d1eb5078e87481e2877b14fc2da431b9aae3564a768d5a841f4b341de865f0cc25b3c10784cf03c219b4359821b043a0abc80f9559063613a419e813909e210c4777844f08a20fdc22380b520560e842a886910c3a4154828868f1fc91a467ed9041207e1a3e2e396868c3b0bac12e861d10aa1f3c18b91cb02d63f8a30ec25d0d221a3c399861f208e187431290188aa34ca40a5894c89e33b940d280c0877b083c157901f2ab20c6c09c83bd0d32262c4b095e2877b4b3410e82af041e4c1430e831b077a19b49399559027a274cb6784cf03c2407c27482eb067a198c36f86e5221e18ec39782e522fe02d401b8151029e283c0a583a10862154480d904b20863cdc7f2805b04b201c4278455188620cf440587cd20263cbc7ed903d00b6096c0628551208205b4991875b0f2651ec0cd85c50616251a2a8c4d30aa213e481f913d20751f3626986b3067a09743e683172396)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac400083cb001e41ac0039069000a419c13a8f6520c600fc1af8407096e0e0400187da800f0f44000c24b000e3f9c0088f39000245147584001a0ca3e54758800109b641ac007d1fd013a3ce2000c001000a419c832896d000a419c1b0843b2b721f9a001c7d907e100067ca800520ce419400090690006418c2058f391d6209d47b280e9000a419c21d80071fce01fc0a483e51f8e41ac0b784db244e046c3b940039f2a00042c690688003101413a8f6501d20014833906506c201740038fe700e201fc0008409080e3ce483181c902923f1c0b7800f019e3ac482c83df046208dc83590572022136c00181b3245d003e0b782751eca03a483280071fce0014833800f0efa1dfc3c492d5026a09242a0906d0302277422c906f04a2095c82c823120ad003e0b782751eca419403f975509b613ea003c007001e41a42e380cd000a419c21e82751eca00ec832804320c600fc1af840708d23ac440383d50fbe23b4835404396a200ee007800720d205b4002906700fe0d8401d906307ba41ac26a89870fd61e64919403b800a419c1b08007001e41a42e380cd087a101c2348eb1100e00ec3f489868077001c26a84df007641aa007ceb1000a419c2c6906306be001c13a8f6500fe0f441f29065077641aa003ceb1000a419c003843b20ca10cc06440079d620f9c13a8f6520da003c837800100b24184021800701ba095446881871f8e03ac0c58f9502d62b8c835807f20d21724723850101ce418a003cae320d6001483382751eca001c02e9065021641a41e59063096e101c04b410b80ba1d8206ec05920c22b8c835816b000a419c03887f10f2601fc91980dc801f3ac4007906300b2418412e8ae320d60f2c832805d09d605ac002906700e201fc06685c922b9003e571906b000a419c13a8f65096e3ac4007800700ba419404b840701930f448344097800a419c1af82751eca00fc03f83810fc21de4086400f95c641ac02c90611d62003c021c0cd01b9003e002906700e205ac12e8eb106be09d47b284b7007e01fc3b58769252e1ddc3ef91790f260e04202840b1e72010cbbc82210eba489c82c800f2642603482b40599d620f9c75880111e722b8c8359069019a41b4002906704ea3d9404b906507c2418c2038059080e23f204bc00100e626fc837818d000a419c22a80c104c6416435a8971012d00ee01d8f94801301e44c540059d620024002409d87ca0042004c00903c60042004ceb10216002404bc3cb20c50026085836d089e3ac40048fc7012e41b40b982751eca03ac0648f3920d601fc91387730ef61e1c4cc81351f2a14fc201841920d2391c04e410b812e41b483590651d6209d47b280091f8e03ac03f86e907dd02768a28fe6812f025c0648f390842107c13d409781923ce404b97791d61025e04b906301923ce40858fe702ae0272085c2751eca41ac0048fc701d601fc913877702ce391c834810b03160f6a04ece231319025e0648f390002388c0e4841b1319002604b906920d6032479c800920da11442ad93c120c609d47b284b7007e02747ca81491fce172488a409d801241b40c3855b08a201e400080f7028a0abc197888080b31f7c40392468013025c83480c91e7241ac1f682751eca01fc2e18eb102923f9c0b6809d019a06643cb87930f361dfc410880d13323e540c180f70012418c20e886b039e113c0cd8058839f01e400081e70181002606685c300fe05b40cc879b101a1e5c41087770f2601e41f682751eca000477c886b000e002402c83650511025e0e7855d1c4600040648f39012e409c0008ec7039e388c00080c91e72025c836841920d601e40a494371fce05b404e8eb103cf09240219779006a088410981af2af2415c10687af0ec502762e282751eca01fc1ad836706da418c83284b709aa02720e7ce230002032479c809720da1064223906b04ea3d9403f93c10a0e100c0a4906320ca0d6c1dd8fe6812f106403c855b030e1a44018801f0c02450c04b867313c216e4b5a918882171e5c20b40c99d620f9c0084059905a1f9421b85c320ce01fc227845320ca41bc26a96d90c461a0c4c385270d0e1c742c5836322ee445a008c0111d61012630d81e680230f848349063246a1d7c3bb87e900fe3ac413a8f65007216dc8358011096a01240858059246a1d7c3ef87e90eb61034035805d06ba4c9c05083830e961c140e782ab1415012613a8f6501d203ac7ca8fc7270e4fac4f19064802348d43af8777019200e40248011021916de91a875f0eee032425b92270022012220bc0011d8e111c13a8f650f16486420b905913ee098c5d3441784ea3d9407581670f1604d429f80011d8e1d8c837807f0196066420b906b0b6e0f3483245b782ce01b402e844301f9105e2e0841720c609d47b280eb088e01fc1ed92270b8a1dcc83687e50b6e43cc2699065088649123b1c07f04ca09c482c875d20c10f6e75882751f2a3d94075807f07b6418c91387730ef65bdc3b0c3d120c91d7606591e88dd3264c3ba92268d8301c4219840721a9163e8b683ea8b1b0f6c758450182d23c0c26d811b0f2513ae1ed9068878f3e249bf43658492030208dc7e50ef60eac008811a86a30f242804343a1e24c9a13aceb1000245b2125c3e71d61078e1f28eb080ff3ac403f80dd87ce41a203fc07f23fa3ac203fc07f20c6) (ReplayFast.packedGroup 6 0x59437a83db8c325b1a1eac6830c8a29aa1e8d5cd14bd0f2eb0d91d70d990eee2d28acf138d0ea68a391bd29350e2ebaf8eee8703451c201436d8e2e5bd21b2d5bb16f22fec0e88c7a86c70e8470a403ba66e00ea16cc3fb0cee15ac16c872e86b7372c6e98db51bcd0b6637096ba855743844c742558aee495211bd779248503ae15594950556508c075866f0dea5b1c12a8c6f046e0cf4625895529424e3419391f30d5615ec52791692f62316211bc2ab2846321407586f52d9208da155c0eb121a083c5dc423781d617d4337823718ca09546258c6f1e4e0a24897427ba84a059213ac5f50766076c0ee8acd080200d211bc56d232203aa08bc57b063103ae08b8237185231dc0758c5904aa312c287944910e62044aa58c3b18ca0c242a48b90846f03ac62c825518960cf411b8c6f022e4e948b4411784aa312c0758c590a1e31dca2488731022552c08b8c3a846f03ac62c82551896143c63b944910e62044aa58c3b0ae211ec3fa81a920562e442bd823718ca274ca7840eb84ea31f4ab1825518965ca463b80eb18de0954625827518fa17a44398843123630ec2b8847b104a2044297854b18ca507c24a83790ce210941f685430af6177213ac0eb18de31dc12a8c4b0e320efc297827500b229b428e88d90e4230ec4398811104a4794155427584aa312c53688d9187606a491c40eb84ea0954625851918ee31f4ab186cf10e621ec61d8811107a03ac08194d722765c52075c27b18ee095462586cf187631f4ab18873104a204428c820f182a0c145c880eb190a363c155c0e918c903ae12a8c4b0a320aac1bc941f094a03aa13dcc7718fa558c43988251022095462586cf18761464614827b06122e441558379283e12948e086df02f50aae12a8c4b0a320aaa13dcc2904aa312c3678c3b18fa558c43988251022146450d941f06f20c241558b9084eb09ec12a8c4b0a3231dc3678721187621cc40885fb05b20de4a0f84a5119a09d216cc2551896146463b872110e6209440887190d9e30ec02c82ab81d202549c28c6484f70954625851918ee1b3c3908c3b04f60de443d883d04aa312c28c86712f6e17ec642828923423192144c49516ad09ee12a8c4b0a32477c63b4275905e321212ac255199631da12ac57715b21bdc12a8605016a26340f042578e2e12742bb86f70a56382c1e08905021e19d212ac25518de30a412b8c5914da065428f872110f620f42e6857b0f6e3e341bc939918f9095e614825518de144ca24887b107a29b40ca89230b9a31942bd849f25e6525212ac25711ce095472f82570a1615bc4aa890484ab0954acd88e704ad095663e825718ee4e641bc825484af273c63b825718ca09d4614827b190a3aec9d3427b84ae319424f827b0bce17a463e8715258e0abcb73427bacaa555213ac20f0dee53c4b648b9084af15bc37b8275190a230c63b912f04f653c412b427b90e6210c1578bc30bc6316213ac56f15b2255413a88c30e22427c8f983272f0e02d452781e084eb30a437b830904af26345c8413f893e04fc5e892d30c75095629488e68497120c89c42498dfe1e147f7845d07da442a11bc811104a41c20f3c3312039078e7d38a2e839f29bc85d81c9861a0c3c4a08a5a8337088488d830514b60c840cd41b3860a296a0cdc91314b906661868199119e29ba0ccc19914c61c0c2b5867129860fec33892c3245620bc2bd93eb0dda1b942fd873505ca1a0499886668333129496188cf0af629bca188681105e521453594ed1e1e29b20c1c3011b42296a08dc285145d043628d86d082170e2c8e991a881d715e493a809923264b0a074c4952b79039e37e88330c5103761d485ef0c4d03260478242813b237c76d4097812e559c6824097ad0a2f34b67973c80ff15b481b4059853e07845dc805900fe0c2c04b82e92049025e140827f160501fe03f95911772448402c8aeb03c20a7c1749025050a29544798b81176623d428f913502121c84a279035020e041443985ed0bd60f8cbcb903308c6442203fd59100b22bac0f0829f00fe025c1749025206a2f4c28e8a54812f01fc0f095911772448402c8aeb053e0ba48129035050a29545c08517226a4d5ca64407f80b22ee4ac881e10a6a142c390887315d60a7caae852f05d2409414294c914aa47c45c040599772153c02c828515d501662a7830715d6448402c807f008614bc45d81d311d256448908bb900b2142c39088790eaa1ae443e87d710f620f4a4c854f053e119c29582e9266e289c0ca915323be194c1e9834702f2187c83d825d2149016603f854f17724484ac8809700862bac0e988eb00b2594c50386fd0df62e3cadd84f71516225451a4059ab222ee4890807f012e2bac0e988eb0086027445d85731e5256ec98586830d024c242fd97c51176153c8908bb92b220a7c02c409da2422bac0e9807f053e56445dc80970086118c5c19249144e1464174907e812f0c1c2a7407fab220a7c890809700fd016631a8058812f0a7c17483e91d7d01fe17493370a2e41fa02cc57315ce23ac14280592ca6281c28586ff0df6010c79495ba80b32b9c142861f05d241ec02c83e123fa41e42148f4480b32b9c14282e91d7d010e58481d3170d00ee5288a6903a228ea008c9d9001f166416c82710e89001e1ac95f906a90016a5b9206800700a40178fd08003)) (q (ReplayFast.packedGroup 6 0x35c422243e587be2c8c2bb86f7181e535466b89d508890f7e66d83db812e303c53e832902121c84222887310f2204425d8755139a4f641bc81cd206202d21eacf750e4a3e0a1e8c5752dad0e7e607839d860e3242008c6832615003e008978326aa427c388800f12b10046485871126aa1aa4008434594ae2e4c0848bd486831bdc4c64249ad6a24a2046c539011a068c579830b14ad079e1ce8164811b079c107808d21ba52c20f3d0dd011a46da0e4c3071525050e35f90c681270c2c0d1408d811a14d40d1830314fa083cac2408d8a16050c0468ccb0e4221cc42181a30606024c0d1830b15e62942049ca2515020c1c1078a94811b142c39081cd04f6068c046830706160c0c5498a51082629fa046c1cd0346075404992ff03460c2c43c8755041e0c1c5239471011a09cca358a888127050c0e4850b15be4e54439884301262b6c2f496730345024e28581c902862b7c9ca852b157e232435985351482024c55287cd2ca6337a049c09304922b220a1c50b06821bfc38d88790eaa17ec0e486b30a6a068c0a1830b14b20c0c54389e10d021adc56c87cc8287050cbdb81e6868307242958abf03460c2cbdb8a4d0c4240720fdc3070345078e17485d483931bec285871b10e242e4344887b107a1cc40f185350a5607244598a9d115e024c55a8759110a1734880868b0682033478880a30f32453a0e4c50b0df61c6c43890b903c61accb1e81fb0e62024c55085fb0e62072438a8a89258e0c041578a7483f7142c37d871b10e242e4aec868b0d0258f4439882503c60d1420e81fb15890d16aec868b083a2a7a0fdce4f0bf651e43388715231607ec94f83e3073d078e295850b08c61bec38d910110f221ec2c08755107a22cc457946b068a456a0e4c20f0a6a0cf40f181c9236d078e10797b48393142c29581c90f01073e18181a283931c840e488c919bd0726390887b107a1ffc2c088af19bd06ce44988bd219616944a795308347066453483f10237046c53481998332000a08dc11b0c9a29b208dc11b0c9e29ba0c1d5af06620abcb17945901f6283a08dc6f502ca0f6c0d188b714be299c23188990e42526408d8cde8007073c536800314de0264534818303920f7a0c1c3d1000728bc0c181cf14da29c40d981e314ce193c534800308ba0f520f1c1b30306073c5368a7103c6297c23180030835078e0c19249036728bc0e78a6d14e2193c53481e327f206ca0f1c1cf14da28bc3278a6903c61174538818307ab14dc2bd81b283c7106c5178183039e29b4538864914d64544780971127f20de466441c9813229a412a8182834709541ef4183834629a404c8a6f039e29b45388a2f0306192453587010d063e9c600873714860a0c0e48a5c8307068c534809914de29840c18a5f06fa073c5368a7114ce118c78083ee834728bc0e78a6d034629741428a710c9e29bc1ea930a8347078c43181a283c7068c28581cf14da29c453786fb116e0f5486588bd08ba516a0d1c64f14e229bc37d871b030621e43aa8a6f039e0f94536418387a229c40c181a314e2298c3818649297e29ac2bd81e30837193c53441e3839e29b453894ed0d06078a0c1c1cf14da0fc453483d114e228bc338950314ce106452e818314ca15fc0d944198a6644c21e8c40514de02641e88a688347068c0e7c65114de02643268a688347073c5348a6d03460fc620283d0839f29b439893f9013229bc51781b38c92454453541a394c2298c30e873127f2299c52f932508c620dc4fc881114d659e43228a6883370df42f494131e2e210c5af40038e621acc302800314ce14a41bc86490d1e29aa001c00314ca15fcbb083ee8007181429686f30e621acc24e889f0ad24ad491b83790d1e29ac1df8003120a17f20ccc09914de066c20d4099836602640cc841914e1066638c81cf013319cc44f809914da027c538919510e606645328dad0d36298452f8bcb06fa56649f282092ba9066604c8a6d013e29c48ca887121720a5c0cc868121765e94186918f14cd0666302809914da027c538919510f620f444f92af25924abc22e9579052e19cc44f92bb031e03848718e8114ce084c0d1924e8133026453897b7294229ac3408a2f0dfa55d45ce85b481330fc444f8899036646543398421067a083c52d819914ca026452f86cf19be298412b96088333465443890b910e620942bf97a529da511c3408a6b05da50bc9444099a32a21c485c889f01320664b8b44218e3210821f8ca6708521c642128a5f0c0a0fc405a8a71039a078437d931110760df453044298852083c52d83050fea290a214c719084b106c53884218366073e0e7901c883b144c3c291b30afa126423084670f86435a0cdc2e70336192499a8327297628a4b93419b8c0a0fc452f819b28ae290a20dca5d2ae210669a9901c8367244c52e8a43041e06ca0e7ca6f14ba072420c8a5f039e29ac9cc944706fa15ec53089530835073e10c97c30d02073a20dca6f2732511c1bc837d2e221edc5304419913e021c85d944714ca4654340857f10e2263c4f08a67217229ac36f9259296629b220bd76312ed0fc61f8889f06a50fc6534840514de02d40e695752f6e29aa1f7c64914d50f7e1ef8a630dfe297c44c8a672c1a1c6c66f887902362e6a1f2ca5f113a226443d883d07be299ca35811b22b6583412a88b687bf) (q (ReplayFast.packedGroup 6 0x56fc1d394ca8b1b166429b8a7f0a9621e43aa850f15062a141ed8a870df64c442c68a452c9214a22ccc50f15062a142a588790eaa14dc53f86b708ba0f6c54388712172106c53c95df14f657640838379220e29d45e587b514ed1636542850f1506152c1ed8a8710e242e420d8a792bbe29ec43c87550d7209cca18857b039a26da29bc54b10e242e42878a83083629e41ed8a870c8a2a04b1e852b9186041a287c64d0126384453f850f0a9621cc408841b14f22a1441d8a7709fa1fd453a450f9c220a5c33c8a7f0a9621c485c841b14f20f6c5438a85020e3c2c5c28a7b0a1e36b453a8bcb14ed024e0498a448837106c53f85370a9621e43aa852b14ea106c53f83db150e16340838ad10d061914540458d8836230c53f454b87b62a1c8ca8a848a57106c53f85f5249229dc33d83db150e2a148ca852b020e0a248d48a7a8a57106ca328a7e88372a141ed8a8703460c2c522919510e614ac53a88e314ee15dc37b8a8507b62a1c8ca88790eaa229c41d92b3020e2a0c2318ad12bb61a0420d8a808a57407454283db150e068c1858a45232a21cc92480950cfe068c4218a770a52075455e9389020654acbba810687b72a1429583db0a9629fa2c5c5731e51152e0d188a70616407452294a1064e47ccbd88a4f0a521abc0ea957515010f6e54281a307b621d41858a45126a152c19487208a930a14a3543db87b62a0c04f901c87b72a14430852b0346573453a830b203a2914a508865126a1a0456883da8a57068c2958a7f0a92152e18596d5148915265428f0b020e14ac53f8a790c5e068c45083072b9a29d466f85378c9a2a0a295ca85034614ac0d1830b15e62912295ca790dfe29dc65684930e3e21cc40884fd14ea0c2c52280950cfe1524a958a7b001e041a294c1a3060628c4183820f1465017e24c85872ec253b44448843104a017ca0940dd8e0a0372293c6732a35144e1cb949e8a1f4d7434d426d8dca09b2280d345255513ee0758c8289d7061475244b5a6aa22b2241d01f0e25119e077976888c31b9cb99444f8dde58ba136c6df04d910f61619636884717ec87644218a7643621a9cb3b041e174a189c19b05af0c0c083419b84ae31c41da831303360b5c635419b8336193463743138336191c637425783361944637419b833631b432482388337095c44683b506ee25141898c6b04725c041738353294e4cd4639809718a653b40cd85871a9d0c4e189864f18e10c4e12b88792ac5095e210823998e21acc1da83772d9e0c4c63697b718e61914635825704710c4e1da83770c3e1bf416b831318d5108646784210c9e31aa210cc35108e0ed4a538649012e1f8c63643b5aa4e109461a843d012e1084635837d076a31b42fd8377084631bc61189e107661a041f68b0d050a1ae4a45885f039a1fecb478b6e887b2bcc1bb40e9902220940744425876a31b421286810d4e108c6378c2306ee549cae68095236a08646358b0d2416073414294e9135110961da8c6d06ee263ca93442386ee0ed46368a4b2a4d0ed61bb843d18de19e421283b518e231cc21190bb0d02549c1bb8945055e0864a4b89e125ee31ac37586df0dca55d40e68245027a023c33a443d8c3e10941da8c712c4221c485c8c73084652ca212c3b518e619446378c23161a4f74211c377061a25049c0442186ee2434a9343b586ee4d4ca9343778852563a189c1070e3a21c485c88790eaa21cc4088c6f0cfa1bd44a2893f128631b41bb8c7329da52cc341857b02f20c4c50495db019e10dc3b587e90bea09ec0ed81dd0632317caa08587270637fc4ff87b72c160bb46b88097116e051416283b508463f3a1bbd4a10d024e3419386f5020e1bf4ba6867d13aa027c6378a0904e60d5caf191cf030223449ad42d798da0b5ca5086810bd21bf404f8b0d18de282407382012ae90b5e636962110f21d54aba81cd0e3210841bc823905ae0254818930d18dd0b5e30288ba84af095c5c5820f060a041a12bd19510e242e4439882510221c644a2820f0c8e17ec16b8c5f04ae49e41bb8c532bbe1a04a3c9579253d0dde37b849d06ee45ca12bc097116e03a211ccc71186a08e4639919510e6209421e8257089d08e661a8605128a0c9ca50938d016a068c0e681e12aea31b423088d904721092230d5e306ae0604356443d98e210f463695372ae910f66388c530dfe1c7443890b9186a571404b820f2f6e10a40838c73087a317caa0849911621ce212bc94504ad113e638844f012d0b5e638919510f21d544398c6f087a025c16b8c35089f22dcacc42d787f6521485a82d6887b19cca144433816a56cc0f24429841e1112212d273012d10869cc8c7088370efc37b85ff07e312749ed43ef920a1bc21d1c5f50cde007c1d18ac32806026c98a966907cb02fc20143df98062dea1cec27f05022cf21c7ca551459041e60780170ca23374323864d19b22c8cbbe8cd6802f005c66e81070c9e335a083c01719ba303cba48c9105ce529c5918649266a025c53e81d529a21eec65f4017981e0e741ef8c0f0aee2c8c00b8e0b24aa040ca6a8cd6802f0f7c5918a7d0aee12c4607897d1302260c65f90b710e6210c1f28103020e04141c78cd706161ee40ea8ba10bce17b42f5979729a219cc1bc91090e4e5ddc20292790d4a02d40dd8016871f15dc4c18397071e54a4bbb81e70946) (ReplayFast.packedGroup 6 0x50421f93cb1431024e048810b0442561c08580930616066c11083092c26479caae410b8126088419e819106160ddc182820f1e5a479c605409382160884049820f061610a479686cf2e5d042e1108093041e08a41859195085221cc43d83051e5a23c428c8825137a20f41bc8671021643dc606422981260646107809104422ea2049c30901220c2c0cd8221185a30748ca809309ee368415793068127563caae86cf2af5024618580930bde1c8443d883d10f21d542f1873104421c64184892512420244abd86cf183a1bdc2bb92b309f62b448ad87ff28d64bc412884390322064c114876f2aea1a4a048c309124e088427b872110f620f443c87550e321c4497283312b9e574427d821d027a087c22e924101224634aae421f8d6e5a242e540918af219c4810842f0122087a2f7c5d50125178e049830b0bc6175439045e38e320c2c04f84fb29421a0443c87552c925edc2f195751621178ea50868106161c6404f84fb10f21d5411486b88bab147c0d145d3989a144462d44e79bf637dc35a8dfc899b11ec90d44a78c4a4a52191c3232281113e03b8079016202cc724441585a607921dbd3fb1d2d0ed68e28246839f00ac01481ce85a700cc339860305a50e6e03b81de85a7085c0ef42a7806a2864bdd421f80f246ea0efc665282a19a20e7d5fd006902960e7820a802f029400b93c51c2e247c1838414814b005c05980b1015e0294a5086450c9a258200bc39b013619341538331064e0e6c00b85f909ed005e15386f50bea005c38884a50b5248f42844017a7060a9c19c833706625d7400b804d043e34fc9714017854e0c9c32782e90c8a0cdc9979383089e0cc438885f7006a077c37782d32c160edc2bd873f21261414044850b07d2056c0c78017013a22aa00bc72110f620f42e683b50606005a10fc01f03ba087ca01444f889e1bd42fa971d2355113e1cd87b6854f17d41cd84a7003a0774026804700a213342e994a1271a363c2bd97b10c9e1bd4227850b09ce54f415382af0f3e17540cd8b290e4221ec41e85cd031e056a2eac1cd0baa1f2c43e87211651113e32781cd0dea1914b93844f2a7a0abc59482af054e3114390887310f61f1441e85d50346066c2e6818f1dae0b1472c45d586060afc79681090415174e0ee801d0dea193c32282e909721c44b7a961f2e4e1d22253c64f0ba600cc8a384a70c8a4c72253c64f0ba60e6c1db96db094e216401987110baa1d141cd83b72db6451c25388590c9a193c38885e30cfa1d0cb6b865f2bf60fac502801326b5178e27696b88bab528432f81df23e61bd474c867d0486473c1ab45d38dea5c743888e4b006a1bc40dc96f505ca13d49c6439b8c36193c1c985d50ba605941cd83892b2232645b48e9a8ba70e6c1c48e4b0baa363c1c483930e221bd432286110c2e174c37845d586621bd4308971d07120c9c327944d0726059464c45d38e8e42ac22745cf80aa011c1f5447788ee4cca2e2c19f06ad055e0ab83588b7317149a645b7863a0be22a8c5511e6a04ac74845b59cb214da2d2c6f30e0e3eb22ccc649209116368fe91a32485152e02d94bc8a6f068c287c303002913f60ea837d057e1f1c3e48847117d06de755812f036d13861858a5289370c0c66143ef87de010c62a43ef83aa0fba24cd1fd2442091a239c247008e487a219d49d23550af62c0850d29da1a0c4fc888908c6210c27082bd1449107628a889a883727947b944159c2e25a21f7c1d117b50e9e38895d10662573caa781872eda1d0a031c71121820e9c031926b0ca5018e2b8847b0e523b4c1d383ef0836105432980ab08e60f7406a8062882b1ca420a865288371694b1d978e87df15c423d921b0bba57bc2d183ef0e523b4c32984150156037c23944158d3e03043a182630d990fbe92c8652874f1bcc860411f836e5074095811e836f3974730419784ca533a06ece7b27c1031e78c8ff11f4604a47b840b99e323fc2049c30b0335023639695a08073033c0638e56800b02b405986a900090056294801514fe082c0d181d50126065c28586f30ce6233c9f2927314ea29ecb308a76802b0054321820a802b082c54080150ca22a0a00ac1970172041c01c8a87041600542c0853314f1005601c8a870d061c040cb850b0172041c10588a5114253b4444888b111a223c408881b108a1d5441e8ad1011a14cc53b8a791446173424990fd01ba126c01f96af0be221b431481b70029065e10581fb226229ca05cc20b0de6068c1858573131a291201cc039020e082c29d8039020e068c80e830b0172291201cc20b0ca2024c54183a71502082c37982210ce65b349f2927314ea29ec53b8463092a193c53f85290bd2246c1be863d1b06210442488430d02208c400883d10be559420a85490af600e498985cf02ce065a1d3c6490417143c54183db150e2a1429b858d0d021a0c54085fb0e2a38441058a77074e29ec6b392c7056210ca1d3c20b14ee106c53c83db074e2a1a105c50f15060f6c543858d0d062a042fd86810a6e29fc2a58873104a204420d8a79150a13f453a8d67041629ec1f6858724d10e9e2c38a850a9621c485c83db150e44dc186850f150616343418a810bf61a2c340881910e6209420d8a790df6229c24c841d020e02341f783a70b310fbe2b786f70e2a0fba2ccc951011a0e6422d9170874f)))) (q (q (ReplayFast.packedGroup 6 0x24ca275c3070149133e0528309060e23a2182c0a504af0c1c255422d83aa0d4a052c06f014a1c7403782570df61bf418f822d2f6e258a116c30304ae01bc37e831f0df6083cbdb899a814b095c43980a5099e162c11685b71b5a0c1427545b78b6e083ca9f806f013e19b43fd93e50dc21b7c03585e30606266c417896a8bc701bc4b1882f125501ae038806b13d516de11987570b6d08b6439822d041e178a116c6f710e6209403680710cda083c04f9277045a25e44cd92d9020d178e412806d00e212ac2f883030bc517c6412896f060612aa2c5c06f0e32083c4c8830309f5133e267858b10e508b64398303033608b4412806d00e2258c96c93e51275162e2f885fd0606162a2fec8ef061624722f8c67d104a01b4038927324a612ac181896f0bc74a6c4bc44ab80da01c4255455586064a6c4778da1120512ae499929b1275029612b80a5060b0c2c10783051239029612b84eb041e21cc2558673014a49cc181806f104a1fec036807100d625bc94d89790ada178c08392a50a3215544b545e3860601c40368825253625e403796c9001e1b8436f899b105e238c4b540a590e612ac037882500da01c45798933253624ec2f196c9001e1b8436f8963105e24ac46c80a48bc701c4036882512664a6c49d856d0ff601bc035819b254a14644958555937a02541fd837924fd02960378719014913ae10788ef060623a2255c4ab09d6083c48e85550b170c14474455590e61fec038806b2daa066c95295cd125513ae43984ab041e19bc18187fb0dea5734b63896b255a041a255c9490606083c4c44257924a1ff425589c100de13ac43890b90aaa272433b8941061a42eca5982568aab4d4c33b44eb80de01a439091950e3a142c4e486ff1356162c57989b50a322692255c925095615cc034866d061623d44c687410dbe0a6433b8eef2aee4adc044832e895726d403784ab1372024447a89250606259c15792e500fe4adc4e489af061a537a255c9250606259c48687fc888f086433992f7256e155418693650ccd0e7e29a8e9c84af2f6418f406f80de095c4ad42f191aa0b2a12bc4ab00de0c1c4e2406f895617c403741518212025a037c06f02a20c243fe88e882a301bc3fe892480df0e7c46785e302a21bcc300806f0e0e5854a7082190c3a0bc4973406f8c0217fc2f181510de601ac03785fd0c7a08649738f4309d6095c38594e084af0544035800b00de111c9e18f3f02c63c8c2e38577012e22e408482568c7b05442f186010c3b2dbc4868f930cb654ca2fec06d00d601bca1685fc8c030544035807100de086479e45ff8bc605445b782d3121a4a422fec2191e39178e03f839e82a305441cfd38f124a0cd6180891c84672624181894882a308cc0a88089011e01a4168d2f704320adc17d8335049108ce0a88269046617fc4cd4233846619e48c19185073e18f441a86430cee15fc180896f22a62292119c151012a08cc2f182d1073e01c4035863d0ff21872168c1510112023c16889b5060e095a168c06900da01bc97b86731fda086437682b7140a3adc7e482fb05a226fc7e085c71f95178e3008269855e4bda119c1510cca02542b686870466270403f85fc846b063475c4233812a01b4037807f0cee08d42f18fc91faa08cc11882692ee626da2f1c4630bc508d604a823508c62744187896a846b1bcc036806f1f9208d49f24687940a57a4906467792ce0c0c492466580fe0e7a30ed2a50c3918f631e8643935e0c044bc463d904601b403892d92a41188e21183b28c3b178c4cf4619860e258a1cfc9b506020e7a30bc089011e025403f8139027a0864a3882ab05a6108ca034601938217f618089908bc70c044b5415182a25c02255c4ab0506178a2f8c7571051178e25580690bc617f44ad96c90dbe17c4ad485f98ce6086465845e392b612ac18189950bf25b2437192b6895712ac2f18601118e12ac2f186011402256c30c861713b51866084851b25d1185e2f184ab0c02256c57985f88c03180430b8619060644c429c84e912dd186689885391265185e30b8619119e24aa30cd1310a1601c403691190c9e252230bc07100da4a6c41388132c5a0c0c27488a48c0324ec18184e912f1178e5098257060613a408344ab8bc612aa2ffc30312c512ae4ad80690bfe12ac0a0830b122a086420992f725ce013450c45b7828215b4034806d00e201ac037872f2a921b8c7048e0d1bde11442db865f01aa035c36645ff8be2256a2fec95b0bf30c2c48a45f1860626522f7c6332e4d178e379875727c9059e0b3816d1fa510fe9ae844e88531bac251849f09420b4c496927900690fc61818c1c87230c0c60f4377832a068a114c6cf03350646339807f19ee15fc14486ed2d3504fe2b689b727d20c62085cbab1705024e33980588123024c04882210216083c5d4410b81225cc4049c10b012602d4110860503c1024e085830b012608841078429027e0c14606857f044223c42ba919510f620f443988250dee358c33892b329e253e4609924907223a24b04849121fd04fe04985750122431409f410b8612042c182830b1809042e04980910042042c0c8803307e1064608580910042024c0c88111021e3e620c8c09322d6042e04880930042042c1859541288e0c349e8822101260c2c0cd80910042042c098961325465632085c49f0956) (ReplayFast.packedGroup 6 0x12748ca8fab02461bdc8148ba8865307ec57991950652123427085750be6570422244e1865207ec5798721232a147c2708a5901222b6a270c645091b0ca4390871d0dfa46542c54329865207ec579801724920fd2194c01703f62bcc246871900b107ee390832923721384390850b03f513c60ee94b902c913868ca83290e42138428e951489c3465462791950652543a241c7d107bd0ca6270871d0dfa1c848ca871915ca1fdc19388b72f620c2c845830306520abc24144e18e421c7437e919510ca35ec322872109c2142c1fa847b21951386432871d0dfa1c848ca8d7b1d3e1c8428581a9117a16847a3857329f65a94580448d891a138438e8721232a19b432392770dfa35ea246c4e1091a1c82270c7210e3a1bf42b385a30b6e0c9c8f98acf0d3a5844278851f0baa1c7437e87210e322b7457984e089e3283427845b78e421c7437e91950c8e162a2d1c5670e3a1bf437f9195013e191c6cd458b9b72147c56f45759b6e02445f945678ace4374390871d0dfa191c18391868acf43742b38720891b1c44935850b0d2e19b492e8aa9178e12344f2857323dd01a603487668a9701a42a5456f80d2285a2aac069221114d6034915c8a6301a485240fd80d203f2291c0692dd9144e03493d289fb01a4857447580d21d32212c0690ee1028e03480a2884301a43b443f780d21fc21f9c0690ed50f7e034876e87b701a43de431f863e38c21cec4590e7e0fca118c3df073a2ef41428afe82af08c40ab417b93f605ea1d3c37d03aa13f436b86d90c1a53f45d24377af8222aa1a3d33b24d90d0669b94271a1d0cce39881a0859706140c394aa8367544c63041a187720684165809f03650b2e0d982cb18ca27f418580a517d10c9610782cb98ca08461818cd083c7547c60641b38366547ca8c41b383c608440d941e3a5ca57820d9d5930596544463241a1877206cc1a381e3121a0684192951e83c70ee41d381b3068e0c940d082152a3e15cc1a0857326d61c3c0f1421f815602b46f84215864a0684a89832503420fdc1998215060e323a10ac211060e33dc3678af31a050846ae78211042a574415783312c02087a199c3252b060682192c1a1074e0ddc2108325060633340838b2107b6075428f83332f6e333a192c42106ee06841fb810704f607344ba833d126a57346578ca10a321c841928cdf0df204249ec442186ee0684181897b27e90dde190960101490d1e0d983b903420e9c1bb834687ef0c0c0d0437794060294bab434787720e9cb4a421fad5204f44a341b3877206cc18581a083670ee40d9959d034106ce1dc81a1041e0c0c1858b9e83430e9c6338b0b0366308414281a11866087c0cd885b1412281c340845d1866319c49e8573276a0ba40d183471886236463096d72b190d1e62881a30a2e24f429a89a320fe17942d189e52779087e61084632ca6563428c8af3188506860d98c670342087c390862f0a3231449248c42843f3084585837710fa1f5c43c875518420a141a383012b1a0c346068aef0d7106866338b0b03663084142893d084a216c38e887d0fae087c0c781a1034e0d1c180958d061a3694606421f8366109423d86b3099a14d4a2a946500b106ce63381b30346087c4ef871d10e6210cae687f52f6e2ac210fc19b0a3e1c8443c887b0eaa20f41fb84210e224e34193857b043e173422e818f28a910865c480912b9a31821fbc6f70aea436c5c48091242a31820d9cc671866068c0d9819b0a3e1c8443c887b0eaa20f438880648367319c1fb81a3016a073449e83c50ade14d4628847525be145c631833318c2492c28991610c6e06ca1fbc3f703450c9643d883d10f21d5419243f7988630cc6338b0b0a3a319c390887b107a21e43aa893d0e22528403286810472216c93393f517110e9e1d383f709d630821fbc33d2b1a4d4ca9743a7860e13ac1fb8a8f074e192429d9131084226c41818c8f087a14c431b43a7874e347c275d1310a66133a1d3c6f3074e193c29991311a06348408689f119ed0e9e1d384cf864e0b9c32484aa874f0c0c1d38c8e89571c1c3a28a29294a417a1fbc53922620fdcac686f315d90fde29c91310de60c1c1858aed17610ee66348d290606083c66a4335a3561bdc7bb42279e76148c1139024863f08246fc43058ca6186c1f542759a0e343c8a88d0884af310c119d535060e083c681420788965c4a0fdc57326d63ca2052c321149208644f38f9301120bec0c396b4810f086489640718346143c0fd820f153101be2bc86712b9a4df446582990d9101b60748b13106e4b42034c0a5061201bc03488730e3a1bf418f86ff0e424654036891911fe081c483851f112d01b6037806910e61c7437f806d26a601c44b98303126d01c6036806f00d221cc38e86fd063e1c8410384eb03361464038406d80de01a4439806d014901c6579893280db465430c4069899e2bcc034406b8ce20fdc1dc866280d3162c0358233104a0294036825700d2021c275827480db01c403688252536272c495830300fe25aa13ac335014908ce0528305014a0c2447b88e900e201b4412855480d701ac267807100da20942c5929b080a09d4037816513ea01fc1194275880a02941838825014a01a44a484ab060209d448e4305861223ea035c7fb00d62094052830112de0c14052830900fe23ea2c5c0a5060e)) (q (ReplayFast.packedGroup 6 0x569c36f829b00d24d1448740698de61bd414c81e100d20e846e9406985321bd40f08dd305321bd437b8365078a01a415d956e80d30a6437a803b0776147437a829907ea101414986b300d10f1614c86f500760fd4202829307761acc37b8bcf0a3a01a66ea8ddb00b64ca41a486cb0d8a37446ee8de51bd60334788825900d10eee99886df0e52572a1c6c2132ec6482a190c0312a16029a036c51b0afe01b217ac089011e2504157832f25ee56a409e863a80df086403742f1892a15fca1d91ac85a317e42fd95a8856b005c38c935325ca0162124d10d1222516210fc07700f2498a10ac2b52c7103a60398089011e0b4409e8139049101ae03f82f080cb087c032806b25ca23543268017074501ae03292e50641019600b871900ca4d4c02c95cf043624e49a995d1055e0cc400b87190e221bd42fa82f500d60594222932f06da1232035c66f0bea1bd4ae7821d2ba204f415796a91c2e1c442bc838d1d8601ac060808b2c32369a032c0652b9a005ca6680650e32005c1dd84fb09ee087c0cd85190ce207ec4398017012a03a48ea821514360f121ddc065043e005c33883bb039a0c0c083851903f621e43aa930f09ee5254a7f91de877707ec4398843096a4c3c27b8609012a557a032c017044e0eec00b821f096a146438881fb10f620f443c8755002e0194a4a43bb802e53321d1c313261e5334367822788c20c1cad1421f844e087c2b9936a843f4d4c84f800f043e2f1a113c227001e07ec439882506422254198954f2ba215ec09883a307760f442a29123092a35821e8c321112a0cc4ae8954f0af6003c0fd8873104a04c41d183bb044e57821ddc7110e861a0409881fb10f21d544398825001e005c18486b92a0a1514b2543a38e620684ad685448643005c27b4227918a089c117ce1711e1089e567909f0e2249ac2b9800f1c9a276406083bb25ca4ccc06a85ac8447137487e417ba3fa08fa05bc17b0e1a1a8c3a1834b034a1c3435187430642393c05b8e871f79081679d822704463d120bdc4eb02f6027c329417b834a52840cf96ca802f0e8c1028017158e4fd2090cc9d060630ba00bd4a1064e47cc10283a3158e1aac00b97b1149d005e1d182052f6e005c0b2938d064e1c44326817b0e324fb484b917b2bd20d5c910822f2476141c18289350a79005e9c683270e2208141d186f502f60f4400b864527da425ca0580af06ae5044a12822f024228746b84017802e08121d1c2052b9a083c2ea886502f61c4410286f502ca0e8c73a96310b6d0e8e10291f3041e05940bd83a3075117560bd820502ca083c6b785b7a28e500a2d6c15f2742058a2d1cda301d2025a2d0d5ed0e89162e6528303186d1126a4e80b4873b4604b3e4347868e3a620bdc56d271a16bc2d6839d02f619cc9a384492d6a3a4c3a1417ba71a05ecba283f4873b4e340bd9745073a19cc1fa439da71a0694ba2817b073a0d5c39f856d0b52003c9f286df0cc61eccb6f83f4873b0a541fa417b8ada16bc2d685a9001e05ec1fd867123d61aac1ce93170182578c04586568aeb069405493750ce63a6404483b5027d147e9b3946e82370c0c08d44b5aa46066a24dc7110935120e9ec81090029111eae6816503b61c8443c887b0eaa20f463e8c3928d64bc43ff8273031e15ec09f41b5836a4ea221ac3f11a2e0c1c62b43f198ae0c0c1078cc287bf0c1c13ac4471a160f7c67983291a1a07ec43c87552cca039c6848275012e2b443408c1d0606263c645427584ea34042238d0b065234340fd88790eaa59940738d09134e0fc4687948126a612d477a878e87e33074b3283f11a0601fcb9f43f1865234340fd88712172577c1f894cc84eb30742238d0b065234340fd88790eaa268418194cd112a343c1f8930b0d6e42eca5a824f019e10dc0bc827487e359940738bd91a110f7e1ef95cd1a0d0f7e60e83291a1a07ec43988432cca0c0c645809507be0de430781cd16dd0f7e2238d0b065234340fd88790eaa59940738d09279e11745ec86b68653039c3248d0881cf5574073851f1a0d0c5e18692b684eb120c18b40e781ce343c60e830b175a4d4cb9f40e7888e342c302861f0e620ca40738275165d0ca62238d0b0e021a0c98f8fa7165d039e2238d0b0d06039c19486b681cf111c685868301ce1ae4194c85f10863074aa88b2e81cf10dc0bc89a1049e033c1ef87d107e20c5a008c6830e6217a419480e729f20044aba90bb10f24afc42687550f46512caed8435019e13f22b3c57f2ec1111e59785671a0e15d42234567aaba147e48694cc888f557428f8d090b16343437985e90ace025c60e8609108242e41818c8b055e4b944a094451a1e0c34380946f088e340a2c5c51f2aea34222b3c567165d15d60ea8c1c8acf159c686864d1a0e147c684977d1839159eaae86791051147e60e97411496556a270c3390242283a24dc33927ce5532246d147252612ba230d751180d1116351866f0be60abc198846125f107ee222871d0dfe07ec19486fd18ae5edc1e24445865207ec38e86ff06161234bdb830706061112246c30b065207ec38e86fd0dfe2f749a9849a888b2ebc9a98c8c878b307cb09830126a6302a194c721232a07ec6b2919503f61c848ff81fb232a1c7437f8c5d061620ec5f041fb8e3a1bf48ca81fb15e60ca41e2934103f60ca496e83c515e6) (q (ReplayFast.packedGroup 6 0x15c6e684370b8601a46e580ef2e16596c6ef82251b9101a610484b709aa377c1e48de080af379c6f286f71bd2551c2e18096807304240828554806f004c6ec80370e52004c37a812503c23a040d7824300720d4c034861f01fa015c6f28dd50d6a07c46f587a90c621fbc0504039806e01a407e805700261bd439481d103c2090c0b88de51baa375c12680cf0dea0784110861f2b4e0cf49d487a90f461fbc3e0828d0d6a37ac31880a0806f004c6ec805703a646fc01c81bb2516015401b86f503c2088403486f31bca37246ef8081081a1d94235880d1bc221bc3188dea83a7004c6ec812581fa07441a980690c3e015c00987291ba637946ea86b52fde37ac3d481250c621fbc12380a19bc2520c05097d483a305c435e8dd2824b01a409280fd00260d4c6ec861f0d6a374c06786f50de61bdc1d0806506ca42eca5a843702f2144c6ea412580ae379207ec6f50de6194c0b880570dea1bcc31a80fd03c237946e986331bd61ad427d835303ae07445fb40fd844205c430f805700261b7c37987291bca18cc6f586b509f6074c07e8125048d074e6f286b504a237840678ddf01421fb43a88307051905c60098dd8824b013c33140fd80aa1ec206fc20f00b1015e1f186f30dea015c30f865280af0f3c6f083d91bbe015c6e98de70026376406f86f50dbe1b7437980fd1baa52b413881250402518a092c3af2906264c2ce8de31bd212240c68ec681fb037c1638dda81bf0f8c02b8dd3079e01a430f80130dba1b846f38dd91bba37841ec805d1bbe0d7406f82011baa18cc3a18deb08860eb43f480fd1bd213fc0bc8733003217042c840df87b2377c03483cf1bc2004c6ec8de70c3e015c22e86f50dbe1b7437b8353024a19046ea80df2fde1ea43f7899329060ebc6f48de309b613642ce80791b9a11ec24485d903160d5c6e886ad220a42cc1a041259bc20f646ef835d00ba377430f86dd0dc218cc3a18deb08860eb43f480fd1bd213fc39984d516cd03f60098dd90896049407e93bb1ba237240c081fd13b9049622580570e561ca40b581711ba2373c07090d10bb2156c247835b02a610b206fcddf1bc2374c3d38dd480d31bd4379865280af0f3c37a8de107c652746f380571b9a01a46e5820909a61354a2e8de880d31bd437b843280af1bd437b84db041210cc6e540139546004a021ce37058e38c200cc6f50de61bdc1e3928d0b3a07546b48d968027010c00980572b4d004e00986f30dee0d3c00c405780261cac37986f70e5247dc1f083e907ae0f9c8d191fd02c210bc9f58e0100ae01a41a78a3d1c6101a637982e92bca59fc4f68e3080af1bd4379872900e200ec05a829900ae0912021c72b0dee010c033d1fd2485010e0338dd30de6019c6ed82e900261bdc034804301be04940e985d281bf1bcc6ed82e90dea010c1d0823701be08b211bc6f30dea0a6432986e323e652841a38633093508b637a86f307420a641748125045a194c147829500ce09cc39586df0dc61bdc39486e103a6313461e959910be51ac35c8b950952066c340931b0cc65bcc23c815f06421a420e9c6f303aa2bf2092c6f50de631e4181820f19c9010e00980670de6376c174806906921bd437b8065016a010c11b80df024a074c1b242378de61bdc28584cd0fb9074e37d86f50dee2c3c5b58b52824b1bd437b806506ca1bec09282bb0616466418195c313a62dfa092c1fb10e2206443988251022004c39586dd0dc61bdc39486e116122c1c57384930122534cb79824b0af6138c8388115046e2c2a021c6f300ce376c0fd8871103221cc412881105d202d437b8065002601a41a4833d0e561bd436e86e30e521b84092920301be0d9437d825903a6010c513849323ce066ca6996f3049615ec2719071022a08dc5c442598df607ec438881910e62094408833d00261cac37a86dd0dc61bdc39486e118aa311c24991e70336534cb79824b0af6138c838811518c208de172826108f104960fd887310221bdc37a81d503a2357c06f82bb0212447c1818be513a60a6a06fcf8f1bcd01a637a86f30dee01c40d18529007602d40ea8f8f1abe379a033c72b0dee12cc6d34019835228f4272401380d20efc03380df0dba0d3409280690dbe1b84a9c950104ca1db400980db21be006497e401381be1b7c034953904ca0d34091812509a61cac37b8de70412372cb85936b00260faa033c2370dc6037c36e806705ba0d3c1a680690c3e134c27784ed07d237a46ea8dd11bc23774220805b04b20f8c1d88de50fde148a033c34d046e134c1a48ddb01b6019c1f4831e869b037c11b80690dba1b8c17083492f8d037e11b80690dc61b84319863501be3c4c1a683e91bb60d2403486e11e260fa430f8dcd1ba237ac6f08ddd02d209741ee83e31bbe3794066853081bf0b5411b82cd06aa037c03486351c5a18cc71a8e29024a098419e861f09a6191cb6c82a10fd61f3c8e585971c650d361a7834d227d0d8e37a86f303c20d8a14ec067063d0a6e37a8ba3164a07446084237846e456472d42378dba1b8c379823704c60984b7a4237846e0a64baf829d25fa569a11bd48d2b4d004e36f86dd0026214a034c6f50de601a4329422d8de608b427d406980d2036c14c84d30e561b7437986f70dc21b2c1f083e907ae1414033831f22ae0ba4b45834f046d0a4e1d08df480d3) (ReplayFast.packedGroup 6 0x3cb62847d1da60e541c286cd006a1164907804f0cbe13140e5400f80260d5c004800d09da062c01b80fd00d21cac37a86df0dee4d14777920f0b76100400781192e3e0fac24589c30426140208cc0130e52091c120821313b9003e05086f50de61bdc0f083f5074207440388f9f1c39002601b86dd001e2aa4371800f006e0024243800d01421b749f39766801f003401b80090916112c36f818d13de1402004c0fd001a00dc009872b0e521b8436680090aca003c39f818d2c35003e007801306ae569a007c72b0dc203f40048565001a00dc00987290d9a116405080690dea1bcc37b818121ca48442eb86a10e7e0fac4ee92cf0856579c0a240098de61bdc08c8009001e1e0c557400980f200dc00987290d9a03f4006872b0cbe1e74004818d137e0cecb6f8013006e1ca436686810dea078400c400981fa0464370812524560022092c00d006e004c39480a10dba1b8c9f385bc801301a40508119001a1bd437986f70b36002409285d703560fac0a2d2052c2d0496050803700261cac36e86e306ae0dc416e4009801a04642cd803700261ca400486cc823301e4006803700261ca436686dd01421b8c08296ab2c36062c4df82e4820b00dc009933281fb003401b80130e52061c07e855b0232003407e8075006e04142458487040e2b3ca16410581fa0414027800d00d200dc00983eb0a5e4ccca164105801a03f42ad8451006e004c39586f50e5204940828247076a36bca4e840314425a32092c00d01fa156c0c3803700261ca408cc7b303ea0f2a082c00d01fa01d401b86df020a50b4243923f1d5d041600680fd0ab61b7403486e1020a14140a2818700ea00dc00996a708ed041600680fd0ab60fb42bd86f30dee142c297942d0e6201940d0810517aa0d1489441058dee14bc07e83ed001a15ec098855b006e50b439881a10a8e209c41f86f300ca01c432388ab0a161bd4b419129021255cc63c40fd81fa00340c3807500d200dc359872b0dbe1ca46f08de308760d84331898b0186122c6f295b70812101c6e48ddf237e05241ee85e5029a0d6a07ec6df0e5219a200cc00d0af6004c3948018814300dc36f87290142191c99e40a181421b0c01b40a1801a15ec01b80130e521b3432388690d024cc400cc2411ba61bd437986f7003101a6006857b006e004c37a86f30dee1ca432383cf0d9a1a0403488692662374c12080198742019400c406987a6379c1e78de500261cac37186f30dee03f46e885e50b9201a41ab90b306da51ca034c3d31bce0f3c6f280fd1ba2172439585e5002637646ea824d00b601a401b87290d9a0f246ef800d0e7e063405094931b9a441c09681690d82378c9d5865f1b9e1e74076833b067a046207ec0fd2b4e0d2c6ed40a1806e004c39483cf0d9a191c050800c81fb00340c0803700261ca41e786cd0c8e1b7437182e5014313e4171859281031cfc1388234803352d41b2400d801a00dc36e86e1010202846f385030031028600680370de61bdc7848081001a0f34a334081801a02041f18de68103004c6ec80370de61bdc394801909a608246e580ef2cb646ac6e482471ba608ac243908a80331bcc37b84870f0500366ed8081003237340068de709de378402e8de51bd210dc03484d301fa377c99387e905920b340508ddc81fb00341ee8de68143004c0bc84fd07e6093c7104081806e004c00c800d0d661bcc37b8dd91bca37a46e68de700d210dc1e98de100ba14f49f58ddb0b82373c164846d02e63774401824f07ed006608a86dd0dc21424006803700261ca436686f50032073499d81e1010237a4050869700261ca436686990dbe48fc36e86e30de61b8477b8d87204e4a3c4c5865f2da1028634086f50dc61bdc03280a118aa36641819149062e3302050d5750d2a10d2040c013006e1ca436686f5003236bc02b80a11bd1015e22b92308033003401b80130e521b3434086f50de61bdc00c805703a218cc998979d048202041d0806506ca1d64050c4df1bc1020670f84df1c31015e00986f30dee191c02b808116b222ac2f48f1716924ccc37986471156004c37a87290d9a1cac5be80a11c86387c1ee83a12426197c12040a18e0a1bdc3798b5909262c5400987290d9a1a0426f8587234a2db415482d91655020600987290d9a1a0432380570dee01946e2871b10f221340408b5516b617a43ac84df0c4d020637b80650c8e371402b95c50dee019400987290d9a1a043798081012257c431c8b452bb22d2a040c72b0de61f542f081a907a60ba4ad840578dea1bcc37b8b7716a62c3c6c9871b10e647c42944019806e191c379800d00261bd437b801916c22d945848b4d00ca371446d8b41061618e4578401980261ca40e893310482374c37a83ee801b00dc00987290d9a1cac36e86f30dee1b8428585dd00ae045428187dd0c8e4a3400c80811c2a387c70981d102ee135c99882c72f3a28fc70d8437019e003470c40818a161b743708057022a140c37b80370026191c37a87290d9a07846d791ed07d6173cb8f8095098901a6009808080af004c03480570103033c6ec40698e56142c2ee803700261ca436686f51c0a39040348dfb0412134c26a8e3b0c8e115c1e18db51b5e386a034c0ef0dee5c2c009872b0dea1bcc37b87292356596c7178e1b2d16091c17480b50741015e28586f71bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x414599800f0a7644c404c86491a4606843288d25180250345d84119820a02640078119151e0664274850e823306843988099029255040b881190b02347a0b8c099001e34442748cbc8293068404c800f029234443288d850c922d748a883f08293068404c800f023219446928b3322a2050e3248d228233068400784e90ca2529c324825702322fc4189411982320c0c632868318c504666688683199d041604c800f1a42318418184e919990266183809918c203f6327800e8133003c18380990ca2319204cc307161624f419983b9013259d442f885d108642e41808c0d2b160286339821912820bd46be824481330c1c007833307721a0c3248c6280730bd45b7403780125b22007c1a1001200e40508037001e19b4b63864d01320244b2f4099801e599a01cc009007242fc01b406f98422504a8f4039801200e405081fb006e003c07e9475013226c46908c8f04ea347c03786cf0321026601b80fd007202649b0806f001e078a080c30d2e2d026607e8039014207ec43980990202303465088e3195d040601b93610cf202840fd887121721bec10c82f51282091418681cd028503f6181800f2a2d00de0078037007206ca04cc30718c100e601c890d0132003ca8e409986020c1c6064039801e599c184800f2ce100de007860500b200dc0e680a1001e46d401c8af300ca02641dc40a787820e7a04cc0a1002207340fd88790eaa21cc007809903aa308463184a906020864606409996162d0c4718b4e80730d4c0ea8c64806f181405081fb10f21d543d688731086003c02c8673006e00e46108c631616319438a85fb050a59d435d82030d02183c22e81eb0cc619041bc93cf0a0d00e6007860500b219cc05081fb10e242e443988432a3e182415a82191282131c1dc4037aaea0282007c0a1002e0ee401b800f00220c940049421006e003c2f480a1002e0ee437d897f0169003e0048039001e026410780a70af24acc10840a7814200dc10781fb10e6181405a8415039a49e455e83032a110266004800f014200dc63290dd1886026446c89f1186500e6004800f014200dc30283f50af24accaf0400f801e083c082400f81fa00e400480a1006e181410783f50ce25b1c0489737001d00e61078039127a0c0c4bd4039841e00e400487150ce65b242fd8af30012028401b823903f621e43aa8605002e0ee419e8c430d9e14648f391df186631441bc8579012a54b4818971d0922020c05340398012028401b81fb10e6210c00b83b90df6075489a87b906064c4436a85ed0bd625d433996c9020e00e411988e32a5a328201cc03f06f2040cbbb80150852101401c40fd98c60c0c1078cce806f046401b820f181900de18580fd014209ec08091470232005c1dc86fb173e19345f4871d10f21d5401b95db029100de4618be30cde2b1c22e846317820e4c9149139008600da0a4c64517cd046608c80fc828b451c092c5f50cde077c326931507ca215a08cc3032eb2040608080a12b9a005c1dc890d1186465443c875502320c0c650810715a21a0c3228cce823321e43aa95cd0772066c61984632bb61914631410596160c0c59041018c9a3194486821081fb03f41078ccc81fb0c0c63040cf81960f6a050cc670606334c107950c8103143444d40698bea19bc91d81df06ce0ff400f83a90135013e157832f05ee0be410d81390181010e23793ac806f0c745ff40198d021a0c1bb40138012430a007cb8901223182006c0cf03261742004c00f00261ca439580090dee163400686cd23fa006401b850b0dea1b7c36e86f30dc20f5c32985050c822aecb2884e71c02091c104803b0a2e0e8200cc0090dbe003c1eb86dd0de61bd4009872907ce1b3432986412ca2006439591fd085e091c02c83f5059a0d8a01bc00f00261ca401b9391001100de01b800f00121bd436f86dd0de60fa41eb86530c820b347184037801e002400987292722003c0278e450026389c1288e0700121bd436f86dd0de60f5c1f083e71c7a38e471f80cf0ca6187c320853102ea010a01ac80d0849003e00486f50e52003c02381e1251606ecafd400f80120fa401a80370412134c081800f0de61bdc3c180090de647f4bba82e8806f00dc00480130dea1bcc3948e1d0742019e8fe8246806b002439586f70b1a1ca40098035048e00dc37a86f3052500de0078009006e0364009872b0dea1bcc394849923fa0404174946d07e9013e1f48008806f1bdc004872b00cd00d68fe800880330f84004400f801e002436e86f30dee1b841eb83e91c621e0c2698505063e03bc9f1400f801a38bc34080090e561bcc1eb83e907c238b42f28e310bba38ac2bd800f00e24b848fe8df2801f002406c8e310dba1bdc3708065296a3594559829d239100361f3800980261ca401b80690012003c00684870a5e1b341f58271259e3aba006c00f001201a401b80130dba1ca4370800d0d9a0f8c28282c91bb50036006800f031a03f401b872b0d021164040873f0d86483c32f879d2e6a376c007801306960b24072804f0012134c07e80690dea1bdc6f08dcd1bca377c6e780191ba20d0ca4e91ab1375003e0078009006e49f43618104801f003c01a86e300120284379836c806b00dc24391f90011003e01b800901fa01a436f86dd01420034009872b0dea1b8c379872905ca5bd40c584ed0246) (ReplayFast.packedGroup 6 0x77408085c12b9a09542948a370e4221e443d8755107a0c0c4698b1b0c9a0d4c568946b06160c1c1288439001907760ee8ad9045219341a996d3002e2c5c8ca88790eaa040458284632bb61914593422980222c3a0eec011161e019408085c128a62c5c897887b107a57340b28b0504520d4c23187ff15d2440c2bd81db03ba0c64007422980ca2c5c08085c128a644bc43890b900df5b4c0378ae883e7245c00741219bda4892080c01102022c3c461819a820300441858303024204045748037020d04865b8803715ed0406185890d11862bd2050cad916a5024624f84a10dd619cc1cd842880f719cc120841704890046048867324e6019404881fb10e6210c050807b002219cc22781011aee23640e6803900290406080807b024207cc16c822683e7024433981fb10e62094157894104324bdc186813121761a0433383ed253601fc00741218142019404886730202004403d81fb10e6209416c8cab055e4bdc098807f034e590c0074101812200dc03d82d90022083c0328101195604840e686fb1946120c603412185b202d2080c20f012219cc3678199020d004603d809105d60044367803706250046048867302020cf40508065089e0bac03d81fb05b2181438c8121060613ec01b8011062630e48f385fb18620a2400780b51b5e15b40d58d89011e37b49f4838d1299048603282d9060630fa01ac03508d1040603d810111b25242080c2d92ea501ee03d82d90142351409080651a9200446a18091128204044c7407b814201ec157809115c201940fd8873104a210c339820f25ee00e403f8131034e073400783ed1d4e182203dc229014207ec43890b910f21d5443987fb00ca024411094f5006e025c2318ad128d61a04128807b189e24bc60486fb0d1219cc94483ed254a103c208803d00fa1d6c1fb83150b0a511a03dc1fb10f21d5405094f50122533401b809715a251ac12882730d02118c19e822900ca21cc3fd884304420c0c65d86fb0ce64a241f692a5081e104403d803d00fa091c3df875f039a1ee43d185ed03e627ca114c229263232d2114c0a100ca53d400897088143024410882b505b207ec439884310e242e40488605074608a49b080a080cf43d4033422980ca0b8c1838275045233fa171c065173108a60fd887311c608a215ac2d9016a024401b82e3012e07ec174809110e242e410782b51d6601ba174c065041e5c22171c1cd05b207ec439979706fa210c1078647144a0b8a15ac2970cf207ec43890b9044a00dc00782b503350b8e653830318710b660e88090859f11ec2b883f923b908265f6820885774cec9d84217842e357215ac8b717090aa656c8064853b1ad48404091812218140a483f484f3089400741f383f621cc4218a2510f21d543d681f303ee09e406c86b885370c0c07542938abe003a085c8b5001d024604885730c0a1c64149409185360194ac3955d09ee0244ac781fb055e1b3c82e800f1b42042a14dc6050e32437402c4299a00e42b214ad47f2ad2083c69a429383fa0162117d3f1001d069e09e82190c460ecc33380c90bf64ae20a9c679044903a60748b6e823f56d476540d984a2096c1014063860e099200dc53b01b20f2486c80d9045e427c383829d2236047c87c8127004a006c01886110c56018c1d2411f852a0a7488d90d901b208bc1f0909f052600dc38385730552470c0d3829905ca3aac42a82b3056a047c0a9970b0536241215ad0d901b208bc8988265006e0c245264299a23659ac31982988553534c06c429da26200dc19884f6853701dc6b58900845f167c93282c906a1036689880372ed6036401b91310c9212e42d240d9806e03641f5822f0d563c52117d09f045e256214cd4a503f24e6a14ac03722622baa06cc29501b238945e3429587ce2f22149c0370c9e0782147ce59071d0a3623a87e684cb0a34328956d05260a34339940d1a260e44646821900fe0b4c60f828f1a2a3464ab6829319ea2cc4740826504e6217ca354293983e0c2c0e88bae851b0a3468d426590860994aa88434851b1c641478d15051a09d454681fb10e656640a48cf4851f307c1818c8d183e0c2c4868bae851b307c2bb830b046a2eba138c51b02124492132c2650c92346a132c303191a18141858baf149608643108673131e346468e93030d0242ec504830d04e65102004c0090739096600495d6833b00240ce425780122f5a125c0091fd5090e00493ee847300242604137801204da041c009010508de0049172846b00244c64233801219d2116c0092a0d08ae0048374844b00249f2402580120092108c00928e908260048fb0840f002485341fd80124aca0fac0091df507c600484f283c7002483a41df801253da0e9c009059d074600496cc8397002496041c780124a620e1c0092c8d06ce00492ea8357002473441a180125c0a0ccc0092d8d064e0049662832300240e1418b8012071a0c3c00906dd05de004918082eb0024875417380121bc20b8c5452ba617320a4c00913e1050e7f18fbf0a823f7a08cc0092239041608484bb27b103f6004872e813315ac007400d8ffe4bc4006816d07b501be00482970cf22e149f2800f8132003c08285332262050c0078099020a14cc89880fd1a422ccc0d086511a4a30045d886830e023e9c98f830d00dd0416007864f001e046429d91310132)) (q (ReplayFast.packedGroup 6 0xfc56385f503ce451c94991bd25f6237434088c306260164aec8ba880b307ec01f88c306262b6443c8755001a0164ba780ea80b359245688bbe802f005c01f84f715e6019201fc03f26a600fc032857703fa005c004871900b219bc2fa827b04aa506c31b403f8106230c0a48093001e00fc285808304f61c644868ac70c9a17d4337800900d2087410d9147252646f44ff80471cee4bd4783844d08ae0c12049c08304f62434050403f83f621cc408803f223e020c486866f041e49ccaae403f81260024041890d0c9a07ec43988110cde09ec2fa8011019e46b41f68379007e48ec97a894b1e0e46fc8de844d0862011c01193c68127040c049818f0146020c486827b024215dc04b942b0afe5a42051c093010619bc0a580fc8127028c0a4853f0126020c13d890d00d2087415286590aee0d5caae40a3810609ec48682150145033e081853f01062434326827b001207ec4398825253604c4107814900d2033c8df815a819f24340a491471cde4f0c51c40a3a2ca056a049c08304f62434563864d273e57d42fa866f2ec60304071828b25c6028400483811e0d020e004820f055e2b84051857303fa024c067807f043200e417a92f72b6a55dc09e8082819f1c64051857303fa037a049c719014615cc0fe820f0125028e05186730ce219b406740a3802200240fd8873104a028c10780112241028e57082af041e01fc10c803905ea4bdc00795b52a8a55dc098813d01060a4434c95a91252199c37583c107da4a6c2a38d790afe025a041c26725724744a748423245258ca037c06f17fa0a145db406f84fa09fc69c403599c64ebc6524009806a0024322806f0106033c3368740810700dc01a406f806a004c322801100120abc5cb403580120abc3228011172e074400482af0c8a00445cb86470ce6002415982b1055e1bbc0fd88730e2a19142fd8011062600d4037833d016a073404181e500aa0134bbb80a3060632944c28ce3196614640828cde814721ec41e8011188e31ec61b8c770a320a24978937b001d01be00482af0c8a01ba01ac009055e191405140098c8a002401a8647019f1c641fa8058806b191c56c80650ce2002406785fb0e2a05cc0fd8871217221e43aa8645001a004438c81dd059e03fc3408171006a50c207fc5fb2602521445184af01f603fc0d98248806b15ec0ee847b0ae217043228ad900ca00442fd821f0012033c38a817303f621e43aa800d02e242ec18680351b2a161c00783fb220e158c1ca8faf27d6532a01ad0bb02f210140fd88790eaa0044b12890917b61ae435b8589050e093c01a41dd8c8a2b6403280110012033c0fd8871217221e43aa85fb001a07746b3868102e250c4129962524b62fba0eecad900ca002406785fb0e2a05cc24881fb10e6209432280110e32003c4518d810a8615141f6813104d606ceaac805882e32fecb248dc2812b05ccad483b303c60dca004c0370ce6033c2fd871502e612440fd86450022002404a80651ad207740b881e303660c4a0f1c3b30432078a0d9c0cf0c8a00440d9858126f106ce0328645002247320b8c0090c8a07ec2fd871502e612440678673012a01940088d6903ba12b443d883d036615742a992f702e21a5418985cb08ba4abc9874171a5ee0c4c008867310f620f443890b90b9a063c0b894310d0255e47019112836721ec41e8871217200440d941dd90f620f443890b910e62094008800f1b02150c1f681b3a60a4a2434094311b6e05c66aa87ff1b8502562fd8715012205ca004c0cf0c8a2b6433985fb0e2a05cc24881fb10f620f44398825002201946b48579012a00240d9800f1b02168c873817083673a7c2fd82170411033e06781d10365070e2fd821f015602ec10992bc8367033c33885fb0c8a4d240d9871502e612440e1819900224dba0e1c6710bf6003c03281fb0c8a00445ab967a819f070c32280ce838707742fd81b32692070c38a81730bf619cc496864500ca1c64008800f092207ec439820b016a07341898b5715ca5c2463d810515b5082e2fd892d0c8a0e8a0eec0370bf606cc38a81730c8a17ec38c83f500b24c141c5837282371c6408d820a82030a6c67140cf80220fd489040a3802e01be008930e801b028c037800d2d2501be006801715d50036037890d0019028e037800d121a003405180cf1b42003a067c0a300de04042bf80cf15b219145aa864d29f20d4a067c10100de028c33d8519225e21cc43d8811104a20f417840a380de0594006810101460284326800f06a615fca7c86451621028e0378165001a0404050864d001e0d4c2bf864529f24e8a050c56d02820482037c01100de2de400b978c80df0034080801100de003c050857b0b024b6c5b040a180de003c050800d110a0c34a1e406f814244bc43d883d10e242e4439882510220034008806f168e238417581010afe440cbd288c1110a1ffc22f846502d609741a980a30f1a52bc86e8b5281430404008947680df0404008806f05522de4897887310f62044412883d0ce2033c00782f10141033e6d0800c80df040400885190141003600881dd0ab25734080800d03ba01bc28c93cc80df0034032810103ba033c1a9872110e242e4181806f1659033e032810103ba1c8443c887b0eaa20f418188d316362cb41858ad128d64bc43ff85830b0a1a2c18380ce801b) (q (ReplayFast.packedGroup 6 0x39433986b728d61a0413980c9125106ae0d381ab1d71094e13880708477024c2318068800f0d6407e80d50476001a128c13f0525082610e81d5006a0822127c00d027e132a124c14105f909160c0945e8487112ca2f42418a7e16fa11bc53f095d08a629f85ba844b14fc8a1400f8ac2003a10fc565001d085e1fd800e84270ffc00742118802003a0d9c5af001d06b62a6800e8357169c00741a78b56003a0cfc595001d05060a0800e82cb15b4007413f8ad2003a09ec4a5001d04ee74f82d08233063c2dc40b5893e02d201ccae10071010e338804281bb006c06e40ff9d3e0aaa075c01b0359038e00d903881b303ac10b40b5893a0da203fc2b3048500d601a84fb002e03aa01ac07f043a00d405a800f002e00dc0cd857f01c603fc2319761041619cc06f80d907da4a24340811910ba2b4208cc57f217259dc176873a81b303fc0cd800f15e603640d9926925622142071c0b5001e00d4009819b15b20364036c06d00e102d605a811901fd02d60a28405016a005c0f3856d01c61a04be195790ce6084c944840107fe04f4060819f0276380c7d78236827b0ffc01b856d2dbe50b42ba40e3806e066c2318405006a01fc10e8af301b206cc071810528fa04f42bd972b07da214440088670d6d04f63ff8837106a2044a7940e38a1a1f4a05ac0ff00fe087401a820b006e066c2318f0115e606ca03fc0172b9a03fc01a807f01d6079c27d8037033619141058af301b251f401b819b08c62bcc05a89f90af65cac7868683006e066c2b68145026617d46c48401031e06ac74c801d027d02d60cd8105078e50d203fc0eb001e19f401a84fb00fe06640cd40a588c603fa043c3b3112217ec18694b3041501feae680ff00fe2bcc06c407f8afe021ca7283ed25ea1a0403f91a71119021e415888f00ff53b400cc6450415005e0a28219002e13ec07388911f260bec229865b02720a4405a80892685005e0a2807f001e19cc10c8221027a243410e8017067a00dcb5f80a50826066c0438035039a15fc10591510add005e3598673002e210c0b2821107da069c7f6401781c6005c9a98034802f217c3398219003259d400b416580fe003c42188250422059401a4211921a087431080e9142a082a0b2caf301b24a6ca728131033615cc97740b5a68a262a04fd0851f9a1504843406b8ca203ac035809f067a052a04fc651013e038c0b2830b01690596035816483fb3fd43929002834b569419441658ca203aa0a9c5a9001d03ae0f380d103b9039e86e80e70cf256ac01c40e78662074410c8211061a193406880a10e9e082c10e85e9039a03443808153060e03ac073837d0c1a210403f90b902ca1ce20a9c5e90366066c306884100fe42e4a37800e81cb0adc8f040a1806a0c1c05040d181a203941098153017a4d7414b83230b89054e9ae926e81cb07f49ae82970c9a482c8fa804d01ca054c20a40e5809a107ca4e847081a319e4326829703fa03442458089034a0392068c0d108e5007e181801e80130024a92421d80120a5200cc0090031086e004974280e30024038421780122392105c0091155082600483a083f7002418d41e7801232620f1c0091afd07760048b2883b7002469e41b380122a9a0bcc0092d8105c60048d5082cb0024693414b801256420a2c00912b904f60048956824b002451541218012148208dc0090a49045e0048cc6820b002462d41018012351a07fc009187903ae0048cfc81c7002461540df8012305a06cc0091899033e0048b72816b00245dd40a3801236ea050c0091a81024e0048dc6811f00246ad4083801233c2034c0091b7d01960048ca880b300246764049801232e201fc009132d00d60048c86803f0024595401780122c52008d437001d003624f800e801300443268011006a005c006801f189e00fc0fd8871217221e43aa800918923024ae68c2f18961a0ca7c96e32bb62b442bd827508ba40ac0cd4035806a007e579801e806b004401f83030a5600d400481fb10f21d54006803f002257341818c9d196a01249d78cb6809319340084035801a007c00b803f15e65c22006c0650092007c00881fb10e600fcae68165039a0194189851900b221ec41e88790eaa1eb440887fb03b617d42788221002e003401a806912be30fc568946b0ffe4bc4340843901b20a1c2bd816d25ea0c641fb83ed001e1d6c952947b28c101a600f801103f600fcae6816500ca0c4c02c81db0bea13c4339828929f2045c0074065806e007a02cc0111186004438c80490c9a13ea024c1fb10e6004401f95cd02ca07341898519020a046a01ac01f0022193446184b10bea19cc00b80091902461c0cd8289088e003a008c01f0ce6005c01f8049087e004414b8149044a02d422482d3082a3a040478051042648740d2819f24dd004601a803f00220402024c011007e4c3a01ac01f006e005c00481fb10f21d54359803f002201248e6805900ca0c0c6708035020d01960cd93af18e9016601f80110b1501260e8801f803e1934032401f807e00445cb8149007e005c13d8145007e005c004827b10ae17d400f8ac7080206ac0f4866f0e3201648de88dd287e46c446193970a7a488402483ea803f09ec00b866f007e007c112812480b3005c01f8059003e01942fa81e71e9e2b6409240598aee07f402c8065802200fc5cb4059802e) (ReplayFast.packedGroup 6 0x14e49f1412f82863fdc1f4909b025a04bc7d48f7501de587401693e2828700140a18007000a571c9f093f702fe192439e41438a7604fea0480048277001ca8a4119800e5ada08bc18b066a08fa080c13f046903fe003958681d3001c0f0836504620a7c81740df800e497a05bd581000f00141738006813b12540344007800e02dc04e40098d06002206cc57b0afe059408040d58e021c0c21a409d800a13a404e40a7826205048d991230b0e36f204ec005000e06a408280df014e0c0c00a810701aa33bca7a810913ae027206ac005000e06a406f8303020e063c898850b014e052406a8cbb193a04cc3418649196903560028149000e06a406f8303020e005408484190c92193c06a89d71956339c8cb8cea81ab327c66083a7163d027620c8cc480c30bcc3354007800a001c074888708320a0c0a4835506b2098c08280a7273e57d415092fd01aa057c0ad81652a16517c4b28daa800f03a40828061000e057a030c00509d602740028419050605941de913107c60f741e9822106aa42240ac8061000a106414183bd22620f741f4864f014e0cf406c8ed91d9e171c066922d086e025c6c5879b06fa536204ec00508320a0c0b283bd0e5a44c41ac83d307d203a4324835504c604140ad815704ce3c7c76c81251b562ae404e40e9800a13a40028419099e00141aa835904c610649f581850c92041413680e90542001438581050ce618fc13c81c7044903a6002913107d20f8c20c828301be4b2c1818277020d037e0028149014e037c61780ff03460a0c0cd80e9187e2fc4324865118721a0c61d40df800a037c26780050286046409d864f0c92045c6404143800a03fc08c8283033604ec23191310a161604a1a87ff106e2044b3c864f0c9231d208cc0050506066c09d846301fe029c898850b0232313a09dc0a700ca04ec0828c4a827704ec0828c768277001407f849303460a0c0cd91310a16552c4078811103220dc0828c850e06160417384e30b9a04a44eb40d987d20f8c06c4119a86a19246244117800a0a0c0cd846301fe44c42859435232e31ea082c651000903fe0028651000a029c06f8c41029230c407f837d0c9e315207fc0050506066c06f8149186231642319131000a142c1ee83e3212903a6275800481bf106400240d9800a1c9476a40cf82a2066a053d4a700090236b00867301d208645b78f9328e20bec04681f50c2d027ea28938a813735d46ca8d3318ee44ac6e1409984ea09942868b3481130224b868ad28113161c0444093853e202c5b1809e811f14542888096811315fc55b40838a2a15f48074075800a44c414f8e59051e00ec750406d8c920012032c64f000901660a181190532414c2a08fc480930abc287403f80ea029a01ac7e92951007e50c8232800b001433980fe800b49cc0024019801a094200bc0bb2265002638191db269d001607f8009006a0744002400980b2002407f801706060224024400981fe005c00f809301fe00dc00b83030012041c041801902f2086c08b8a2324a220443408683106e082c33985cb2512117406780d8803303fc00b8093006e0c0c041803f020e002400c809b043a0e9c55e80651112023ca76820b038601b433f80988137005c01f8037020e024cae6806501b2191410586830e02026c882857b0afe00440b2813d1ae20844149401981fe005c04980370606020c08381cd0412573403280d90032026e3418701220a2b442bd857f10be059409e87fb05260fb4428837901350366083846300c90286bf080a08127024c06c40cf9626085a04cc1f3033e069c04c8d3f042e07cc9ff81aa814b0634114408f8af615fc0f940598292001602c82eb03ba023c00284d30276170406f805900d61e0c29e8303014a19cc13c92ed05da02dc8f9832721064cac8514005819e016408280590606037c388814502961d1419580b7000a3a64841414b8b66051406f85b11d3202dc84141058606041209dc57700b20bac11a81dc81bf016417581e6811f033c04780370335033e0678058811f0c0c02c4071842a254202cc059011e077402cc093007e079c9fa867300d2019493980490e22037c0358059020e01c4b16851b10225a8a09cd45f0b420ef2092c4350b0e1212080c141001d03fe04781dc81cb3b9c2a08eea81a3403480285411f8500b62bb8af301ca382c06895dd00a614b48988717093a00b408780e789ee0abc119402d805a073a072ce0b01a25774029852d22621c5c579849d26e60e1ca6983c9028e14141648a1109ed034657981dd15e6023a067c2eb03b903263888e4b02e502960cd80a509f5029e03c821e814302842ef40a388a62592050d48f04810256381916f29de4bb2049c017011f083c0a54017a6a600dc00b4089821201c2043c02f014d005e00b806982ca08d200bc269011e033c0a4890d00d204c4044808f0412005c051821d15e605c404b87530c1e222442088232c86021a047c08f041e01a40448017046a076c183857708c6094c13a408f95e60224098806902920abc2bf8101262620ac44781fb0e2a17ec04a408981ce2502034c08900d2086417d813b014102260a48069121a04e40a082190bf619cc07f95a90cd202244b28daf16dd01a603480d1014101a6486821d0292023c339820b0bd201a409280930476032442f88430c0e49cc0f140c98432)))) (q (q (ReplayFast.packedGroup 6 0x7f6003963481cf001c073400583fa0012197c0071d95006e00d8004832f065c002411f800e047a03dc00700f50aee00382ba80df001c037432b800e423a194c4e10009089e0038226864f192c00242cb85960012192c4ab00090c8e00383408643001c5b1431f800e4cfa18ec0072b8d0c6e2cc800481bb001c06e80048633001cbf3410d821a001218bc0071d5908c60038230862b001c1c7418383060012075c005000e03aa186c00716e90c16003907285fb001cb2742fb800e539a17cc00712ed0bde00394ea85eb001c8e842f3800e5372178c0071cdd0bb673d800485d3001c72d42e7800e5062171c0071dfd0b6600394cc85a7001cb7842d1800e5b4a167c0072ab90ade0039438856b001c98742b3800e5252155c00709ed0aa60038ede854b001ca4342a3800e4c22150c00717710a7e003936c81c7038c002429b800e5bea14cc007235d0a5e84a8004852b001ca464293800e326a148c0070bb50a3e00392b88517001ca634289800e4fda143c00727c10a0e00394e884f7001c8114021800e008213cc0072e6909d600393c284e75c140024271800e5be2135d66b000909a6b0a800484cf001cafe4265800e57ca12fc0072b110976ab2800484ab56bc0024253800e495a128c53b000908ee3918004845b1c2c00242298a72001210ec00719fd086e0038c88842f001c59b4215800e235a108c00704c9083e0038274841b001c60d420b800e33ea104c00719f107ee0038d3283eb001c69541f3800e0a8a0f3c0071511078e0038a9283bb001c54b41db800e2a420ecc0071535073e0038c268393001c61441c3800e2c0a0dec007184906e60038c2c836b001c54a41ab800e34c20d4c0071a71069e003829e834b001c59a419f800e2ce20c6c7250009062e0038b80830b001c5da417b800e291a0b6c0071a6d05a60038d2e825f001c58c40db800e324a065c007192d02360038c948097001403297a71d523b14328864902625e9c99891f4808f0c1c04a4035800a012c385950b2cb6392c9ce400f800a1c8ca19864f03be06f40c2400b9cca0014007800b0c9e5812007c005008e3e040078f6f0016062c327804907aa1c8c0ba81b903763d9c7b5805b1cca0f5c1f091fb01b63dfc7be8f571f0a264c065816d088200d2023ce65000a002c327804703ca0f5c7bf843b025e45e40078f6f001659447b3824d011904be0078f6f001659447b3824d009247ec7ab80cb07ae3dfc02e842102d205ac7a882c91ef5036e2ab8673046a107c239408d835e062c11081bb041a3daa007c00b23ee3992005c007000a19447b1800b1ede003c0468005000e3dbc06d818b0c921944097817b03aa313c6408c850bd21aec42f88430fc6097c61f417b800e0014328864925723e1c06d818b0c9e37043398ac11ece189473283d71efd036e00280070ca2474472d818b0442192439892b91f0e19cc5608f671cca0f5c06d8f7f13ee18940da8f6a801f002c0bd800f01bd05ee00380050ca23dbc046c197291a3992005ce65000a09cc0c58f630c9202347b392bf23fa0764005408da66205ea007c005000e19441a9812f001e062c32483071672354c186808d2da5062e00380050c9e194414f8f6f03c23d8c5758131800e2dd40ea8afb0a9d018e0038062825f001429c857709a20f847324129800e0f7c0074081800e0f7a007c00f033e00140d1800f025e146c094841d214606340c785d1106e2094299800704ca0c040404129800a04bc024800f02521c9409840818102302a0a0c007250104c600280070346146c2e087310ca204c4187819525ae402c41b93c3104a5bf404090b10b02302a098c005000e099461494350c92309a094c005000e04bc05286510c9e04a45818c29184a19246138683180220e45c081d1183504a600381a30a3617040ca900b29ce0cfc84640a58a660012040c2af05f204c4aca8140801f01241648007012a04bc0078081014a0504a6640a5800e04bc04a800f01020c340d18275032a147c0d24081800e170439881a301024f0c83980a50281020600280070346146c186808102520654132853302bf057c7db4129800a01243928178801f001c1868095025e17040d1841d031602940b281292df2003a094c00702ca1704377813d2c0e4ce2052c5c10e6215fc05281288317001c9e19271076d04a60038f851f7204a4806932d1dd502560d18005012a04bc18681a70206194403681a9224a062a0d4c00727e609d20d3c005000e0c3428d82750ca2312c58393dd034b01b46244095825e068c04a851b033f001400381a51282533204ac007000a068c081812f0316449413a81950602302415793d1012a051c620853320150636003800511363ff40ca853304c9062e0b2858d02ad061630d822d219e07820bccf8b201604ac0968f5682e33a5c8b68f5682bf04a47c1412f83360014097853b0c9215cc2ee857b000e5d8411a9308825f00140978651000a0c24a068b9082af00140ab8048825f0014003812f0ca230a2097c573025d055e3928ee8825f0014003853b0c921774a448c2680930014003812f009240cc32781a30a5207540e4404980da012499a80048093001432780050e16527409781a300923da20a8c005000e0acc017870b03fe0b84b91970482970594080965c828b001c575412f825e3b520a1c00501de) (q (ReplayFast.packedGroup 6 0xb8c7b64099820a026417893c91ef102667aa8ffb0132009a04dc00727d604fc11480bd0d06026c0cd81a3032a08445f8820e817b063c05b813b032a06e4302813f0a160c1c07f8211041e4444191822281370c0c0c7822d027e142c04d8107055e24c416a908906322074117409b8d060c1c1089251041d025e1ee813e80b7500429b4015811200547e9909105de41da007c60506564cda004c30703b1001e03282a9012e04fc1148105013615ec0a0803d001e0024003963d0d0622247fd881105ce016c55582bd1445016e9ea805a812f02c400785810549002604b8acb019e00246d940b1827e0fa476c4007800e2b5a04dc13f086a31d46d881ab1b822b5489582291ae5026605d80bd0d6102560d381e1117607f4812406f80de2be40cf809385020d4a047d72100ca527203ed72100ca36ba01dc52900760c54101405b832a083a028c19b0a36311a001c3070005012e2318c3e808f55e41184045864216040fe403d802e4a9a011c2e105b60abc14d4019a9460c24107400facde05b2005c00f0046037c01e825100da04141a985730bba15ecbb0819f0032002c0078023008e037a01ec019001e008c06f81290016025418381a5007a0264a628210807b04140368353033e159cbb0813d01b20b42011c0230032003c00d803d014a3ba40258307041e01140d2404b814a3ba400d8b070336011628d8528807b003c01c4023801e0064005804904764f8c0778093004600e607182d0806b0c1c09740238092002c8b680ad0032003ca8583d721ea468c8fe93e301e2041411d80ef0126068407a80451c4a392c05585292336037c094803500da008c0e986b1037e3e8478d8fb51f2e3eec2538f90806b037c285825125960044892829e80470f5c9a580ab009201b40e983e105ca11fc12981990cc24b2c01e4019801e002c016822915b215dc00c91a322da466c8fe85290bca02b401a8039001a130c250945f12ca008c01ec03d025a40047ff84db1b522d0201ec29721523d3485890ad09be102c5a040398aee455400c40358092002c00c916d23fa030c05682290aee468c2f2800f0a523894016961d008a466c87a80651f6e3e847c58f1b021e3a7411d803300463ed401a875f0fd200e40e5811706563e4201cc02d001a130ca2f8fb313263ee201ad2091f2207840ef8221098601f401e8fb280470f5c00ccad90016006401c8e788033003c00580190136012200cc2291dd2006474b812d0a51006675a8019022a08a47748577005a01240a38275022209ec745823b020a3a74076816f120a0bec0d782e51d8a05fc12681ef0f421e943c490ef026a485ca2f8eea803308a4774802d003601b47a080df0af604141a99761086a136c028400f8016012c00784b104522b642bb80231dd200e473c80190b8201b47a085e5006a0146771845500a100d626d8121103e1dec9d981471d15006656c80391cf200d400c8e96807300b402480ef058a009c9f5945d047602f4745810b01ca08ac4b2401984523ba401684b1025a00e403681e900a2115422b8eeb0032097404440518aee00b41e192230942132201ccee9025a3b8c26d811b103e1dec08e40359d6a08a42bb802d00ca012413382750476041417d89051d8a01b410081931d5202d40ef4023801e2b640058065009208ec01181e10122077a011c04b0092002c11d800f005a587411485771c4a2414172916d23fa468c022919b004618dc8aa97711105008e13c8229163a3a72007c00b00ca012400791a321ea4f8c8fe8433047603bc92190bd0ae60414049808e801f008c025800b006a3ad4175806500923b141008ea900a24a446d7949d2676078400782a7035e06ec770814d1d7a467472b40358046002c0328105034e10cc01c40238096002c0588eb500ca0124219823b2a163aa4100810500da055c762831f05ea069c0e889e9006a006c20d8e97004607540cd81a30083065428d820e80473aa47708041020a069c110819705f2395c0f980c300fa1d7c3ef875b00920bd418f841b00da06341f583c300b619cc197865f1dce008c1af838280b7074402d80491dda4ef48be823504b60b240a78ee71cda4a5a01ac4331d52542c75a82011d8a069c0e889e91dc2010411082f505d20c7c0d890d305323bb476e803504b6395c06882fb1d2e03140b5807d0ebe1d6c3d1854b03ee1a14346811881a300dc0d340b18096002c032843323fa43d48b691a3045a4f8c07780f101e64d2c172827900d6006c0498247011f012487a8433234602c4068808f03f20cac098818d1fe107e6024818d2099034619083ef205902c618a803b2059024e05283d71cf9012e0058049009645b4055809327c608ecb2081a10bf607fa049c0490016012c8b691fd015a02ac8cd90f523460194bd3802d04522b642bb961d0bca08b416182c7020a01b499881ff03a6064c11f802f00660034b11945f044a2594aa6934b01a2493404980b1209e05c6195803a816300b4044832b17521ccc828404b80160124025809b847601b402482c3045200b4005809b016202fc0fc819307d6014c74e409b80920b1c16682c3266208a42bb802d001607fc0e980332c46003426180b50496501418d83c303d23bac05680bd04ea039404481712ee23a32025c04b00da0984b2081fe800f001c04d4099800e0262049c0070125) (ReplayFast.packedGroup 6 0x42f4141815503a2542c17a8965001600ea017c00f03a208d4a85806b00aa01942198159217a19cc116806d13d2019c293828307d650140aa84f90a6e3a3c005c02f020601ac0078065086608d40ac8527217a0a0c00581d1003600c4013819a806300c40ea82d08063019415a402f80d60aca013c463044d005600a820c801f01542bb822d001e003491b803f120a043c119400f800200b4017802700aa15dc00d822d001e0cc401884a109025dc40198057250600e411a805980ca078201cc05507ce00b400b801b00d62b6417e8039136614da02bc02d00aa097402b8577003601ac1f591fd01ba00f40328ad9046a028c0f08537007605c445d8083064202e201dc059062500cea2f8243063602b42c74031800208b4017802d001e0b0402a8577003605cc264923706d6180c018825d28be02cc7294031800215dc116802f005a003c16081730caa03f2017c0550aee00b400b80af120a0ca200bc001003601ac11682c704d64ef42f78191002e00c40179641001a003c054919b016a2b64247402f800208b416393bd0bde0644aa6801701c64324019802f003600ec11b81b3035a099201dc001045a0b1c9de85ef0322553400b80e32192006c2bb8270802f000416393bd0bde00acaa6826f2126054cb08802f250a0894016964103e2005c02d800506f200ea02dc0e101ae056a01dc00100b600b4163961100aa4ef42f7822d250a553400b8153005e0894b20804f005609bc8498065003606442488633038a0704019801d0af621a416681eb00d60e9493181d101160fb403a8543031e209c412883f0f5620dc189803b0aa201cc5fb8bfd0c162e42039c7090b99016e00082c7277a17bc94282d080ab0634000404f803601ac17d819705f2056a024c10905b1011602a822d02ea079430a8389158e0322021d1fd0e5a490a00bc00101ba47f4712822d002e0b1c375954d2192056cb20950b040d00f60358197052900c600082c72f3a4ef2014c06b032e0a0a011c01b00d608b406b804d091e074412c400f8036003a00bc001058e06749de4011860e085a007c1392a99001e0038afb15cd001e13e8092800b00040c683ea800304fc00080a500da0c9419885370046003c039800100da04fc0528325066e0ce41f4822900520304008800728020014b2d4011801e0004036813f014a0c9419b833907ba0fa40358127002e0d4c02180108053003c000806d027e0294192833706720fa40358029024e005c1a9808b002100a6011800f027e0fa40368229000e500400280850225008e007800100da04fc0528325066e0ce400d827513b9003e09f800107c601241ee806500d6003c03b80791e964cec18f82bb1caa081447c400f800201b409f80a5064a0cc4035800f056600460118011000201b409f80a5064a0cc4032822900360ad416c8227060204340834023800201b409f80a5064a0cc429b4011800201b4032813f0452029400d8211041e00440f181e703b6465c0da4011827e0294000806d064a0cc4113813f00020f8c024801b00d600440cd801588c60722008c13f0452083c052800100da0c9419880650a160c0c08480db097e0232007c00100da04fc0528325066e0ce41f183dd084e09a406086712271001e316826c800304fc1288000800b00bc11681c72e9601fa000c06d027e0294116813f000e18141148001000a003c6d7933b293a3da48d586ef055e072c02d400f800a04fc1f48e95027e001c04b8001000a0fa400781a30a520754751400f827e08a411683e300920fa413694011d9e3a8cb2081a1001e596c7c793fd1ca208e42068255044d0016116831d0002008c09f822904da07fc998802f00660ac416f8173060a08dc1244001845a04140008005063a0a249dc817d005e0094171861306a607fcb90400580024fac1168105027e001c302835307d2004409380af03120ba400282392e4200540ef815a800b004409380bb000a04fc11493eb07c600041168105000e4cbc09b81ff26620bfc019823702960c4c0eb86c6802b08b403e972105ba01347254011827e4fac1f48001045a04141a980f901f603bc0b9815b002e004478f826304e500469f5813f04520004082835307d203bc0ad8017015600a405f804f000a00440478e6305aa4cc4766801505163b642be80ce802f00bc08281ff05f2023a002c017027d000609f80050002005e1de8017238e503c1178150800304fc9f5800507c6000408280070c0a02c40928011024e052c174809500de41f2002c001020a04fc0a082f105224ee40be804900220b8c092829d213900069f5822d020a001c302813f013200140a0831d04ea0bc49dc817d13ba00bc0188011004a0f0c309815103fe26b45b78001012a0d942bf9098800b025c082813f0452001c302809b007a0a3c0028ff31fd23fe402280df04620a148888322808b011411a8165011215fc0674005820a026c01e80070206056c00291fd027e0f4c76883e3009208a405e816701aa030c2948277019d030e06691511f4e10dc2e394b3019e14d418881da8137001c081815b000a47f476d4005827e0f4c08282290a161a0434180bd000a026c31282e905ea4764000409b827e458c1f180488133041409f822901360264340868301863d54b208027028603bc06f80bb05d246ac0ff8d2c818704fc14893c902fa))) (q (ReplayFast.packedGroup 6 0x7c0e181cf002a062c03281bd1802002c0dc4015801601940828001037a083c00a837d03a2083200ac1bd039200540dc806d039e504c9ac92a8802b005403681ce802b070c00a801f820a072200ac6b30016007413f8285031619cc11a801f00ca005200fd1510332066c2bf8164803b321414281b8802f051400b81cd00460b4200bc14506a6007400580df00ca2c3c0008b0703860b440a48017160a0df4a45833f1b3a01b4588401d803a002c06f401d84420d4c032803700da0044183829f033e08542b7401780062f645884015961e0a140de400d8096066a002c001041e146c9a89125102a118c4238065013e0822000c0550aee001400b84d129a60e64265806d001a49cc16981630002005411e91e2802f00341168017098600141c38399021e221c00f4017800a0414036806500aa15dc00684c924e60444443800112a2005417b90fb03c20534abb401592a22c74006400580da01542bb822d005a005426484d10dde12848d18017000a092c13a83c2802f01542bb8015099213440068147002e00740158070802f01542bb801509a2038407584c9001a008422d400d80160194082806d15b2005c1148025002a4d7c01685770dde08b48b893df0496003422e8027056600a418b82931aa65d841878587042100a660c8c0b1826161cbb04027856a0a4c15b8227005e0aca012c017045a08a42bb8ad900da04140169009291e177ca698aad0aae45c437586ef001a119c12080a101760b942268026802f00a40328105002e0094088810f045a2b64036802d0526099c07382b5056e089c1598101005f017c031402980ca041400b822d004a0444087806d0336099c073801902010096036810500ca0034012819b00330a4c15a8019062d009616b8293056a0adc00cc2b305a215fc8a84017845215dc01684d1002a0f842da93eb02b9000e0018683020a0a82001c1050d06005c00181dc802f1a0400c8683002e305418081c8802f1a0c1838681002e0066abc867300aa2504a4b89e1065a08640118019037e3a04afd82f31cb1008e3398219023d000e3988002802f0c0c0654015802e04141278ad907320e1c1cb837900da0f2401182751a76005400582f0802b15dc26586e70dde1bac036801502fe05f401382e4802b15dc2658105005a093c13a824504ba0b4c7298ad9094601b40938287004a00541718287005a093c13a824504ba00a40238ec88053093c18e827513ba0b8c2bb84cb094600b4093824504ba01b40148e73006200bcabc806e805f1a0c017403181220c32017c577282621044118f49014e0582014c02d042210d4341830901222f7a00ac125002a00a42c3857f0d063632014c0df005236446cf8d99042215249ac9412805315f405b4025805a093c13a8245004a00a200ac0151a9500a612e80891de5008e00b857709961bac1278ad9005a01b400d905b0302155c12084590046009e998866a804b39ac73f812b1de1008e2bb801709961b9c56c801b005a093c82d81810482116405f80b30aae128ca2e86ef0dd60e641c382e50536018415380d2800310f400040198592000200bc4c300a6005c2bb8147043e0004109823b0aee00fc01681470216002c00c80872df9005e00084c300a600b411d83d90016043c00c80af0166005c13340198aee2414119401784823d0200ac57f1a99003e0d18913061605ea005c06d001e14dc007800b00aa006c00a831d04ea0bb44ee8f49002a03ac070801b01ba003c02a80230336005c00c851b05b1006600d819b00d63ba401382b2802f0054012806b00360bec06e801700aa074400c80591d550066011801b033601ac28d8018804b003c1684023801e012400a80dd001e002c02a8e6705b2003c00d851b05ad00560078015004a008c01882aa8047008c0174025802a002c01291fd02b651a401980288063015400583e12d2e010c01e91fd1f3601942394029801e006c03580290606041c0ca80ca8053015400583e12d2e0f9c007801b0606041c0ca80410436118c0af40258016006c169800f002e015472c8033009e056c01281b7005100be0078029860600d2012c001059255341628024802b0004005801b05a6005c02a819b005206540e180151cb20b2416280332a9a013c0ad81b7004b0134012812304ae17dc0f240158036066c0ca800b00aa01ac1f091fd07ce5a5c0ad9469008200cc00a815e8053003c03580310565008e00080230016005c02a8e59059200ccaa6804f1a5a009427c802f008a0faa012c00105925534116944328ba184c01240238002002c00b8055045a0f9c0148e591a5a0b24a21803304d655340ad80230dd613d401240318002002c00d82d300aa08b401883e71cb20b24a218033277a016cb5a40318002006c0cd800f0016005c02a822d00620f8472c82c5006605dc0278e9708c600e40e1820d1a5a07448f14039861200e40e8975a80735e0403283a50aee0572018c00100160154116803123fa39641f582c9058a061c9de85932a9900c600d819b00160154035815b28d200cc0bc80151cb20f5c018403380020b2c00782c927d603dc9db954c806301541f5803d0036066c0058179018e118c1428b04805f13d4a2c400f802e003a005c0170016003e19881832b9e19749de400b8556006c02a800f046a0594017814f00ca10cc0ac806b0a4e) (q (ReplayFast.packedGroup 4 0x1c0400187350c4e005400c8493143d005615684970db5004e003800d2aa2001c006800b002a144428d81d5157a0e9c2f488491096205c3e582bf060e1b6436982ad097a0dec1bf801904be05a4009821c802b075400a95508033222442780030e6a189c314844100ba07b414683aa802b212442588170f964f5a003c007001b041400b4007800e0034032806d18e900360328015001a066c0038309006e2e32006c065001a001c00a810518ee002c1738c7b00060c240998b8d03a230da006c00d0002001c03281a3006e0142006c007003e01945c64007801a001c07f8001003a006400680150036066c1848708803b0414003800d0c0a015400580e88033041400682a0800f041400682a1002a0064082800d000e0c240a48b83003a01b4151401da5524d643f1401980020b3c006c001001a041400c8c4b0566052461d837d00d200dc0cd857f003a00840368c7c80431c04b619412803b1a04001898f18f900660008019001a01a401b81d1033615fc036915117e900660068069006e066c2bf9151002a003408280191086217c2a4806d03a230e200cc7310c0a181c30785e7039a01ec034821900da0062006c00b00420414036801d190a3204a09884310be1aec33981d103320032010c0010016313c1be81d1187d007e184801580da) (ReplayFast.packedGroup 3 0x65000e0c1c0a4800500120004359820f0006001c036801704160e9c08481b48013000c082806d03510016001806d0355000e001800f00ca001408281fa800b003c03280030012001c006800b02da078c0e88001041e042401b8069000a07d2007c307000d00360018007002e0c9c0084009800e0c1c0328003000e0c2c0c240038002001c040800b001a001c00181090011003600380030212003c0038003001a075438082b9013a282a001c007001a004c00581d5157a17a4aa888411092212c40b87cb057e0c1c36c84bd06f60dfc0ec8889109e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36715 : (runProg 6 (evenMask 217) (s36715,get4 s36715 0) p36715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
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
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h4 h28 h30 h64 h76 h78 h84 h90 h91 h100 h116 h117 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s36715 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,Z7469,(R u1 Z3 1)⟩,⟨Z971,Z4643,Z971,Z971⟩,⟨(R u117 Z1914 117),Z5310,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6178,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z270,Z3868,(R Z7694 u28 28),Z270⟩,⟨Z1197,(R Z4821 u76 76),Z1197,Z1197⟩,⟨Z2070,(R Z5411 u90 90),Z2070,Z2070⟩,⟨Z2825,(R Z6764 u4 4),Z2825,Z2825⟩⟩,⟨⟨Z436,Z4220,Z436,Z436⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5074 u84 84) u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2237,Z5608,Z2237,Z2237⟩,⟨(R u57 Z3029 57),Z6890,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4395,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1734 u36 36),(R Z5195 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2407,Z5790,Z2407,Z2407⟩,⟨Z3427,Z7158,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3727,Z7503,(R u65 Z24 65)⟩,⟨Z1076,Z4702,Z1076,Z1076⟩,⟨Z1960,(R Z5344 u90 90),Z1960,Z1960⟩,⟨Z2625,Z6406,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z316 7),(R Z3993 u76 76),Z7779,(R u7 Z316 7)⟩,⟨(R Z1231 u84 84),(R Z4854 u76 76),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2117 121),Z5534,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2860,(R Z6795 u4 4),Z2860,Z2860⟩⟩,⟨⟨(R u91 Z531 91),(R Z4261 u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1583,(R Z5107 u84 84),Z1583,Z1583⟩,⟨(R Z2263 u36 36),Z5626,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6932,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z788 78),Z4429,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1757,Z5228,Z1757,Z1757⟩,⟨Z2434,Z5816,Z2434,Z2434⟩,⟨Z3500,Z7243,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,Z7536,(R u1 Z45 1)⟩,⟨(R Z1124 u94 94),(R (R Z4767 u76 76) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),(R Z5373 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2665,Z6678,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z333 71),(R Z4031 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1368 91),(R Z4876 u76 76),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2166,Z5553,Z2166,Z2166⟩,⟨Z2908,(R Z6832 u4 4),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z635 78),(R Z4286 u90 90),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u30 Z1609 30),(R Z5139 u84 84),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2310,Z5652,Z2310,Z2310⟩,⟨(R (R Z3258 u125 125) u128 128),Z6978,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4459,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z5260,Z1805,Z1805⟩,⟨Z2454,Z5856,Z2454,Z2454⟩,⟨Z3547,Z7295,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3828,(R Z7588 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z4789 u76 76) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2038,(R Z5391 u90 90),Z2038,Z2038⟩,⟨(R u117 Z2764 117),(R Z6737 u4 4),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4165 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1391 91),(R Z4901 u76 76),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2210,Z5572,Z2210,Z2210⟩,⟨(R u121 Z2952 121),(R Z6858 u4 4),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4310 u90 90),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u1 Z1672 1),(R Z5159 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2344 u125 125),Z5758,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3376,Z7089,Z3376,Z3376⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4594,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5284,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R Z2504 u128 128),(R Z6002 u4 4),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3637,Z7406,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3692,Z7476,(R u1 Z12 1)⟩,⟨Z1023,Z4654,Z1023,Z1023⟩,⟨Z1928,(R Z5330 u90 90),Z1928,Z1928⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6246,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u78 Z287 78),Z3882,Z7715,(R u78 Z287 78)⟩,⟨Z1203,(R Z4827 u76 76),Z1203,Z1203⟩,⟨(R u100 Z2074 100),Z5510,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2833,(R (R Z6769 u4 4) u28 28),Z2833,Z2833⟩⟩,⟨⟨Z456,Z4229,Z456,Z456⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5079 u84 84) u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2241,Z5612,Z2241,Z2241⟩,⟨(R u121 Z3047 121),Z6894,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4399,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1741 100),(R Z5200 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2418,Z5795,Z2418,Z2418⟩,⟨Z3443,(R Z7192 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,Z7515,(R u65 Z28 65)⟩,⟨(R u30 Z1087 30),Z4730,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1973,(R Z5349 u90 90),Z1973,Z1973⟩,⟨(R Z2635 u52 52),(R Z6534 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3997 u76 76),Z7823,(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),(R Z4861 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z5540,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2865 117),(R Z6801 u4 4),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z547,(R Z4270 u90 90),Z547,Z547⟩,⟨Z1588,(R Z5112 u84 84),Z1588,Z1588⟩,⟨Z2269,Z5631,Z2269,Z2269⟩,⟨(R u126 Z3204 126),Z6941,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u78 Z800 78),Z4434,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1779,Z5234,Z1779,Z1779⟩,⟨Z2439,Z5822,Z2439,Z2439⟩,⟨Z3506,(R Z7252 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3782,Z7554,(R u65 Z65 65)⟩,⟨Z1129,(R Z4773 u76 76),Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R Z5377 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 (R u100 Z2700 100) 116),(R Z6717 u4 4),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4045 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1373 91),(R Z4882 u76 76),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2183,Z5558,Z2183,Z2183⟩,⟨Z2920,(R Z6836 u4 4),Z2920,Z2920⟩⟩,⟨⟨(R u78 Z680 78),(R Z4291 u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1637,(R Z5146 u84 84),Z1637,Z1637⟩,⟨(R (R Z2320 u46 46) u61 61),Z5716,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3263 u125 125),(R Z6993 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z856 65),Z4467,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5268,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2472,(R Z5954 u4 4),Z2472,Z2472⟩,⟨Z3569,Z7338,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z194,Z3832,(R Z7592 u28 28),Z194⟩,⟨(R u71 Z1169 71),(R (R Z4793 u76 76) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2052 u36 36),(R Z5396 u90 90),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6745 u4 4),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4191 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5059 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2219,Z5579,Z2219,Z2219⟩,⟨(R u121 Z2957 121),(R Z6874 u4 4),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4372,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R Z5165 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2380 126),Z5768,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,Z7107,Z3384,Z3384⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4602,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5289,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u57 Z2509 57),(R Z6018 u4 4),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,(R Z7434 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R Z7491 u28 28),(R u1 Z16 1)⟩,⟨Z1051,Z4666,Z1051,Z1051⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5334 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 Z2589 116),(R Z6310 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u78 Z291 78),Z3939,(R Z7738 u28 28),(R u78 Z291 78)⟩,⟨Z1212,(R Z4831 u76 76),Z1212,Z1212⟩,⟨Z2083,Z5514,Z2083,Z2083⟩,⟨(R Z2849 u53 53),(R Z6780 u4 4),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u78 Z484 78),Z4243,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1562,(R (R Z5083 u84 84) u90 90),Z1562,Z1562⟩,⟨Z2246,Z5617,Z2246,Z2246⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6898,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z765,Z4411,Z765,Z765⟩,⟨(R u100 Z1749 100),(R Z5205 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2426,Z5801,Z2426,Z2426⟩,⟨Z3449,Z7210,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R Z7524 u28 28),(R u65 Z32 65)⟩,⟨Z1105,(R (R Z4754 u76 76) u84 84),Z1105,Z1105⟩,⟨Z1977,(R Z5364 u90 90),Z1977,Z1977⟩,⟨(R u116 Z2645 116),(R Z6554 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4014 u76 76),Z7843,(R u71 Z325 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4866 u76 76),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2136,Z5544,Z2136,Z2136⟩,⟨Z2876,(R (R Z6808 u4 4) u28 28),Z2876,Z2876⟩⟩,⟨⟨Z599,(R Z4274 u90 90),Z599,Z599⟩,⟨(R u91 Z1592 91),(R Z5118 u84 84),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2274,Z5638,Z2274,Z2274⟩,⟨Z3211,Z6952,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z814 1),Z4440,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u36 36),Z5239,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2444,Z5838,Z2444,Z2444⟩,⟨Z3519,Z7262,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,Z7560,(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R Z4778 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R Z5382 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 (R u100 Z2709 100) 116),(R (R Z6721 u4 4) u28 28),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4127 u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1377 91),(R Z4887 u76 76),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2188,Z5563,Z2188,Z2188⟩,⟨(R u57 Z2940 57),(R (R Z6841 u4 4) u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4302 u90 90),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1653 u94 94),(R Z5150 u84 84),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2325,Z5736,Z2325,Z2325⟩,⟨Z3326,Z7048,Z3326,Z3326⟩⟩,⟨⟨Z875,Z4551,Z875,Z875⟩,⟨(R u100 Z1851 100),Z5272,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5970 u4 4),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3611,(R Z7358 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,Z7615,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z4798 u76 76) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,(R Z5401 u90 90),Z2058,Z2058⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6750 u4 4),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4200,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1485,(R Z5064 u84 84),Z1485,Z1485⟩,⟨Z2225,Z5586,Z2225,Z2225⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6880 u4 4),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z719 7),Z4386,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z5172 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2388 126),Z5773,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,Z7124,Z3390,Z3390⟩⟩,⟨⟨Z940,Z4618,Z940,Z940⟩,⟨(R Z1894 u53 53),Z5296,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2522 57),Z6046,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3661,Z7440,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,Z7498,(R u65 Z20 65)⟩,⟨(R u117 Z1058 117),Z4682,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,(R Z5339 u90 90),Z1954,Z1954⟩,⟨(R u116 Z2599 116),Z6374,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3985 u76 76) u90 90),(R Z7751 u28 28),(R u7 Z304 7)⟩,⟨Z1224,(R Z4836 u76 76),Z1224,Z1224⟩,⟨(R u57 Z2095 57),Z5519,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2854 117),(R Z6789 u4 4),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R Z514 u27 27),Z4251,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1578 u27 27),(R Z5102 u84 84),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2254,Z5622,Z2254,Z2254⟩,⟨Z3071,Z6906,Z3071,Z3071⟩⟩,⟨⟨(R Z780 u14 14),Z4418,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u100 Z1753 100),Z5224,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2430,Z5806,Z2430,Z2430⟩,⟨Z3472,Z7224,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R Z7530 u28 28),(R u1 Z40 1)⟩,⟨Z1115,(R (R Z4761 u76 76) u84 84),Z1115,Z1115⟩,⟨(R u7 Z1987 7),(R Z5368 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2652,Z6614,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z329 71),(R Z4023 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u30 Z1294 30),(R Z4870 u76 76),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5549,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6815 u4 4),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4282 u90 90),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u91 Z1598 91),(R Z5122 u84 84),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u100 Z2282 100),Z5644,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6961 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4447,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1794 100),Z5244,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2450,Z5846,Z2450,Z2450⟩,⟨Z3530,Z7284,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R Z7578 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R Z4783 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z5387 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2755 117),(R Z6731 u4 4),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4138 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1386 91),(R Z4892 u76 76),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2197,Z5567,Z2197,Z2197⟩,⟨(R u57 Z2947 57),(R (R Z6845 u4 4) u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4306 u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5155 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2334,Z5750,Z2334,Z2334⟩,⟨Z3341,Z7082,Z3341,Z3341⟩⟩,⟨⟨Z885,Z4582,Z885,Z885⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5278,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2489,(R Z5986 u4 4),Z2489,Z2489⟩,⟨Z3620,(R Z7401 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3862,(R Z7689 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1189,(R Z4817 u76 76),Z1189,Z1189⟩,⟨Z2064,(R Z5406 u90 90),Z2064,Z2064⟩,⟨(R u126 Z2813 126),(R Z6759 u4 4),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4212,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5068 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2233,Z5602,Z2233,Z2233⟩,⟨Z3018,Z6886,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z725 7),Z4391,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R Z5182 u84 84),Z1712,Z1712⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5778,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3417,(R Z7136 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u91 Z954 91),Z4631,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1903 117),Z5301,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2542 121),(R Z6130 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3671,(R Z7450 u28 28),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,Z7470,(R u1 Z5 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z4644,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1919,Z5311,Z1919,Z1919⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6194 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z271 u14 14),Z3875,(R Z7696 u28 28),(R Z271 u14 14)⟩,⟨Z1199,(R Z4823 u76 76),Z1199,Z1199⟩,⟨Z2071,(R Z5415 u90 90),Z2071,Z2071⟩,⟨Z2830,(R Z6765 u4 4),Z2830,Z2830⟩⟩,⟨⟨Z440,Z4223,Z440,Z440⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5075 u84 84) u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2238,Z5609,Z2238,Z2238⟩,⟨(R u57 Z3030 57),(R Z6891 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4396,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1735 u36 36),(R Z5197 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2409,Z5791,Z2409,Z2409⟩,⟨Z3428,Z7163,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3733,Z7508,(R u65 Z25 65)⟩,⟨Z1077,Z4703,Z1077,Z1077⟩,⟨Z1966,(R Z5345 u90 90),Z1966,Z1966⟩,⟨Z2630,(R Z6410 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z317 7),(R Z3994 u76 76),Z7787,(R u7 Z317 7)⟩,⟨(R Z1233 u84 84),(R Z4857 u76 76),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2119 121),Z5535,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2862 117),(R (R Z6796 u4 4) u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4262 u90 90),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1584 91),(R Z5108 u84 84),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2264 u36 36),Z5627,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u116 Z3106 116),Z6934,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z794,Z4430,Z794,Z794⟩,⟨Z1758,Z5229,Z1758,Z1758⟩,⟨Z2435,Z5817,Z2435,Z2435⟩,⟨Z3501,Z7244,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,Z7538,(R u65 Z62 65)⟩,⟨(R Z1126 u94 94),(R (R Z4768 u76 76) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),(R Z5374 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2694 116),Z6690,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z334,(R Z4038 u76 76),Z334,Z334⟩,⟨(R u91 Z1369 91),(R Z4877 u76 76),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2171,Z5554,Z2171,Z2171⟩,⟨(R u116 Z2910 116),(R Z6833 u4 4),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z644,(R Z4287 u90 90),Z644,Z644⟩,⟨Z1614,(R Z5140 u84 84),Z1614,Z1614⟩,⟨(R (R Z2316 u46 46) u61 61),Z5712,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6979,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4462,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,Z5261,Z1817,Z1817⟩,⟨Z2459,Z5861,Z2459,Z2459⟩,⟨Z3550,Z7302,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3829,(R Z7589 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z4790 u76 76) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2044,(R Z5392 u90 90),Z2044,Z2044⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z6738 u4 4) u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4166 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1392 91),(R Z4902 u76 76),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2212,Z5574,Z2212,Z2212⟩,⟨(R u121 Z2953 121),(R Z6864 u4 4),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4311 u90 90),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u1 Z1674 1),(R Z5162 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2345 u125 125),Z5759,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3378,Z7090,Z3378,Z3378⟩⟩,⟨⟨(R Z913 u84 84),Z4595,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5285,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R Z2505 u128 128),(R Z6006 u4 4),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3641,Z7408,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3694,Z7479,(R u1 Z13 1)⟩,⟨Z1044,Z4655,Z1044,Z1044⟩,⟨Z1931,(R Z5331 u90 90),Z1931,Z1931⟩,⟨(R (R Z2584 u52 52) u58 58),Z6258,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u78 Z288 78),Z3883,Z7717,(R u78 Z288 78)⟩,⟨Z1205,(R Z4828 u76 76),Z1205,Z1205⟩,⟨(R u100 Z2075 100),Z5511,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2834,(R Z6774 u4 4),Z2834,Z2834⟩⟩,⟨⟨(R Z461 u14 14),Z4230,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5080 u84 84) u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2242,Z5614,Z2242,Z2242⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6895,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4402,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,(R Z5201 u90 90),Z1743,Z1743⟩,⟨Z2422,Z5796,Z2422,Z2422⟩,⟨Z3445,Z7197,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,Z7516,(R u65 Z29 65)⟩,⟨Z1088,Z4732,Z1088,Z1088⟩,⟨Z1974,(R Z5350 u90 90),Z1974,Z1974⟩,⟨(R u116 Z2640 116),(R Z6538 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3998 u76 76),Z7829,(R u71 Z321 71)⟩,⟨(R u57 Z1244 57),(R Z4862 u76 76),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),Z5541,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2866 117),(R Z6802 u4 4),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z550,(R Z4271 u90 90),Z550,Z550⟩,⟨Z1589,(R Z5113 u84 84),Z1589,Z1589⟩,⟨(R u100 Z2270 100),Z5632,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3205 126),Z6946,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z804,Z4435,Z804,Z804⟩,⟨(R Z1787 u36 36),Z5236,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2440,Z5827,Z2440,Z2440⟩,⟨Z3510,(R Z7253 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3783,Z7556,(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R Z4774 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R Z5379 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z2703 116),(R Z6718 u4 4),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4046 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1374 91),(R Z4883 u76 76),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2185,Z5559,Z2185,Z2185⟩,⟨(R u116 Z2923 116),(R Z6838 u4 4),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4292 u90 90),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1638,(R Z5147 u84 84),Z1638,Z1638⟩,⟨(R Z2321 u61 61),Z5718,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3317,(R Z6995 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z859,Z4523,Z859,Z859⟩,⟨(R u100 Z1848 100),Z5269,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5958 u4 4),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3570,Z7340,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,(R Z7593 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z4794 u76 76) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u36 36),(R Z5397 u90 90),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6747 u4 4),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4192 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,(R Z5060 u84 84),Z1447,Z1447⟩,⟨Z2220,Z5580,Z2220,Z2220⟩,⟨(R u121 Z2961 121),(R Z6875 u4 4),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4379,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R Z5166 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2382 126),Z5769,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3385,Z7113,Z3385,Z3385⟩⟩,⟨⟨Z917,Z4603,Z917,Z917⟩,⟨(R u100 Z1866 100),Z5290,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z2515 57),(R Z6026 u4 4),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3647,Z7436,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,Z7492,(R u1 Z17 1)⟩,⟨(R u117 Z1053 117),Z4667,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5335 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 Z2590 116),Z6358,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z292,Z3955,(R Z7742 u28 28),Z292⟩,⟨Z1217,(R Z4832 u76 76),Z1217,Z1217⟩,⟨(R u57 Z2086 57),Z5515,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2851 u53 53),(R Z6782 u4 4),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4246,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1568,(R (R Z5085 u84 84) u90 90),Z1568,Z1568⟩,⟨Z2248,Z5618,Z2248,Z2248⟩,⟨(R u121 Z3058 121),Z6900,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z776,Z4414,Z776,Z776⟩,⟨(R u100 Z1750 100),(R Z5206 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2427,Z5802,Z2427,Z2427⟩,⟨Z3469,Z7216,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,(R Z7526 u28 28),(R u65 Z33 65)⟩,⟨Z1108,(R (R Z4755 u76 76) u84 84),Z1108,Z1108⟩,⟨(R u7 Z1981 7),(R Z5365 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2646 116),(R Z6558 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4015 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4867 u76 76),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2140,Z5545,Z2140,Z2140⟩,⟨Z2878,(R Z6811 u4 4),Z2878,Z2878⟩⟩,⟨⟨(R Z620 u14 14),(R Z4275 u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1594,(R Z5119 u84 84),Z1594,Z1594⟩,⟨(R u100 Z2276 100),Z5640,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3231,Z6954,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z817 1),Z4442,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,Z5240,Z1791,Z1791⟩,⟨Z2446,Z5840,Z2446,Z2446⟩,⟨Z3524,Z7267,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,Z7561,(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z4779 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R Z5383 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6723 u4 4),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4133 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1379 91),(R Z4888 u76 76),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2189,Z5564,Z2189,Z2189⟩,⟨(R u57 Z2941 57),(R (R Z6842 u4 4) u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4303 u90 90),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5151 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2326,Z5737,Z2326,Z2326⟩,⟨Z3328,Z7068,Z3328,Z3328⟩⟩,⟨⟨Z877,Z4554,Z877,Z877⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5274,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2482,(R Z5974 u4 4),Z2482,Z2482⟩,⟨Z3612,(R Z7359 u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,(R Z7633 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R Z4813 u76 76),Z1182,Z1182⟩,⟨Z2059,(R Z5402 u90 90),Z2059,Z2059⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6751 u4 4),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4201,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1487,(R Z5065 u84 84),Z1487,Z1487⟩,⟨Z2226,Z5598,Z2226,Z2226⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6882 u4 4),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4387,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R Z5176 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5774,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3412,(R Z7130 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z941 u27 27),Z4619,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1897 u53 53),Z5297,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2535 121),(R Z6062 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,(R Z7445 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,Z7500,(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),Z4686,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1955,(R Z5341 u90 90),Z1955,Z1955⟩,⟨(R u116 Z2602 116),Z6382,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3986 u76 76) u90 90),(R Z7759 u28 28),(R u7 Z305 7)⟩,⟨Z1228,(R Z4837 u76 76),Z1228,Z1228⟩,⟨(R u57 Z2099 57),Z5520,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2855 117),(R Z6790 u4 4),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z515,(R Z4258 u90 90),Z515,Z515⟩,⟨(R u91 Z1580 91),(R Z5104 u84 84),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2255,Z5623,Z2255,Z2255⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6912,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z782 u14 14),Z4419,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u100 Z1754 100),Z5225,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2431,Z5810,Z2431,Z2431⟩,⟨Z3475,Z7227,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,Z7532,(R u1 Z41 1)⟩,⟨Z1118,(R (R Z4762 u76 76) u84 84),Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R Z5370 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2656,Z6634,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z330 71),(R Z4026 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1296,(R Z4873 u76 76),Z1296,Z1296⟩,⟨(R (R Z2159 u46 46) u58 58),Z5550,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6818 u4 4),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4283 u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1603,(R Z5124 u84 84),Z1603,Z1603⟩,⟨(R u100 Z2285 100),Z5645,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6972 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4450,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1796 100),Z5245,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2451,Z5850,Z2451,Z2451⟩,⟨Z3534,Z7286,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,Z7581,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z4785 u76 76) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2024,(R Z5388 u90 90),Z2024,Z2024⟩,⟨(R u117 Z2757 117),(R Z6733 u4 4),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4150 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1388 91),(R Z4893 u76 76),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2198,Z5569,Z2198,Z2198⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6847 u4 4) u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4307 u90 90),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1659,(R Z5156 u84 84),Z1659,Z1659⟩,⟨Z2336,Z5752,Z2336,Z2336⟩,⟨Z3372,Z7083,Z3372,Z3372⟩⟩,⟨⟨Z897,Z4583,Z897,Z897⟩,⟨(R u100 Z1857 100),Z5279,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2498,(R (R Z5990 u4 4) u28 28),Z2498,Z2498⟩,⟨Z3632,Z7402,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z247,Z3863,(R Z7690 u28 28),Z247⟩,⟨Z1191,(R Z4818 u76 76),Z1191,Z1191⟩,⟨(R u100 Z2067 100),(R Z5407 u90 90),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z2815 126),(R Z6760 u4 4),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4215,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5070 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2234,Z5603,Z2234,Z2234⟩,⟨(R u57 Z3019 57),Z6887,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4392,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1720,(R Z5191 u84 84),Z1720,Z1720⟩,⟨Z2401,Z5782,Z2401,Z2401⟩,⟨Z3422,Z7140,Z3422,Z3422⟩⟩,⟨⟨(R u91 Z958 91),Z4638,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1905 117),Z5302,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6150,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3672,(R Z7452 u28 28),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,Z7474,(R u1 Z7 1)⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),Z4646,(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨Z1924,(R Z5327 u90 90),Z1924,Z1924⟩,⟨Z2560,Z6214,Z2560,Z2560⟩⟩,⟨⟨(R u78 Z284 78),Z3880,Z7699,(R u78 Z284 78)⟩,⟨Z1200,(R Z4824 u76 76),Z1200,Z1200⟩,⟨Z2072,(R Z5416 u90 90),Z2072,Z2072⟩,⟨Z2831,(R Z6766 u4 4),Z2831,Z2831⟩⟩,⟨⟨Z443,Z4226,Z443,Z443⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5077 u84 84) u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2239,Z5610,Z2239,Z2239⟩,⟨(R u57 Z3032 57),Z6892,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4397,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1739 100),(R Z5198 u90 90),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2411,Z5793,Z2411,Z2411⟩,⟨Z3430,Z7164,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,(R Z7512 u28 28),(R u65 Z26 65)⟩,⟨Z1079,Z4707,Z1079,Z1079⟩,⟨Z1971,(R Z5346 u90 90),Z1971,Z1971⟩,⟨Z2632,Z6498,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z318 71),(R Z3995 u76 76),Z7791,(R u71 Z318 71)⟩,⟨(R Z1234 u84 84),(R Z4858 u76 76),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2121 121),Z5536,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2863 117),(R Z6799 u4 4),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4263 u90 90),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1585 91),(R Z5109 u84 84),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2266 u36 36),Z5629,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u116 Z3117 116),Z6935,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u78 Z798 78),Z4431,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1763,Z5232,Z1763,Z1763⟩,⟨Z2437,Z5818,Z2437,Z2437⟩,⟨Z3503,Z7245,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,Z7546,(R u65 Z63 65)⟩,⟨(R Z1127 u94 94),(R Z4770 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),(R Z5375 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6698,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4042 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1370 91),(R Z4878 u76 76),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2177,Z5556,Z2177,Z2177⟩,⟨(R u116 Z2911 116),(R Z6834 u4 4),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z651,(R Z4288 u90 90),Z651,Z651⟩,⟨(R u30 Z1620 30),(R Z5141 u84 84),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5714,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6982 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z853 65),Z4463,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1845 100),Z5266,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2461,Z5868,Z2461,Z2461⟩,⟨Z3564,Z7316,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R Z7590 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z4791 u76 76) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2045,(R Z5394 u90 90),Z2045,Z2045⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6743 u4 4),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z386,(R Z4182 u84 84),Z386,Z386⟩,⟨(R u91 Z1393 91),(R Z4903 u76 76),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2215,Z5575,Z2215,Z2215⟩,⟨(R u121 Z2955 121),(R Z6866 u4 4),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z705,Z4370,Z705,Z705⟩,⟨(R u65 Z1689 65),(R Z5163 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2346 u125 125),Z5760,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3380,(R Z7097 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4598,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1862 100),Z5286,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2506 u128 128),(R Z6010 u4 4),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3642,Z7410,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,Z7480,(R u1 Z14 1)⟩,⟨(R Z1046 u53 53),Z4656,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1937,(R Z5332 u90 90),Z1937,Z1937⟩,⟨(R (R Z2585 u54 54) u58 58),Z6270,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z289,Z3884,Z7723,Z289⟩,⟨Z1206,(R Z4829 u76 76),Z1206,Z1206⟩,⟨Z2076,Z5512,Z2076,Z2076⟩,⟨Z2842,(R Z6775 u4 4),Z2842,Z2842⟩⟩,⟨⟨(R Z462 u14 14),Z4231,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1553,(R (R Z5081 u84 84) u90 90),Z1553,Z1553⟩,⟨Z2243,Z5615,Z2243,Z2243⟩,⟨(R u121 Z3055 121),Z6896,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4403,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,(R Z5202 u90 90),Z1744,Z1744⟩,⟨Z2423,Z5799,Z2423,Z2423⟩,⟨Z3446,Z7203,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3750,Z7517,(R u65 Z30 65)⟩,⟨(R Z1099 u54 54),(R (R Z4751 u76 76) u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1975,(R Z5351 u90 90),Z1975,Z1975⟩,⟨(R u116 Z2643 116),(R Z6542 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4010 u76 76),Z7833,(R u71 Z322 71)⟩,⟨(R u57 Z1245 57),(R Z4863 u76 76),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2128 121),Z5542,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2868,(R Z6803 u4 4),Z2868,Z2868⟩⟩,⟨⟨Z553,(R Z4272 u90 90),Z553,Z553⟩,⟨(R u91 Z1590 91),(R Z5114 u84 84),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2271,Z5636,Z2271,Z2271⟩,⟨(R u126 Z3207 126),(R Z6949 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z809 u76 76),Z4438,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1788 u36 36),Z5237,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2441,Z5831,Z2441,Z2441⟩,⟨Z3512,Z7258,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,Z7557,(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R Z4775 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R Z5380 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z6719 u4 4),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4122 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1375 91),(R Z4884 u76 76),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2186,Z5560,Z2186,Z2186⟩,⟨(R Z2928 u128 128),(R (R Z6839 u4 4) u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4294 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1640,(R Z5148 u84 84),Z1640,Z1640⟩,⟨Z2322,Z5724,Z2322,Z2322⟩,⟨Z3319,Z7027,Z3319,Z3319⟩⟩,⟨⟨Z864,Z4530,Z864,Z864⟩,⟨(R u100 Z1849 100),Z5270,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5962 u4 4),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3608,Z7344,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,(R Z7594 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z4796 u76 76) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u36 36),(R Z5398 u90 90),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z6748 u4 4),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4198,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1450 30),(R Z5062 u84 84),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2222,Z5584,Z2222,Z2222⟩,⟨(R u121 Z2962 121),(R Z6877 u4 4),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4382,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R Z5170 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5771,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3386,(R Z7118 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z921,Z4610,Z921,Z921⟩,⟨Z1871,Z5291,Z1871,Z1871⟩,⟨(R u57 Z2516 57),Z6030,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3649,Z7437,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,Z7495,(R u1 Z18 1)⟩,⟨Z1054,Z4670,Z1054,Z1054⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5337 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2596,(R Z6362 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z3978 u76 76) u84 84),(R Z7743 u28 28),(R u78 Z293 78)⟩,⟨Z1222,(R Z4833 u76 76),Z1222,Z1222⟩,⟨(R u57 Z2089 57),Z5516,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2852 117),(R (R Z6783 u4 4) u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z493,Z4247,Z493,Z493⟩,⟨Z1569,(R (R Z5086 u84 84) u90 90),Z1569,Z1569⟩,⟨Z2249,Z5619,Z2249,Z2249⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6903,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z777,Z4415,Z777,Z777⟩,⟨(R u100 Z1751 100),(R Z5207 u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2428,Z5804,Z2428,Z2428⟩,⟨Z3470,(R Z7217 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R Z7527 u28 28),(R u65 Z34 65)⟩,⟨Z1112,(R (R Z4758 u76 76) u84 84),Z1112,Z1112⟩,⟨(R u7 Z1984 7),(R Z5366 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2649 116),(R Z6566 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4018 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),(R Z4868 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,Z5546,Z2145,Z2145⟩,⟨Z2888,(R Z6813 u4 4),Z2888,Z2888⟩⟩,⟨⟨(R Z621 u14 14),(R Z4278 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1595,(R Z5120 u84 84),Z1595,Z1595⟩,⟨(R u100 Z2279 100),Z5641,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6955,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4443,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1792 100),Z5241,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2448,Z5841,Z2448,Z2448⟩,⟨Z3527,Z7273,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3822,Z7565,(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),(R Z4781 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R Z5384 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2746 117),(R Z6725 u4 4),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4134 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1384 91),(R Z4889 u76 76),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2194,Z5565,Z2194,Z2194⟩,⟨(R u57 Z2945 57),(R (R Z6843 u4 4) u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4304 u90 90),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5152 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2330,Z5742,Z2330,Z2330⟩,⟨Z3335,(R Z7072 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z879,Z4566,Z879,Z879⟩,⟨(R u100 Z1853 100),Z5275,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2485,(R Z5978 u4 4),Z2485,Z2485⟩,⟨Z3613,Z7365,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,Z7639,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1184,(R Z4815 u76 76),Z1184,Z1184⟩,⟨(R u100 Z2061 100),(R Z5403 u90 90),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z2809 126),(R Z6753 u4 4),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4203,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1490,(R Z5066 u84 84),Z1490,Z1490⟩,⟨Z2228,Z5599,Z2228,Z2228⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6884,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4389,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R Z5180 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2391 126),Z5776,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3413,(R Z7132 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z942 u27 27),Z4627,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1899,Z5298,Z1899,Z1899⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6114,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3665,(R Z7446 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,Z7501,(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),Z4687,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,(R Z5342 u90 90),Z1957,Z1957⟩,⟨Z2611,Z6386,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3987 u76 76) u90 90),(R Z7767 u28 28),(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),(R Z4850 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2112 121),Z5532,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2856,(R Z6793 u4 4),Z2856,Z2856⟩⟩,⟨⟨(R Z518 u27 27),(R Z4259 u90 90),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1581,(R Z5105 u84 84),Z1581,Z1581⟩,⟨Z2258,Z5624,Z2258,Z2258⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6920,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z783,Z4425,Z783,Z783⟩,⟨Z1755,Z5226,Z1755,Z1755⟩,⟨Z2432,Z5814,Z2432,Z2432⟩,⟨Z3489,Z7240,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,Z7533,(R u1 Z42 1)⟩,⟨Z1121,(R (R Z4765 u76 76) u84 84),Z1121,Z1121⟩,⟨(R u7 Z1992 7),(R Z5371 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2657,Z6638,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z331 71),(R Z4027 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 Z1305 30),(R Z4874 u76 76),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5551,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u116 Z2905 116),(R Z6824 u4 4),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4284 u90 90),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1606,(R Z5126 u84 84),Z1606,Z1606⟩,⟨(R Z2291 u76 76),Z5650,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3254,Z6976,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z845 65),Z4451,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1797 100),Z5246,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2452,Z5851,Z2452,Z2452⟩,⟨Z3545,Z7289,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3826,Z7584,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z4786 u76 76) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R Z5389 u90 90),Z2030,Z2030⟩,⟨(R u117 Z2758 117),(R Z6734 u4 4),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4154 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1389 91),(R Z4896 u76 76),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2204,Z5570,Z2204,Z2204⟩,⟨(R u121 Z2949 121),(R Z6851 u4 4),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4308 u90 90),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u1 Z1663 1),(R Z5157 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2339,Z5754,Z2339,Z2339⟩,⟨Z3373,Z7084,Z3373,Z3373⟩⟩,⟨⟨Z909,Z4586,Z909,Z909⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5280,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R Z2501 u128 128),(R Z5994 u4 4),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3633,Z7404,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),Z3864,(R Z7692 u28 28),(R Z268 u14 14)⟩,⟨Z1193,(R Z4819 u76 76),Z1193,Z1193⟩,⟨(R u100 Z2068 100),(R Z5409 u90 90),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 Z2816 126),(R Z6761 u4 4),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4218,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5071 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2235,Z5606,Z2235,Z2235⟩,⟨(R u57 Z3020 57),Z6888,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4393,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1729,(R Z5192 u84 84),Z1729,Z1729⟩,⟨Z2402,Z5786,Z2402,Z2402⟩,⟨Z3424,Z7147,Z3424,Z3424⟩⟩,⟨⟨(R u91 Z961 91),Z4640,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1909 117),Z5304,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2547 121),Z6166,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3674,Z7456,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3691,Z7475,(R u1 Z9 1)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),Z4650,(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨Z1925,(R Z5329 u90 90),Z1925,Z1925⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6218,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z286,Z3881,Z7702,Z286⟩,⟨Z1201,(R Z4825 u76 76),Z1201,Z1201⟩,⟨(R u100 Z2073 100),(R Z5417 u90 90),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2832,(R Z6768 u4 4),Z2832,Z2832⟩⟩,⟨⟨Z454,Z4227,Z454,Z454⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5078 u84 84) u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2240,Z5611,Z2240,Z2240⟩,⟨(R u121 Z3045 121),Z6893,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4398,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1740 100),(R Z5199 u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2413,Z5794,Z2413,Z2413⟩,⟨Z3441,Z7166,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,Z7513,(R u65 Z27 65)⟩,⟨Z1082,Z4722,Z1082,Z1082⟩,⟨Z1972,(R Z5347 u90 90),Z1972,Z1972⟩,⟨(R Z2634 u52 52),Z6518,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3996 u76 76),Z7808,(R u71 Z319 71)⟩,⟨Z1235,(R Z4859 u76 76),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z5537,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2864 117),(R Z6800 u4 4),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4264 u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u91 Z1586 91),(R Z5110 u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2267 u36 36),Z5630,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R Z3120 u128 128),(R Z6936 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u78 Z799 78),Z4432,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1765,Z5233,Z1765,Z1765⟩,⟨Z2438,Z5821,Z2438,Z2438⟩,⟨Z3505,Z7247,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,Z7549,(R u65 Z64 65)⟩,⟨(R Z1128 u94 94),(R Z4771 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),(R Z5376 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z6713 u4 4),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4043 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1372 91),(R Z4881 u76 76),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2180,Z5557,Z2180,Z2180⟩,⟨(R u116 Z2917 116),(R Z6835 u4 4),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4290 u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5142 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5715,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6988,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4466,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1846 100),Z5267,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2463,Z5872,Z2463,Z2463⟩,⟨Z3568,(R Z7322 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3831,(R Z7591 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R (R Z4792 u76 76) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2050,(R Z5395 u90 90),Z2050,Z2050⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6744 u4 4),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z387,(R Z4190 u90 90),Z387,Z387⟩,⟨(R u91 Z1427 91),(R (R Z5057 u84 84) u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2216,Z5576,Z2216,Z2216⟩,⟨(R u121 Z2956 121),(R Z6869 u4 4),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4371,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R Z5164 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2377 126),Z5767,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,Z7102,Z3382,Z3382⟩⟩,⟨⟨(R Z915 u90 90),Z4599,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5287,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2507,(R Z6014 u4 4),Z2507,Z2507⟩,⟨Z3644,(R Z7413 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,Z7483,(R u1 Z15 1)⟩,⟨(R Z1049 u53 53),Z4662,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5333 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6294,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u78 Z290 78),Z3885,Z7727,(R u78 Z290 78)⟩,⟨Z1210,(R Z4830 u76 76),Z1210,Z1210⟩,⟨Z2080,Z5513,Z2080,Z2080⟩,⟨(R Z2848 u53 53),(R Z6779 u4 4),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u78 Z473 78),Z4235,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1557,(R (R Z5082 u84 84) u90 90),Z1557,Z1557⟩,⟨Z2245,Z5616,Z2245,Z2245⟩,⟨(R u121 Z3056 121),Z6897,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z758,Z4410,Z758,Z758⟩,⟨Z1746,(R Z5203 u90 90),Z1746,Z1746⟩,⟨Z2425,Z5800,Z2425,Z2425⟩,⟨Z3447,Z7204,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,Z7518,(R u65 Z31 65)⟩,⟨Z1103,(R (R (R Z4752 u76 76) u84 84) u90 90),Z1103,Z1103⟩,⟨Z1976,(R Z5363 u90 90),Z1976,Z1976⟩,⟨(R u116 Z2644 116),(R Z6550 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4013 u76 76),Z7837,(R u71 Z324 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4865 u76 76),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2131,Z5543,Z2131,Z2131⟩,⟨Z2869,(R Z6807 u4 4),Z2869,Z2869⟩⟩,⟨⟨Z559,(R Z4273 u90 90),Z559,Z559⟩,⟨(R u91 Z1591 91),(R Z5117 u84 84),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u100 Z2273 100),Z5637,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6950,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z811,Z4439,Z811,Z811⟩,⟨(R Z1789 u36 36),Z5238,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2443,Z5837,Z2443,Z2443⟩,⟨Z3517,Z7261,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,Z7558,(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R Z4777 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R Z5381 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z6720 u4 4),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4126 u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1376 91),(R Z4886 u76 76),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2187,Z5561,Z2187,Z2187⟩,⟨(R u57 Z2939 57),(R (R Z6840 u4 4) u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4295 u90 90),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1649,(R Z5149 u84 84),Z1649,Z1649⟩,⟨Z2323,Z5725,Z2323,Z2323⟩,⟨Z3323,(R Z7043 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z873,Z4535,Z873,Z873⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5271,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5966 u4 4),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3610,(R Z7355 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,(R Z7596 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z4797 u76 76) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2057 100),(R Z5400 u90 90),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6749 u4 4),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4199,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R Z5063 u84 84),Z1461,Z1461⟩,⟨Z2224,Z5585,Z2224,Z2224⟩,⟨(R u121 Z2963 121),(R Z6878 u4 4),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4383,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z5171 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2386 126),Z5772,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3388,Z7123,Z3388,Z3388⟩⟩,⟨⟨(R Z938 u27 27),Z4614,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1893,Z5292,Z1893,Z1893⟩,⟨(R u57 Z2521 57),Z6038,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3651,Z7439,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,Z7496,(R u65 Z19 65)⟩,⟨(R u117 Z1056 117),Z4675,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1951,(R Z5338 u90 90),Z1951,Z1951⟩,⟨(R u116 Z2598 116),Z6370,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z296,(R Z3983 u76 76),(R Z7750 u28 28),Z296⟩,⟨Z1223,(R Z4835 u76 76),Z1223,Z1223⟩,⟨(R u57 Z2093 57),Z5518,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2853 117),(R Z6788 u4 4),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z497,Z4250,Z497,Z497⟩,⟨(R Z1574 u27 27),(R (R Z5087 u84 84) u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2252,Z5620,Z2252,Z2252⟩,⟨(R u121 (R u91 Z3060 91) 121),Z6905,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R Z779 u14 14),Z4416,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u100 Z1752 100),Z5222,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2429,Z5805,Z2429,Z2429⟩,⟨Z3471,Z7222,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R Z7528 u28 28),Z35⟩,⟨Z1114,(R (R Z4759 u76 76) u84 84),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z5367 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2651,Z6586,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z328 71),(R Z4022 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),(R Z4869 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,Z5548,Z2151,Z2151⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6814 u4 4),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z625,(R Z4279 u90 90),Z625,Z625⟩,⟨(R u91 Z1597 91),(R Z5121 u84 84),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2280,Z5642,Z2280,Z2280⟩,⟨(R (R Z3233 u61 61) u64 64),Z6958,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z825 1),Z4446,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1793 100),Z5242,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2449,Z5842,Z2449,Z2449⟩,⟨Z3528,Z7283,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R Z7568 u28 28),Z88⟩,⟨(R u7 Z1145 7),(R Z4782 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z5385 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2749 117),(R Z6726 u4 4),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4137 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1385 91),(R Z4891 u76 76),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2196,Z5566,Z2196,Z2196⟩,⟨(R u57 Z2946 57),(R (R Z6844 u4 4) u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4305 u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5154 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2332,Z5745,Z2332,Z2332⟩,⟨Z3337,Z7077,Z3337,Z3337⟩⟩,⟨⟨Z882,Z4571,Z882,Z882⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5276,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2487,(R Z5982 u4 4),Z2487,Z2487⟩,⟨Z3619,Z7398,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R Z7649 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1187,(R Z4816 u76 76),Z1187,Z1187⟩,⟨(R u100 Z2062 100),(R Z5405 u90 90),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 Z2812 126),(R (R Z6754 u4 4) u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4211,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5067 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2232,Z5600,Z2232,Z2232⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6885,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4390,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R Z5181 u84 84),Z1706,Z1706⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5777,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3415,(R Z7134 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z943 u27 27),Z4630,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u117 Z1900 117),Z5300,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2541 121),Z6126,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,(R Z7448 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3725,(R Z7502 u28 28),(R u65 Z23 65)⟩,⟨Z1070,Z4699,Z1070,Z1070⟩,⟨Z1959,(R Z5343 u90 90),Z1959,Z1959⟩,⟨Z2613,Z6390,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3988 u76 76) u90 90),Z7778,(R u7 Z315 7)⟩,⟨(R Z1230 u84 84),(R Z4851 u76 76),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2115 121),Z5533,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2859,(R Z6794 u4 4),Z2859,Z2859⟩⟩,⟨⟨(R Z519 u27 27),(R Z4260 u90 90),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1582,(R Z5106 u84 84),Z1582,Z1582⟩,⟨Z2261,Z5625,Z2261,Z2261⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6926,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z787 78),Z4427,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1756,Z5227,Z1756,Z1756⟩,⟨Z2433,Z5815,Z2433,Z2433⟩,⟨Z3498,Z7241,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,Z7534,(R u1 Z44 1)⟩,⟨(R Z1123 u94 94),(R (R Z4766 u76 76) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5372 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2658,Z6674,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z332 71),(R Z4030 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4875 u76 76),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5552,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2907,(R (R Z6829 u4 4) u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u78 Z632 78),(R Z4285 u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u30 Z1608 30),(R Z5138 u84 84),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2295,Z5651,Z2295,Z2295⟩,⟨Z3257,Z6977,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z847 65),Z4458,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1799 100),Z5259,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2453,Z5852,Z2453,Z2453⟩,⟨Z3546,Z7293,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,Z7587,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z4788 u76 76) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2032,(R Z5390 u90 90),Z2032,Z2032⟩,⟨(R u117 Z2761 117),(R Z6735 u4 4),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4162 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1390 91),(R Z4897 u76 76),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2207,Z5571,Z2207,Z2207⟩,⟨(R u121 Z2951 121),(R Z6857 u4 4),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4309 u90 90),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u1 Z1666 1),(R Z5158 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2342 u125 125),Z5755,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3375,Z7086,Z3375,Z3375⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4590,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1859 100),Z5282,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2503 u128 128),(R Z5998 u4 4),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3635,Z7405,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),Z3866,(R Z7693 u28 28),(R Z269 u14 14)⟩,⟨Z1195,(R Z4820 u76 76),Z1195,Z1195⟩,⟨(R u100 Z2069 100),(R Z5410 u90 90),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z2818 126),(R Z6763 u4 4),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4219,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1499 u125 125),(R Z5072 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2236,Z5607,Z2236,Z2236⟩,⟨(R u57 Z3021 57),Z6889,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4394,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1732,(R Z5194 u90 90),Z1732,Z1732⟩,⟨Z2404,Z5788,Z2404,Z2404⟩,⟨Z3425,Z7153,Z3425,Z3425⟩⟩,⟨⟨(R Z966 u84 84),Z4642,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1911 117),Z5306,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2548 121),Z6174,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,Z7463,Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36715 ok36715)
