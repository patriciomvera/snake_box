import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s28361 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126450682888203) (lf 90117) (lf 90117)) (node (lf 3288719403) (lf 864793388674187322) (lf 3288719403) (lf 3288719403)) (node (lf 122610245001371) (lf 7969669054559328321544) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 111063426596938) (lf 3195163) (lf 3195163))) (node (node (lf 647199) (lf 1116987273641295900) (lf 647199) (lf 647199)) (node (lf 16711622839) (lf 1035945568885194824) (lf 16711622839) (lf 16711622839)) (node (lf 61029942616135) (lf 7453367386077380771848) (lf 61029942616135) (lf 61029942616135)) (lf 3244363)) (node (node (lf 10478164998020239958028) (lf 837769590141796392) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 13624729795) (lf 1130496974353940492) (lf 13624729795) (lf 13624729795)) (node (lf 7449960527) (lf 8560262110191096102934) (lf 7449960527) (lf 7449960527)) (lf 3408255)) (node (node (lf 819750800901554310) (lf 864785691287486508) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 1130511269750145062) (lf 6375989323) (lf 6375989323)) (node (lf 141303956300009) (lf 7453376408669798318116) (lf 141303956300009) (lf 141303956300009)) (lf 837764092583575563))) (node (node (node (lf 1597579) (lf 981902375839809622) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 1035930175722389562) (lf 1450033) (lf 1450033)) (node (lf 778331) (lf 8560009900915381501960) (lf 778331) (lf 778331)) (node (lf 3227943) (lf 999910180299456586) (lf 3227943) (lf 3227943))) (node (node (lf 3422740499) (lf 1026922976333217820) (lf 3422740499) (lf 3422740499)) (node (lf 1126004372998078618) (lf 1026940568519524436) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135805726941383) (lf 828744804203675660) (lf 135805726941383) (lf 135805726941383)) (lf 3318163)) (node (node (lf 14966579351) (lf 105558753935400) (lf 14966579351) (lf 14966579351)) (node (lf 56629748359235) (lf 138001058545686) (lf 56629748359235) (lf 56629748359235)) (node (lf 1908913) (lf 999900282681540634) (lf 1908913) (lf 1908913)) (lf 105557411463179)) (node (node (lf 10920940888539839889416) (lf 1053936877918912556) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12544308438262711230546) (lf 138001058758704) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2105595) (lf 909828290939273254) (lf 2105595) (lf 2105595)) (lf 100064886849590))) (node (node (node (lf 1368199) (lf 1035953267949748324) (lf 1368199) (lf 1368199)) (node (lf 1532083) (lf 1026926274868215872) (lf 1532083) (lf 1532083)) (node (lf 193520355475544) (lf 8191102041038283653128) (lf 193520355475544) (lf 193520355475544)) (node (lf 3522861) (lf 7453376426261984362564) (lf 3522861) (lf 3522861))) (node (node (lf 10805764233) (lf 128649974579228) (lf 10805764233) (lf 10805764233)) (node (lf 864796144299327662) (lf 8486529214475047567450) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 66527500738633) (lf 7969786150348663422988) (lf 66527500738633) (lf 66527500738633)) (lf 3441003)) (node (node (lf 87650737709102135901454371) (lf 125351037141032) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 57729259987013) (lf 1130514567479771162) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056419) (lf 882806692772347936) (lf 2056419) (lf 2056419)) (lf 136348502523932)) (node (node (lf 102816082649251) (lf 9150422830154240180278) (lf 102816082649251) (lf 102816082649251)) (node (lf 135804250415303) (lf 138001998397510) (lf 135804250415303) (lf 135804250415303)) (node (lf 3252619) (lf 8560262118987189125158) (lf 3252619) (lf 3252619)) (lf 981886979388424203))) (node (node (node (lf 1155211) (lf 117653515862044) (lf 1155211) (lf 1155211)) (node (lf 101717107957927) (lf 8634058116775067467840) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876069) (lf 104465953783816) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 8560289168072744091736) (lf 3375425) (lf 3375425))) (node (node (lf 50031738724379) (lf 1053967664244621340) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197630113) (lf 1130494775062216712) (lf 141300197630113) (lf 141300197630113)) (node (lf 13355938164705535475754) (lf 7453223278585886048278) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3424633)) (node (node (lf 125905692565667) (lf 1117019159478976552) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698504387) (lf 1130494776941264932) (lf 14698504387) (lf 14698504387)) (node (lf 974935) (lf 7969741127546529169444) (lf 974935) (lf 974935)) (lf 5637472267)) (node (node (lf 26941055082509) (lf 981884780365381686) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426882121) (lf 1130525566756962392) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244301) (lf 8560199070791429079082) (lf 3244301) (lf 3244301)) (lf 981890281211904064)))) (node (node (node (node (lf 286727) (lf 136348770959432) (lf 286727) (lf 286727)) (node (lf 7449468971) (lf 8486367067296275890234) (lf 7449468971) (lf 7449468971)) (node (lf 9224362949183415074970) (lf 828747002958528520) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375389) (lf 130854635896942) (lf 3375389) (lf 3375389))) (node (node (lf 1433739) (lf 100061195714588) (lf 1433739) (lf 1433739)) (node (lf 1581241) (lf 1035947767908483144) (lf 1581241) (lf 1581241)) (node (lf 108203214782563847118798886) (lf 8781532959386884407304) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391829)) (node (node (lf 6375612447) (lf 981884780365135912) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 1130511268005314572) (lf 15235375299) (lf 15235375299)) (node (lf 16040943847) (lf 7453223280784909303834) (lf 16040943847) (lf 16040943847)) (lf 3539327)) (node (node (lf 8486322024707295297670) (lf 8412580083304722071596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 1130531060959739942) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315186392) (lf 828755801064947750) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 94563637493771))) (node (node (node (lf 2483101701) (lf 1117010364392734806) (lf 2483101701) (lf 2483101701)) (node (lf 26941055115281) (lf 8486466146488078221370) (lf 26941055115281) (lf 26941055115281)) (node (lf 6376087639) (lf 828752500516749320) (lf 6376087639) (lf 6376087639)) (node (lf 3424553) (lf 1071975470918910040) (lf 3424553) (lf 3424553))) (node (node (lf 10256632915856606773254) (lf 105558753935388) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362575931) (lf 1117018059967332436) (lf 4362575931) (lf 4362575931)) (node (lf 9076870068535266394278) (lf 7453205258689818394636) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490145)) (node (node (lf 35736342749213) (lf 1035933474257109032) (lf 35736342749213) (lf 35736342749213)) (node (lf 56630151012419) (lf 1130514567211335702) (lf 56630151012419) (lf 56630151012419)) (node (lf 958515) (lf 999903581216423962) (lf 958515) (lf 958515)) (lf 9060384796)) (node (node (lf 58827831894059) (lf 9150548925446248644652) (lf 58827831894059) (lf 58827831894059)) (node (lf 52232775721031) (lf 1130514568956166192) (lf 52232775721031) (lf 52232775721031)) (node (lf 210014640652382) (lf 1071957877524906022) (lf 210014640652382) (lf 210014640652382)) (lf 981884783653765174))) (node (node (node (lf 40134926016521) (lf 1053968763756265483) (lf 40134926016521) (lf 40134926016521)) (node (lf 12550824099) (lf 963875879145603136) (lf 12550824099) (lf 12550824099)) (node (lf 6913040483) (lf 828755799051681800) (lf 6913040483) (lf 6913040483)) (node (lf 3260721) (lf 8560262135479863541828) (lf 3260721) (lf 3260721))) (node (node (lf 1777825) (lf 125351037141020) (lf 1777825) (lf 1777825)) (node (lf 860289795624386718) (lf 9150639022727563657306) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15638257893) (lf 909828289194442764) (lf 15638257893) (lf 15638257893)) (lf 3285391)) (node (node (lf 15235063971) (lf 981902372551442472) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 1130493677161185312) (lf 57729259986953) (lf 57729259986953)) (node (lf 1859763) (lf 909831589071503392) (lf 1859763) (lf 1859763)) (lf 94560953106443)) (node (node (lf 8633859947400709554314) (lf 8043645207327418089526) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9076798002144061571270) (lf 138004280098920) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3318163) (lf 7969786166841337839658) (lf 3318163) (lf 3318163)) (lf 1053944574500093963))) (node (node (node (lf 1155085) (lf 128649974317084) (lf 1155085) (lf 1155085)) (node (lf 105015642841255) (lf 9150611986836148224064) (lf 105015642841255) (lf 105015642841255)) (node (lf 59930430971973) (lf 972878683709308936) (lf 59930430971973) (lf 59930430971973)) (lf 3522881)) (node (node (lf 85232590831888008332066826) (lf 1117021358502264860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1153027620231053472) (lf 138001461084168) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1126030764498763978) (lf 7453250300183650320406) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3539321)) (node (node (lf 1368103) (lf 819749695819005996) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 138001461313572) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130791) (lf 7453250307880231714852) (lf 16712130791) (lf 16712130791)) (lf 119856096297000)) (node (node (lf 90673421238059478307651596) (lf 1116992771199762486) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8120901705) (lf 6272523563778688778248) (lf 8120901705) (lf 8120901705)) (node (lf 3211535) (lf 909828291610361904) (lf 3211535) (lf 3211535)) (lf 1053947873035026443)))) (node (node (node (node (lf 286739) (lf 119856096297044) (lf 286739) (lf 286739)) (node (lf 12819243183) (lf 963872580610621498) (lf 12819243183) (lf 12819243183)) (node (lf 6241869909) (lf 7453178234893030866952) (lf 6241869909) (lf 6241869909)) (node (lf 3178785) (lf 999906881764573252) (lf 3178785) (lf 3178785))) (node (node (lf 95668115947654) (lf 1035927976698888220) (lf 95668115947654) (lf 95668115947654)) (node (lf 32439015923739) (lf 1053967664244621384) (lf 32439015923739) (lf 32439015923739)) (node (lf 128108608643239) (lf 8560181037701221892104) (lf 128108608643239) (lf 128108608643239)) (lf 3359063)) (node (node (lf 10805829787) (lf 1116992771199516712) (lf 10805829787) (lf 10805829787)) (node (lf 55531042054213) (lf 1130531059214909452) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248936169) (lf 855777398023864346) (lf 17248936169) (lf 17248936169)) (lf 2684583947)) (node (node (lf 26940786663433) (lf 94563637723180) (lf 26940786663433) (lf 26940786663433)) (node (lf 5704933443) (lf 138001461362730) (lf 5704933443) (lf 5704933443)) (node (lf 1153058409375531192) (lf 828759099599880230) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 1035922479140667399))) (node (node (node (lf 4630814725) (lf 1035947767908483083) (lf 4630814725) (lf 4630814725)) (node (lf 11215908654132681310224) (lf 8486484160886587736122) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610177982622) (lf 6272640657369000624136) (lf 122610177982622) (lf 122610177982622)) (node (lf 3244331) (lf 891820491110137924) (lf 3244331) (lf 3244331))) (node (node (lf 12282224791) (lf 1035933474257109020) (lf 12282224791) (lf 12282224791)) (node (lf 4362575901) (lf 8412697199984778100822) (lf 4362575901) (lf 4362575901)) (node (lf 9076870067985174806694) (lf 6494001588452941152268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613)) (node (node (lf 10625612834976808796176) (lf 117653516124200) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768226848774) (lf 1130491477735243802) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811091) (lf 8781559990880253329434) (lf 811091) (lf 811091)) (lf 117657073008668)) (node (node (lf 90068884532267570048622602) (lf 8634103141776224976940) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 52232641372183) (lf 1130534360165761072) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105593) (lf 1044939578295517222) (lf 2105593) (lf 2105593)) (lf 1053942377691824182))) (node (node (node (lf 9740205152082650513412) (lf 1117019160754192486) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1499191) (lf 1053947873035190336) (lf 1499191) (lf 1499191)) (node (lf 15772459235) (lf 7453250292487068925960) (lf 15772459235) (lf 15772459235)) (node (lf 3424567) (lf 8560199086184591867974) (lf 3424567) (lf 3424567))) (node (node (lf 12416458889) (lf 1026938369496236060) (lf 12416458889) (lf 12416458889)) (node (lf 175926223011872) (lf 9150639029324633423974) (lf 175926223011872) (lf 175926223011872)) (node (lf 136355080093924) (lf 972881982512627724) (lf 136355080093924) (lf 136355080093924)) (lf 3359091)) (node (node (lf 12013887651) (lf 1117010363385823272) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745161) (lf 138001058627616) (lf 57730333745161) (lf 57730333745161)) (node (lf 958565) (lf 7969885240535582031904) (lf 958565) (lf 958565)) (lf 102258474024971)) (node (node (lf 1417261) (lf 9150449851752004452406) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061472918) (lf 1130534361507938372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3547567) (lf 999900283755282474) (lf 3547567) (lf 3547567)) (lf 105562176553024))) (node (node (node (lf 9887652997286160605194) (lf 864785690750451740) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 135801968320663) (lf 117653516222536) (lf 135801968320663) (lf 135801968320663)) (node (lf 107598678076771388835266596) (lf 882809989696618504) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211591)) (node (node (lf 119857371897994) (lf 94562832187432) (lf 119857371897994) (lf 119857371897994)) (node (lf 5033730115) (lf 1130522262853320712) (lf 5033730115) (lf 5033730115)) (node (lf 7315742821) (lf 909828289865531414) (lf 7315742821) (lf 7315742821)) (lf 3391869)) (node (node (lf 88858040197222780681601030) (lf 8633895976193365557292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832722117) (lf 1130525563267301412) (lf 14832722117) (lf 14832722117)) (node (lf 16577781943) (lf 7969786163542802956324) (lf 16577781943) (lf 16577781943)) (lf 125353654517800)) (node (node (lf 97318390292621) (lf 8412697182392592056374) (lf 97318390292621) (lf 97318390292621)) (node (lf 51133398212635) (lf 7453115184498247565320) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326223) (lf 1071957878195994672) (lf 3326223) (lf 3326223)) (lf 1116998268757737483)))) (node (node (node (node (lf 1138823) (lf 128652189450324) (lf 1138823) (lf 1138823)) (node (lf 16040452267) (lf 1053944574500208698) (lf 16040452267) (lf 16040452267)) (node (lf 6241820701) (lf 828750301493461000) (lf 6241820701) (lf 6241820701)) (node (lf 3195173) (lf 972886383511928902) (lf 3195173) (lf 3195173))) (node (node (lf 2214731785) (lf 102259413696540) (lf 2214731785) (lf 2214731785)) (node (lf 11584825526706189451290) (lf 1117021358502264904) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 135805324288199) (lf 8560199052099731406856) (lf 135805324288199) (lf 135805324288199)) (lf 3440987)) (node (node (lf 10671579287) (lf 1026922976333217832) (lf 10671579287) (lf 10671579287)) (node (lf 11953940559313576148996) (lf 1130493676490096662) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17248936113) (lf 104465953931290) (lf 17248936113) (lf 17248936113)) (lf 100059182235659)) (node (node (lf 57727649128485) (lf 1053936877918814252) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430134467) (lf 1130522265135022122) (lf 14430134467) (lf 14430134467)) (node (lf 893021) (lf 8781442903887011250214) (lf 893021) (lf 893021)) (lf 837769595577647158))) (node (node (node (lf 319495) (lf 1117012562409111563) (lf 319495) (lf 319495)) (node (lf 105564995961004) (lf 9150639005135377612858) (lf 105564995961004) (lf 105564995961004)) (node (lf 6376104025) (lf 7231871349203642138632) (lf 6376104025) (lf 6376104025)) (node (lf 3375405) (lf 1044943977952641094) (lf 3375405) (lf 3375405))) (node (node (lf 1319063) (lf 117653516124188) (lf 1319063) (lf 1319063)) (node (lf 106115691405471) (lf 9150611998930776129622) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731273498665) (lf 828755799320117260) (lf 57731273498665) (lf 57731273498665)) (lf 3359079)) (node (node (lf 2617548835) (lf 128649974579240) (lf 2617548835) (lf 2617548835)) (node (lf 126457193447558) (lf 1130500273828397082) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056439) (lf 7453232291282698944544) (lf 2056439) (lf 2056439)) (lf 125353654517788)) (node (node (lf 129204361732267) (lf 7084387493895012302902) (lf 129204361732267) (lf 129204361732267)) (node (lf 103367511405016791359471638) (lf 138003608961118) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3187075) (lf 7969903258232626429990) (lf 3187075) (lf 3187075)) (lf 102263910105146))) (node (node (node (lf 106507) (lf 102258474024988) (lf 106507) (lf 106507)) (node (lf 1396180759362289702) (lf 8486466149786613104704) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15504007363) (lf 855780695350837256) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 8560289158177139441734) (lf 3473723) (lf 3473723))) (node (node (lf 1269787) (lf 1035947767908483100) (lf 1269787) (lf 1269787)) (node (lf 106115691389089) (lf 1130485978969063432) (lf 106115691389089) (lf 106115691389089)) (node (lf 59930565173291) (lf 8560199054298754662412) (lf 59930565173291) (lf 59930565173291)) (lf 3506547)) (node (node (lf 55528357437477) (lf 1035953265466703912) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256455500754599946) (lf 1130514567882424352) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147495) (lf 6494001601647080685604) (lf 8121147495) (lf 8121147495)) (lf 105562444922920)) (node (node (lf 24741897609229) (lf 1026920777310076982) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106603593) (lf 1130534361642156102) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227913) (lf 8560172049193664806954) (lf 3227913) (lf 3227913)) (lf 105562445086784))) (node (node (node (lf 385041) (lf 981879282806915100) (lf 385041) (lf 385041)) (node (lf 9076626847213796245654) (lf 128649974677576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 127558718603460) (lf 999903580008464392) (lf 127558718603460) (lf 127558718603460)) (lf 3342663)) (node (node (lf 51129505521677) (lf 1026915279751708712) (lf 51129505521677) (lf 51129505521677)) (node (lf 13356277955) (lf 1130485979237498892) (lf 13356277955) (lf 13356277955)) (node (lf 1957999) (lf 909831588400414742) (lf 1957999) (lf 1957999)) (lf 3506557)) (node (node (lf 88859811120685952352403462) (lf 837764094328520748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1810573) (lf 1130500274633703462) (lf 1810573) (lf 1810573)) (node (lf 13872496543863466164312) (lf 909828290805055524) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 136348502523944)) (node (node (lf 96768634470540) (lf 9150611981338590085174) (lf 96768634470540) (lf 96768634470540)) (node (lf 12765570287955624935450) (lf 828744803935240200) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277079) (lf 7969885249331675054128) (lf 3277079) (lf 3277079)) (lf 117657073008712))))) (node (node (node (node (node (lf 155653) (lf 126453166161992) (lf 155653) (lf 155653)) (node (lf 3288719399) (lf 7896071256936496496698) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956933029675210) (lf 8191029983444245594120) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244315) (lf 118760007991384) (lf 3244315) (lf 3244315))) (node (node (lf 647215) (lf 837769590141796380) (lf 647215) (lf 647215)) (node (lf 12953526455) (lf 1053959967663112264) (lf 12953526455) (lf 12953526455)) (node (lf 61029942616103) (lf 7969876220142187741192) (lf 61029942616103) (lf 61029942616103)) (lf 3293515)) (node (node (lf 1302559) (lf 864791188308672552) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 1130500272888872972) (lf 14161600707) (lf 14161600707)) (node (lf 7449960495) (lf 855771900465643546) (lf 7449960495) (lf 7449960495)) (lf 3441023)) (node (node (lf 1035923583015338118) (lf 864785692092792876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 1130512369261789222) (lf 7449731147) (lf 7449731147)) (node (lf 136905775456473) (lf 7969885242734605287460) (lf 136905775456473) (lf 136905775456473)) (lf 837764098019508268))) (node (node (node (lf 1597603) (lf 1035945571099918422) (lf 1597603) (lf 1597603)) (node (lf 26941189365801) (lf 1053944574500307002) (lf 26941189365801) (lf 26941189365801)) (node (lf 778327) (lf 6125057697579801018376) (lf 778327) (lf 778327)) (node (lf 3260711) (lf 1044946176573243466) (lf 3260711) (lf 3260711))) (node (node (lf 5570224147) (lf 1053944574500093980) (lf 5570224147) (lf 5570224147)) (node (lf 1126004372998013082) (lf 1035947767908483156) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 131407143297191) (lf 7453160222693544607756) (lf 131407143297191) (lf 131407143297191)) (lf 3375457)) (node (node (lf 14966841503) (lf 963875879145439272) (lf 14966841503) (lf 14966841503)) (node (lf 56630151028807) (lf 138001461198870) (lf 56630151028807) (lf 56630151028807)) (node (lf 2105521) (lf 1044936278955327514) (lf 2105521) (lf 2105521)) (lf 105562444922908)) (node (node (lf 1400875) (lf 1116987273641623596) (lf 1400875) (lf 1400875)) (node (lf 12544308438262509879364) (lf 138001461411888) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056413) (lf 972878685722574886) (lf 2056413) (lf 2056413)) (lf 100064886947894))) (node (node (node (lf 1630343) (lf 1053967666459263076) (lf 1630343) (lf 1630343)) (node (lf 1466531) (lf 1035933474257174592) (lf 1466531) (lf 1466531)) (node (lf 1585318752055656480) (lf 8560036922513145774088) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3178801) (lf 7969885260326791331908) (lf 3178801) (lf 3178801))) (node (node (lf 12416458903) (lf 136347495497756) (lf 12416458903) (lf 12416458903)) (node (lf 864796144299327646) (lf 9150612001129799385178) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 66527500738601) (lf 104465953816588) (lf 66527500738601) (lf 66527500738601)) (lf 3457387)) (node (node (lf 11208532131) (lf 126450682986536) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 1130525562596212762) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056403) (lf 891813892027105312) (lf 2056403) (lf 2056403)) (lf 136347495137291)) (node (node (lf 129205167055019) (lf 864791188845625398) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211661586583) (lf 138002266832970) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260675) (lf 828759099868315690) (lf 3260675) (lf 3260675)) (lf 1026922976333217803))) (node (node (node (lf 1269899) (lf 119852807553052) (lf 1269899) (lf 1269899)) (node (lf 105015777091751) (lf 9150566950839874437184) (lf 105015777091751) (lf 105015777091751)) (node (lf 59930430972003) (lf 882806691161735176) (lf 59930430972003) (lf 59930430972003)) (node (lf 3408193) (lf 8781695132953935151192) (lf 3408193) (lf 3408193))) (node (node (lf 50031738740763) (lf 1117018059967332380) (lf 50031738740763) (lf 50031738740763)) (node (lf 869299194036617376) (lf 1130496974085505032) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13355938164705535279146) (lf 828753600967917590) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3449251)) (node (node (lf 15369281699) (lf 1117021358502264872) (lf 15369281699) (lf 15369281699)) (node (lf 15772246211) (lf 1130496975964553252) (lf 15772246211) (lf 15772246211)) (node (lf 974903) (lf 8560036937906308562980) (lf 974903) (lf 974903)) (lf 117656804573224)) (node (node (lf 59926672416781) (lf 1026920777310175286) (lf 59926672416781) (lf 59926672416781)) (node (lf 5973385289) (lf 1130531064717836382) (lf 5973385289) (lf 5973385289)) (node (lf 3260685) (lf 104465954111536) (lf 3260685) (lf 3260685)) (lf 1026926274868150283)))) (node (node (node (node (lf 155659) (lf 117656804573268) (lf 155659) (lf 155659)) (node (lf 7449468967) (lf 8633941019886220738618) (lf 7449468967) (lf 7449468967)) (node (lf 9224371956382669815962) (lf 855768600722751496) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391773) (lf 891820490707484740) (lf 3391773) (lf 3391773))) (node (node (lf 1302663) (lf 963870381587218460) (lf 1302663) (lf 1302663)) (node (lf 16711688377) (lf 1053962166686400584) (lf 16711688377) (lf 16711688377)) (node (lf 108203214755541699262988326) (lf 7453376393276635529224) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424597)) (node (node (lf 2080595991) (lf 1026920777309929512) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 1130512367516958732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040943791) (lf 828753601236353050) (lf 16040943791) (lf 16040943791)) (lf 9060024331)) (node (node (lf 26940786663461) (lf 8486367059599694495788) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 1130534359494672422) (lf 1728595) (lf 1728595)) (node (lf 1153058410315186360) (lf 7305676356389798494246) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 94567328809004))) (node (node (node (lf 4630585349) (lf 1117010364661170262) (lf 4630585349) (lf 4630585349)) (node (lf 35737416572945) (lf 8634040099078023069754) (lf 35737416572945) (lf 35737416572945)) (node (lf 6376087583) (lf 7453223270889304653832) (lf 6376087583) (lf 6376087583)) (node (lf 3457321) (lf 1044957171689521246) (lf 3457321) (lf 3457321))) (node (node (lf 10256777031044682629126) (lf 963875879145439260) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094124077) (lf 1053968763756265556) (lf 4094124077) (lf 4094124077)) (node (lf 8781695141208057757862) (lf 828752500785184780) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3514795)) (node (node (lf 2214846493) (lf 1053947873035026472) (lf 2214846493) (lf 2214846493)) (node (lf 56630687883331) (lf 1130525562327777302) (lf 56630687883331) (lf 56630687883331)) (node (lf 974947) (lf 7969885237237047148570) (lf 974947) (lf 974947)) (lf 5637373963)) (node (node (lf 58827831861283) (lf 8486484153190006341676) (lf 58827831861283) (lf 58827831861283)) (node (lf 52232775720983) (lf 1130522265537675312) (lf 52232775720983) (lf 52232775720983)) (node (lf 25636552814) (lf 891817190964641830) (lf 25636552814) (lf 25636552814)) (lf 1026920777309929479))) (node (node (node (lf 9740061023700435124228) (lf 1053968765970890854) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1466533) (lf 981890277923520576) (lf 1466533) (lf 1466533)) (node (lf 7181475939) (lf 855777396815904776) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 8560289157077627813956) (lf 3309873) (lf 3309873))) (node (node (lf 1515657) (lf 126450682986524) (lf 1515657) (lf 1515657)) (node (lf 1581121) (lf 8634112179761805312100) (lf 1581121) (lf 1581121)) (node (lf 136904835916005) (lf 972878683977744396) (lf 136904835916005) (lf 136904835916005)) (lf 3309935)) (node (node (lf 11476983971) (lf 1026938369496236072) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 1130494776672829472) (lf 57730333745221) (lf 57730333745221)) (node (lf 1728691) (lf 972881983854805024) (lf 1728691) (lf 1728691)) (lf 94567328481320)) (node (node (lf 8633913991695816810634) (lf 8412580088802280210486) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8191327264458147414166) (lf 138004682752110) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3350935) (lf 104465954062378) (lf 3350935) (lf 3350935)) (lf 1053944576715079738))) (node (node (node (lf 80999653353768227677749252) (lf 136347495235612) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015642742935) (lf 8634112159970596012096) (lf 105015642742935) (lf 105015642742935)) (node (lf 107598678076773038304280644) (lf 999900281473581064) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3547567)) (node (node (lf 85232590957989897410068490) (lf 819749693805658152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1153027619828400288) (lf 1130511267736879112) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1126030764498763946) (lf 7453277321781414592534) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 3187075)) (node (node (lf 30239321546787) (lf 8043600165833586163756) (lf 30239321546787) (lf 30239321546787)) (node (lf 1663173) (lf 1130511269615927332) (lf 1663173) (lf 1663173)) (node (lf 16712130775) (lf 7969759141945038684196) (lf 16712130775) (lf 16712130775)) (lf 125351036780551)) (node (node (lf 90673421238057828838834188) (lf 8043744286519220420662) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16711885015) (lf 6493884492663606050824) (lf 16711885015) (lf 16711885015)) (node (lf 3244303) (lf 972878686393663536) (lf 3244303) (lf 3244303)) (lf 1053947875249963072)))) (node (node (node (node (lf 548883) (lf 125353654517844) (lf 548883) (lf 548883)) (node (lf 16040468655) (lf 981886979388538938) (lf 16040468655) (lf 16040468655)) (node (lf 6241869853) (lf 8191047997842755108872) (lf 6241869853) (lf 6241869853)) (node (lf 3244321) (lf 1044942878038360132) (lf 3244321) (lf 3244321))) (node (node (lf 1140957193) (lf 1053942375476805660) (lf 1140957193) (lf 1140957193)) (node (lf 1414163272303001642) (lf 1117018059967332424) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 135805726957799) (lf 8781541966586139164680) (lf 135805726957799) (lf 135805726957799)) (lf 3490135)) (node (node (lf 10805829783) (lf 102259413696552) (lf 10805829783) (lf 10805829783)) (node (lf 46734143692805) (lf 1130534357749841932) (lf 46734143692805) (lf 46734143692805)) (node (lf 1958121) (lf 7453250302382673575962) (lf 1958121) (lf 1958121)) (lf 9328459804)) (node (node (lf 57727649128487) (lf 963864884029227052) (lf 57727649128487) (lf 57727649128487)) (node (lf 5704933395) (lf 1130511270018580522) (lf 5704933395) (lf 5704933395)) (node (lf 2056427) (lf 7453277330577507614758) (lf 2056427) (lf 2056427)) (lf 1053936880133685292))) (node (node (node (lf 1105927) (lf 1035947770391609434) (lf 1105927) (lf 1105927)) (node (lf 11879702701) (lf 8634058113476532584506) (lf 11879702701) (lf 11879702701)) (node (lf 14967062686) (lf 6494001586253917896712) (lf 14967062686) (lf 14967062686)) (node (lf 3260715) (lf 1044942878441013316) (lf 3260715) (lf 3260715))) (node (node (lf 14429905047) (lf 1053947873035026460) (lf 14429905047) (lf 14429905047)) (node (lf 4094009373) (lf 8486484176279750525014) (lf 4094009373) (lf 4094009373)) (node (lf 1908841) (lf 828753600296828940) (lf 1908841) (lf 1908841)) (lf 3457381)) (node (node (lf 12953329823) (lf 119852807815208) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821735768159698950) (lf 1130493676758532122) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811059) (lf 7453223284083444187168) (lf 811059) (lf 811059)) (lf 119852807454731)) (node (node (lf 90068884532266470469812234) (lf 9150611975841031946284) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 65426780905495) (lf 16845881528) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018049) (lf 7453367402570055188518) (lf 17249018049) (lf 17249018049)) (lf 1116992772475125814))) (node (node (node (lf 9740205152083120300038) (lf 1117021359777448042) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 30239992635415) (lf 1116998268757901376) (lf 30239992635415) (lf 30239992635415)) (node (lf 15369789635) (lf 8191120055436793167880) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 8781560015069509140550) (lf 3522871) (lf 3522871))) (node (node (lf 14564139169) (lf 1035945568885194780) (lf 14564139169) (lf 14564139169)) (node (lf 1441187618913386528) (lf 137998776573974) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1925227) (lf 7453367388276404027404) (lf 1925227) (lf 1925227)) (lf 3391859)) (node (node (lf 15235113123) (lf 1035947767908483112) (lf 15235113123) (lf 15235113123)) (node (lf 12101532535098123517960) (lf 138001461280800) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 958549) (lf 8560181050895361425440) (lf 958549) (lf 958549)) (lf 102263909990440)) (node (node (lf 26941055131685) (lf 100061195862070) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076798001593970114710) (lf 1130514570432561222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3383707) (lf 1044936280029069354) (lf 3383707) (lf 3383707)) (lf 105557948629003))) (node (node (node (lf 11543879818) (lf 94562832187420) (lf 11543879818) (lf 11543879818)) (node (lf 7010591510958326464662) (lf 119852807913544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 128108474425509) (lf 891817188951375880) (lf 128108474425509) (lf 128108474425509)) (lf 3227975)) (node (node (lf 119859250946186) (lf 94563637493800) (lf 119859250946186) (lf 119859250946186)) (node (lf 5033746499) (lf 1130525561388253192) (lf 5033746499) (lf 5033746499)) (node (lf 7315742765) (lf 972878684648833046) (lf 7315742765) (lf 7315742765)) (lf 3416479)) (node (node (lf 88859811084653856798556166) (lf 9150404810258172526636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624713357) (lf 1130531060825522212) (lf 13624713357) (lf 13624713357)) (node (lf 16577650871) (lf 8560081973902582349860) (lf 16577650871) (lf 16577650871)) (lf 126452897726504)) (node (node (lf 95119232770189) (lf 8634058111277509328950) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232909840411) (lf 7969624018563054534664) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 909831590145245232) (lf 3162391) (lf 3162391)) (lf 1116998270033264704)))) (node (node (node (node (lf 1335431) (lf 136348502523988) (lf 1335431) (lf 1335431)) (node (lf 12819226791) (lf 1116994970222919738) (lf 12819226791) (lf 12819226791)) (node (lf 1810651) (lf 7305631303900850290696) (lf 1810651) (lf 1810651)) (node (lf 3227941) (lf 999907981276201030) (lf 3227941) (lf 3227941))) (node (node (lf 3288473609) (lf 102260219002908) (lf 3288473609) (lf 3288473609)) (node (lf 105015911276715) (lf 1035945568885194836) (lf 105015911276715) (lf 105015911276715)) (node (lf 128108608413863) (lf 8560262102494514708488) (lf 128108608413863) (lf 128108608413863)) (lf 3473755)) (node (node (lf 12819095707) (lf 1053944574500093992) (lf 12819095707) (lf 12819095707)) (node (lf 15369543875) (lf 1130494776001740822) (lf 15369543875) (lf 15369543875)) (node (lf 1958065) (lf 882806692369694746) (lf 1958065) (lf 1958065)) (lf 100064886702108)) (node (node (lf 57727112224777) (lf 1116987273641525292) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698569923) (lf 1130525563669954602) (lf 14698569923) (lf 14698569923)) (node (lf 892989) (lf 104465954029606) (lf 892989) (lf 892989)) (lf 864791188308672523))) (node (node (node (lf 581639) (lf 1117012563684425818) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 105558754000960) (lf 3959873587) (lf 3959873587)) (node (lf 6376103969) (lf 7305658325498614562824) (lf 6376103969) (lf 6376103969)) (node (lf 3391789) (lf 1071965575716913222) (lf 3391789) (lf 3391789))) (node (node (lf 1237129) (lf 119852807815196) (lf 1237129) (lf 1237129)) (node (lf 105015911309487) (lf 8634112172065223917654) (lf 105015911309487) (lf 105015911309487)) (node (lf 66527500755017) (lf 7453250294686092181516) (lf 66527500755017) (lf 66527500755017)) (lf 3457383)) (node (node (lf 2885984291) (lf 136347495497768) (lf 2885984291) (lf 2885984291)) (node (lf 126458200121478) (lf 138001058578458) (lf 126458200121478) (lf 126458200121478)) (node (lf 2023651) (lf 7453250305681208459296) (lf 2023651) (lf 2023651)) (lf 126450682527755)) (node (node (lf 102815948431523) (lf 837769591081353270) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311441748167) (lf 138004280049768) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 8191264187117543702566) (lf 3195139) (lf 3195139)) (lf 102260219002891))) (node (node (node (lf 221195) (lf 105557411561500) (lf 221195) (lf 221195)) (node (lf 1396180759362289686) (lf 9150548936441364922432) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 15504007331) (lf 7453277314084833198088) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 8781695123058330501190) (lf 3506491) (lf 3506491))) (node (node (lf 32437673631771) (lf 1053962166686400540) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691323553) (lf 1130488177992351752) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930564976683) (lf 828747003898052630) (lf 59930564976683) (lf 59930564976683)) (lf 3252619)) (node (node (lf 10773096719422698307588) (lf 1053967664244621352) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12175328513094792527882) (lf 1130525562998865952) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147479) (lf 828753601907441700) (lf 8121147479) (lf 8121147479)) (lf 9060286504)) (node (node (lf 59926403964965) (lf 1035927976699035702) (lf 59926403964965) (lf 59926403964965)) (node (lf 66526426882133) (lf 1130525565817438282) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293449) (lf 7453376411968333201450) (lf 3293449) (lf 3293449)) (lf 963875882433953856))) (node (node (node (lf 253963) (lf 1026915279751708700) (lf 253963) (lf 253963)) (node (lf 9076653869361651826838) (lf 136347495596104) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 127558718603428) (lf 1044939576282251272) (lf 127558718603428) (lf 127558718603428)) (lf 3490121)) (node (node (lf 10478164998020239958042) (lf 1035922479140667432) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 13624713411) (lf 1130493675819008012) (lf 13624713411) (lf 13624713411)) (node (lf 7449960551) (lf 7453367393773962166294) (lf 7449960551) (lf 7449960551)) (lf 3539325)) (node (node (lf 100617059360931) (lf 8043618180232095678508) (lf 100617059360931) (lf 100617059360931)) (node (lf 14832672909) (lf 101166210785318) (lf 14832672909) (lf 14832672909)) (node (lf 1693419988264583272) (lf 1044936279626416164) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 136348770959400)) (node (node (lf 95119165653132) (lf 9150620988537844842550) (lf 95119165653132) (lf 95119165653132)) (node (lf 12765561280206010400794) (lf 855766401699463176) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293463) (lf 8560262124484747264048) (lf 3293463) (lf 3293463)) (lf 119856096297032))))) (node (node (node (node (node (lf 286725) (lf 128652189450312) (lf 286725) (lf 286725)) (node (lf 7449485359) (lf 8043645209526441345082) (lf 7449485359) (lf 7449485359)) (node (lf 9224371956933029675162) (lf 6125012661583527231496) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277083) (lf 122058542874718) (lf 3277083) (lf 3277083))) (node (node (lf 81605370723245044590002182) (lf 864791188308672540) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 136902151184567) (lf 1117010363385823304) (lf 136902151184567) (lf 136902151184567)) (node (lf 57731273252903) (lf 8191237149027105013768) (lf 57731273252903) (lf 57731273252903)) (lf 3342667)) (node (node (lf 2214846491) (lf 100060390408232) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 138001058463756) (lf 15235342531) (lf 15235342531)) (node (lf 7449927759) (lf 7453205266386399789082) (lf 7449927759) (lf 7449927759)) (lf 3473791)) (node (node (lf 1035927981061849222) (lf 7896071249239915102252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 1130514568285077542) (lf 6375989319) (lf 6375989319)) (node (lf 141303956185305) (lf 8560199067492894195748) (lf 141303956185305) (lf 141303956185305)) (lf 864785690750451723))) (node (node (node (lf 106663500660870) (lf 1035945568885194763) (lf 106663500660870) (lf 106663500660870)) (node (lf 35737416622121) (lf 1116994970223018042) (lf 35737416622121) (lf 35737416622121)) (node (lf 778319) (lf 6272631650169745866760) (lf 778319) (lf 778319)) (node (lf 3309863) (lf 999917876880851032) (lf 3309863) (lf 3309863))) (node (node (lf 5570256915) (lf 1116994970222805020) (lf 5570256915) (lf 5570256915)) (node (lf 1126002723126591642) (lf 1117012562409111636) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 135805189808295) (lf 828747003226963980) (lf 135805189808295) (lf 135805189808295)) (lf 3408225)) (node (node (lf 8191210140627843104918) (lf 981890277923356712) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630687899719) (lf 1130511268676403222) (lf 56630687899719) (lf 56630687899719)) (node (lf 140753462165680) (lf 909831588668850202) (lf 140753462165680) (lf 140753462165680)) (lf 9060286492)) (node (node (lf 58827831877675) (lf 8412679162496524402732) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544308438262711230532) (lf 1130511270421233712) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2105565) (lf 999900283486847014) (lf 2105565) (lf 2105565)) (lf 963870384875814966))) (node (node (node (lf 1122313) (lf 1117018060974129252) (lf 1122313) (lf 1122313)) (node (lf 12550856883) (lf 1053947873035092032) (lf 12550856883) (lf 12550856883)) (node (lf 193520221224992) (lf 8781397851398063046664) (lf 193520221224992) (lf 193520221224992)) (node (lf 3211569) (lf 8560181070686570725444) (lf 3211569) (lf 3211569))) (node (node (lf 1319049) (lf 117653516222492) (lf 1319049) (lf 1319049)) (node (lf 864796144299262110) (lf 8634112174264247173210) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731139051561) (lf 882806691430170636) (lf 57731139051561) (lf 57731139051561)) (lf 3195245)) (node (node (lf 11476967587) (lf 128649974677544) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745223) (lf 1130531060154433562) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056371) (lf 909828290536620064) (lf 2056371) (lf 2056371)) (lf 136348770959388)) (node (node (lf 129205167022243) (lf 864791189650931766) (lf 129205167022243) (lf 129205167022243)) (node (lf 135804653068487) (lf 138003206357080) (lf 135804653068487) (lf 135804653068487)) (node (lf 3285391) (lf 855780697632538666) (lf 3285391) (lf 3285391)) (lf 1026922978950807610))) (node (node (node (lf 1400971) (lf 125351036780572) (lf 1400971) (lf 1400971)) (node (lf 105015777091735) (lf 8486529200181396406336) (lf 105015777091735) (lf 105015777091735)) (node (lf 57731139264581) (lf 891813890416492552) (lf 57731139264581) (lf 57731139264581)) (lf 3440961)) (node (node (lf 50031738707987) (lf 1053968763756265500) (lf 50031738707987) (lf 50031738707987)) (node (lf 1153027620231119024) (lf 1130500272620437512) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13355929156955920744490) (lf 7453232285785140805654) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3473785)) (node (node (lf 15369347237) (lf 7084369473998944649260) (lf 15369347237) (lf 15369347237)) (node (lf 15772377291) (lf 1130500274499485732) (lf 15772377291) (lf 15772377291)) (node (lf 7986798647) (lf 6494019616045590200356) (lf 7986798647) (lf 7986798647)) (lf 117657073008680)) (node (node (lf 90671650296583557193433100) (lf 1035927976699134006) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8120901717) (lf 1130534363252768862) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 882806693846089776) (lf 3293453) (lf 3293453)) (lf 1026926277485690944)))) (node (node (node (node (lf 286731) (lf 117657073008724) (lf 286731) (lf 286731)) (node (lf 11879702699) (lf 9150449853951027707962) (lf 11879702699) (lf 11879702699)) (node (lf 1810525) (lf 7231817306008113594376) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 909834889216999492) (lf 3490077) (lf 3490077))) (node (node (lf 1433735) (lf 981884780365135900) (lf 1433735) (lf 1433735)) (node (lf 2039993) (lf 1117012562409111624) (lf 2039993) (lf 2039993)) (node (lf 131407277777123) (lf 7969885227341442498568) (lf 131407277777123) (lf 131407277777123)) (lf 3490133)) (node (node (lf 6375596059) (lf 1035927976698888232) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 1130514566540247052) (lf 1613893) (lf 1613893)) (node (lf 16040911023) (lf 7453232287984164061210) (lf 16040911023) (lf 16040911023)) (lf 136348502523915)) (node (node (lf 22542605918217) (lf 8633941012189639344172) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839167571) (lf 1130500274902138922) (lf 5839167571) (lf 5839167571)) (node (lf 1153058410315055288) (lf 7453250308979743342630) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 981879282806915083))) (node (node (node (lf 2483134469) (lf 1026940568519524363) (lf 2483134469) (lf 2483134469)) (node (lf 91880723694654925561987088) (lf 9150548933142830039098) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610245099679) (lf 7969732104954111623176) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162411) (lf 1071978769453793374) (lf 3162411) (lf 3162411))) (node (node (lf 10256777044239291965446) (lf 981890277923356700) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094124061) (lf 1117019159478976596) (lf 4094124061) (lf 4094124061)) (node (lf 9076843046387410583718) (lf 7453223273088327909388) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375461)) (node (node (lf 35736342732817) (lf 1116998268757737512) (lf 35736342732817) (lf 35736342732817)) (node (lf 98530627489893313900199942) (lf 1130531059885998102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974931) (lf 8191264180520473935898) (lf 974931) (lf 974931)) (lf 9328820252)) (node (node (lf 90067113590792198824411146) (lf 8634058105779951190060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48934106488855) (lf 1130525564072607792) (lf 48934106488855) (lf 48934106488855)) (node (lf 25636552798) (lf 909831589474156582) (lf 25636552798) (lf 25636552798)) (lf 1026920779927552054))) (node (node (node (lf 9740205138888510980100) (lf 1117019160485757030) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515685) (lf 1026926274868314176) (lf 1515685) (lf 1515685)) (node (lf 7181492323) (lf 7231889363602151653384) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 8781695121958818873412) (lf 3359031) (lf 3359031))) (node (node (lf 1777801) (lf 128649974677532) (lf 1777801) (lf 1777801)) (node (lf 1441187618913386528) (lf 9150621013826612281444) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 16712016103) (lf 1044936278015803404) (lf 16712016103) (lf 16712016103)) (lf 3342703)) (node (node (lf 12013854883) (lf 1035945568885194792) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 1130496975696117792) (lf 48933166948361) (lf 48933166948361)) (node (lf 1126035161941164210) (lf 7453367399271520305184) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 100059182333963)) (node (node (lf 8633913990596238000266) (lf 8486367065097252634678) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9076798002144061571222) (lf 1130512371275055172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3449251) (lf 891813892698193962) (lf 3449251) (lf 3449251)) (lf 1116994970222805003))) (node (node (node (lf 9887580933094851559428) (lf 819749693805658140) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135802505322663) (lf 9150620994035402981440) (lf 135802505322663) (lf 135802505322663)) (node (lf 107598678076773038304280612) (lf 1044936277747367944) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195205)) (node (node (lf 120409073901723) (lf 837764092583575592) (lf 120409073901723) (lf 120409073901723)) (node (lf 1597507) (lf 1130512367248523272) (lf 1597507) (lf 1597507)) (node (lf 1126030764498567338) (lf 882806692101259286) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3219847)) (node (node (lf 30239724216359) (lf 8412535047308448284716) (lf 30239724216359) (lf 30239724216359)) (node (lf 1810635) (lf 1130512369127571492) (lf 1810635) (lf 1810635)) (node (lf 16712130743) (lf 828759099465662500) (lf 16712130743) (lf 16712130743)) (lf 125353386082344)) (node (node (lf 90673421238059478307602444) (lf 8486466144289054965814) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16644776150) (lf 828739306377019400) (lf 16644776150) (lf 16644776150)) (node (lf 3260687) (lf 999900284157935664) (lf 3260687) (lf 3260687)) (lf 1116998268757737479)))) (node (node (node (node (lf 548899) (lf 126452897726548) (lf 548899) (lf 548899)) (node (lf 11745452199) (lf 1026922976333332538) (lf 11745452199) (lf 11745452199)) (node (lf 761941) (lf 8559982879317617229832) (lf 761941) (lf 761941)) (node (lf 3277089) (lf 1071964475802632260) (lf 3277089) (lf 3277089))) (node (node (lf 2214731789) (lf 1116992771199516700) (lf 2214731789) (lf 2214731789)) (node (lf 1414163272303001626) (lf 1053968763756265544) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 131407277777095) (lf 7969903241739952013320) (lf 131407277777095) (lf 131407277777095)) (lf 3359067)) (node (node (lf 12819112095) (lf 102260219002920) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021381) (lf 1130488178931875862) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040927409) (lf 8191120065332397817882) (lf 16040927409) (lf 16040927409)) (lf 94560953008139)) (node (node (lf 57727112241161) (lf 1026915279751938092) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107619411) (lf 1130512369530224682) (lf 6107619411) (lf 6107619411)) (node (lf 2056411) (lf 7969786164642314584102) (lf 2056411) (lf 2056411)) (lf 1116987274916986924))) (node (node (node (lf 73735) (lf 1053962166686400523) (lf 73735) (lf 73735)) (node (lf 12953460911) (lf 9150611983537613340730) (lf 12953460911) (lf 12953460911)) (node (lf 14967029918) (lf 828753600028393480) (lf 14967029918) (lf 14967029918)) (node (lf 3309867) (lf 909835989131280454) (lf 3309867) (lf 3309867))) (node (node (lf 118209782210711) (lf 1116998268757737500) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115691405495) (lf 8634058128869695373398) (lf 106115691405495) (lf 106115691405495)) (node (lf 66527500755045) (lf 855775198061051916) (lf 66527500755045) (lf 66527500755045)) (lf 3506533)) (node (node (lf 12886220958) (lf 125351037042728) (lf 12886220958) (lf 12886220958)) (node (lf 127008023044291) (lf 1130494776270176282) (lf 127008023044291) (lf 127008023044291)) (node (lf 679987) (lf 828753601639006240) (lf 679987) (lf 679987)) (lf 119856096296988)) (node (node (lf 90068884532267569981440010) (lf 9150620983040286703660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 103367511432038939215151174) (lf 138001998348358) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105537) (lf 7453376409769309945894) (lf 2105537) (lf 2105537)) (lf 864793387331960843))) (node (node (node (lf 1122438) (lf 94560953106460) (lf 1122438) (lf 1122438)) (node (lf 65424633159703) (lf 8043744292016778559552) (lf 65424633159703) (lf 65424633159703)) (node (lf 15369789603) (lf 8560054936911655288840) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 8191327255104513048646) (lf 3359035) (lf 3359035))) (node (node (lf 14564139145) (lf 1053959967663112220) (lf 14564139145) (lf 14564139145)) (node (lf 1441187618913386528) (lf 16845881461) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 61030211084331) (lf 7453376395475658784780) (lf 61030211084331) (lf 61030211084331)) (lf 3424627)) (node (node (lf 8338730055520019054755) (lf 1053962166686400552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1130511269347491872) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 8560199065293870940192) (lf 2023543) (lf 2023543)) (lf 105562176487464)) (node (node (lf 26941055131661) (lf 963870381587365942) (lf 26941055131661) (lf 26941055131661)) (node (lf 1777753) (lf 1130525565549002822) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 1071957877793341482) (lf 3178761) (lf 3178761)) (lf 105562444988480))) (node (node (node (lf 139275) (lf 94563637493788) (lf 139275) (lf 139275)) (node (lf 9076653869361651925158) (lf 125351037141064) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 125909316706469) (lf 909831587460890632) (lf 125909316706469) (lf 125909316706469)) (lf 3260743)) (node (node (lf 981886983952621706) (lf 963864884028997672) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 5570650179) (lf 1130531058946473992) (lf 5570650179) (lf 5570650179)) (node (lf 7315693613) (lf 999900282413105174) (lf 7315693613) (lf 7315693613)) (lf 3441021)) (node (node (lf 88859811120682653817520134) (lf 7084387488397454164012) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1810629) (lf 1130534359360454692) (lf 1810629) (lf 1810629)) (node (lf 1117028512710705334) (lf 104465954013220) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 126453166161960)) (node (node (lf 97318390243469) (lf 9150566945342316298294) (lf 97318390243469) (lf 97318390243469)) (node (lf 12765570287955625001034) (lf 5682272789415183171592) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211543) (lf 7453367408067613327408) (lf 3211543) (lf 3211543)) (lf 9060384840)))) (node (node (node (node (lf 1597575) (lf 136348770959444) (lf 1597575) (lf 1597575)) (node (lf 16040452263) (lf 963872580610719802) (lf 16040452263) (lf 16040452263)) (node (lf 1826911) (lf 7453205256490795139080) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 1044943977549987910) (lf 3162407) (lf 3162407))) (node (node (lf 3288604689) (lf 963872580610506780) (lf 3288604689) (lf 3288604689)) (node (lf 105015911211163) (lf 1053959967663112276) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407143526599) (lf 8560289124092278980616) (lf 131407143526599) (lf 131407143526599)) (lf 3490139)) (node (node (lf 14966579355) (lf 1116994970222805032) (lf 14966579355) (lf 14966579355)) (node (lf 15302435010) (lf 1130496975025029142) (lf 15302435010) (lf 15302435010)) (node (lf 2105577) (lf 891813891624452122) (lf 2105577) (lf 2105577)) (lf 102258473926667)) (node (node (lf 57727649128457) (lf 963864884029325356) (lf 57727649128457) (lf 57727649128457)) (node (lf 119861130453186) (lf 1130531061228175402) (lf 119861130453186) (lf 119861130453186)) (node (lf 761917) (lf 882806693175001126) (lf 761917) (lf 761917)) (lf 864791193341919286))) (node (node (node (lf 1122439) (lf 1035953267681312868) (lf 1122439) (lf 1122439)) (node (lf 3691405331) (lf 963875879145504832) (lf 3691405331) (lf 3691405331)) (node (lf 6376071201) (lf 7453232278088559411208) (lf 6376071201) (lf 6376071201)) (node (lf 3440941) (lf 1044946176975896650) (lf 3440941) (lf 3440941))) (node (node (lf 1515671) (lf 125351037042716) (lf 1515671) (lf 1515671)) (node (lf 105015911309471) (lf 9150621006130030886998) (lf 105015911309471) (lf 105015911309471)) (node (lf 66527500754985) (lf 7969759128750899150860) (lf 66527500754985) (lf 66527500754985)) (lf 3359083)) (node (node (lf 2886000675) (lf 117653516222504) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575395639430) (lf 138001461231642) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2023635) (lf 7453277327278972731424) (lf 2023635) (lf 2023635)) (lf 128649974218763)) (node (node (lf 129204227498147) (lf 837769591886659638) (lf 129204227498147) (lf 129204227498147)) (node (lf 122610110881991) (lf 138004682702958) (lf 122610110881991) (lf 122610110881991)) (node (lf 3219847) (lf 8560199068592405823526) (lf 3219847) (lf 3219847)) (lf 102263910203450))) (node (node (node (lf 352267) (lf 4832165916) (lf 352267) (lf 352267)) (node (lf 11437512780695877238806) (lf 8412697187890150195264) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15772442819) (lf 7969786148149640167432) (lf 15772442819) (lf 15772442819)) (node (lf 3522875) (lf 8560262138778398425162) (lf 3522875) (lf 3522875))) (node (node (lf 32437539397651) (lf 1117012562409111580) (lf 32437539397651) (lf 32437539397651)) (node (lf 141300197744817) (lf 1130491476527284232) (lf 141300197744817) (lf 141300197744817)) (node (lf 61030076604459) (lf 7453205264187376533526) (lf 61030076604459) (lf 61030076604459)) (lf 3375481)) (node (node (lf 88255274378863047984037892) (lf 1117018059967332392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328519692063694858) (lf 1130531060557086752) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8121147447) (lf 7305658340891777351716) (lf 8121147447) (lf 8121147447)) (lf 9328721960)) (node (node (lf 33538124898317) (lf 1053942375476953142) (lf 33538124898317) (lf 33538124898317)) (node (lf 5973401673) (lf 1130531063375659082) (lf 5973401673) (lf 5973401673)) (node (lf 3178765) (lf 8560181056392919564330) (lf 3178765) (lf 3178765)) (lf 981890277923356679))) (node (node (node (lf 385035) (lf 1035922479140667420) (lf 385035) (lf 385035)) (node (lf 12953526455) (lf 981902372551442504) (lf 12953526455) (lf 12953526455)) (node (lf 125909249589412) (lf 1071961174046523400) (lf 125909249589412) (lf 125909249589412)) (lf 3162443)) (node (node (lf 85837127663781805736280076) (lf 1053936877918584872) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14161584323) (lf 747674511809495052) (lf 14161584323) (lf 14161584323)) (node (lf 61030076833871) (lf 7969876227838769135638) (lf 61030076833871) (lf 61030076833871)) (lf 3359103)) (node (node (lf 127005875298467) (lf 8633913990591875072044) (lf 127005875298467) (lf 127005875298467)) (node (lf 120959836651660) (lf 138001058676774) (lf 120959836651660) (lf 120959836651660)) (node (lf 1693419988264583256) (lf 909831589339938852) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 819749699509993516)) (node (node (lf 96768634421388) (lf 9150639002936354357302) (lf 96768634421388) (lf 96768634421388)) (node (lf 122610379350171) (lf 7231799291609604079624) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326231) (lf 107764891713604) (lf 3326231) (lf 3326231)) (lf 125353654517832))))) (node (node (node (node (node (lf 548869) (lf 136348502523976) (lf 548869) (lf 548869)) (node (lf 3154468903) (lf 8412580091001303466042) (lf 3154468903) (lf 3154468903)) (node (lf 9224371956933029609626) (lf 6272586614173472079880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293467) (lf 127556101013608) (lf 3293467) (lf 3293467))) (node (node (lf 1302667) (lf 100060390408220) (lf 1302667) (lf 1302667)) (node (lf 16711622839) (lf 1026940568519524424) (lf 16711622839) (lf 16711622839)) (node (lf 61029808136231) (lf 8560172030501967134728) (lf 61029808136231) (lf 61029808136231)) (lf 3375445)) (node (node (lf 2214846487) (lf 100061195714600) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 138001461116940) (lf 14161633475) (lf 14161633475)) (node (lf 13503516619794991923246) (lf 828752501724708890) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506559)) (node (node (lf 1035927981531652230) (lf 8043645201829859950636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 1130525563401519142) (lf 7449731143) (lf 7449731143)) (node (lf 136904835801273) (lf 6494019617145101828134) (lf 136904835801273) (lf 136904835801273)) (lf 94567328710700))) (node (node (node (lf 872488965) (lf 1035945571368353878) (lf 872488965) (lf 872488965)) (node (lf 35737416605737) (lf 8412679170193105797178) (lf 35737416605737) (lf 35737416605737)) (node (lf 778271) (lf 6493992579054663139336) (lf 778271) (lf 778271)) (node (lf 3326247) (lf 1044953873154637912) (lf 3326247) (lf 3326247))) (node (node (lf 1237015) (lf 105557948629020) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 1053967664244621396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870068535266394310) (lf 7453178237092054122508) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440993)) (node (node (lf 1318945) (lf 1026926274868150312) (lf 1318945) (lf 1318945)) (node (lf 47834057990211) (lf 1130512368188047382) (lf 47834057990211) (lf 47834057990211)) (node (lf 974965) (lf 972881983452151834) (lf 974965) (lf 974965)) (lf 9328721948)) (node (node (lf 32438747488291) (lf 8486466138791496826924) (lf 32438747488291) (lf 32438747488291)) (node (lf 1761367) (lf 1130512369932877872) (lf 1761367) (lf 1761367)) (node (lf 17181917404) (lf 1044936279760633894) (lf 17181917404) (lf 17181917404)) (lf 963870385144250422))) (node (node (node (lf 40134925950981) (lf 1117018061242564708) (lf 40134925950981) (lf 40134925950981)) (node (lf 12282388643) (lf 1116998268757803072) (lf 12282388643) (lf 12282388643)) (node (lf 1859683) (lf 6494019600652427411464) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 8560199085085080240196) (lf 3244337) (lf 3244337))) (node (node (lf 1515681) (lf 119852807913500) (lf 1515681) (lf 1515681)) (node (lf 864796144030826654) (lf 9150621008329054142554) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 66527500509225) (lf 891813890684928012) (lf 66527500509225) (lf 66527500509225)) (lf 3244399)) (node (node (lf 12013838499) (lf 136347495596072) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 1130534358689366042) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859795) (lf 972878685319921696) (lf 1859795) (lf 1859795)) (lf 94560953106439)) (node (node (lf 6862972516324592599178) (lf 7896071254737473241142) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 122609976533143) (lf 138003609010270) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293443) (lf 7453277332776530870314) (lf 3293443) (lf 3293443)) (lf 1035930178205564986))) (node (node (node (lf 1663115) (lf 126450682626076) (lf 1663115) (lf 1663115)) (node (lf 101717107859607) (lf 8634103152771341254720) (lf 101717107859607) (lf 101717107859607)) (node (lf 59930162520133) (lf 909828288926007304) (lf 59930162520133) (lf 59930162520133)) (lf 3506497)) (node (node (lf 85231410240267290920763402) (lf 1117019159478976540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620231119008) (lf 138001058430984) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13355938164155175485482) (lf 828755799991205910) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3506553)) (node (node (lf 125355869642914) (lf 819749695013699628) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314768067) (lf 138001058660388) (lf 129207314768067) (lf 129207314768067)) (node (lf 7986667575) (lf 828755800930730020) (lf 7986667575) (lf 7986667575)) (lf 119852807553035)) (node (node (lf 90673421238059478307651620) (lf 1053942375477051446) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 66526426865737) (lf 6051162634893771505672) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 891813893100847152) (lf 3162383) (lf 3162383)) (lf 1035933476740448320)))) (node (node (node (node (lf 548875) (lf 119852807913483) (lf 548875) (lf 548875)) (node (lf 11879702695) (lf 102260219117626) (lf 11879702695) (lf 11879702695)) (node (lf 761947) (lf 7305604282303086018568) (lf 761947) (lf 761947)) (node (lf 3522845) (lf 972885284000301124) (lf 3522845) (lf 3522845))) (node (node (lf 1433759) (lf 1026920777309929500) (lf 1433759) (lf 1433759)) (node (lf 1531963) (lf 1035953265466703944) (lf 1531963) (lf 1531963)) (node (lf 128108608643271) (lf 8191246156226359771144) (lf 128108608643271) (lf 128108608643271)) (lf 3539285)) (node (node (lf 6375596055) (lf 1053942375476805672) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 1130525561656688652) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407344877742) (lf 828755800259641370) (lf 131407344877742) (lf 131407344877742)) (lf 9060024348)) (node (node (lf 57727112241189) (lf 9150449846254446313516) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107603027) (lf 138001058709546) (lf 6107603027) (lf 6107603027)) (node (lf 1121531562716496056) (lf 8781415882289246978086) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 981879286095626284))) (node (node (node (lf 4630618117) (lf 1035947770123173978) (lf 4630618117) (lf 4630618117)) (node (lf 11215841098488869093392) (lf 8412697184591615311930) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967062742) (lf 8560027915313891016712) (lf 14967062742) (lf 14967062742)) (node (lf 3195179) (lf 1071984267011932264) (lf 3195179) (lf 3195179))) (node (node (lf 84023517546408279781031942) (lf 1026926274868150300) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575917) (lf 1117021358502264916) (lf 4362575917) (lf 4362575917)) (node (lf 9076870068535266164902) (lf 7969732107153134878732) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391845)) (node (node (lf 4362346525) (lf 5637734440) (lf 4362346525) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 1130534358420930582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974899) (lf 8560199061995336056858) (lf 974899) (lf 974899)) (lf 117656804573212)) (node (node (lf 90068884478223274941366282) (lf 9150566939844758159404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232641470487) (lf 1130531061630828592) (lf 52232641470487) (lf 52232641470487)) (node (lf 25636487262) (lf 972881984257458214) (lf 25636487262) (lf 25636487262)) (lf 1035927979182309430))) (node (node (node (lf 79791760605864921497911300) (lf 1117019159478976523) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12349489316) (lf 1035933474257272896) (lf 12349489316) (lf 12349489316)) (node (lf 15504023779) (lf 7305676339897124077576) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 7969903275824812474438) (lf 3408183) (lf 3408183))) (node (node (lf 1777849) (lf 136347495596060) (lf 1777849) (lf 1777849)) (node (lf 175926223011888) (lf 9150639028225121796196) (lf 175926223011888) (lf 175926223011888)) (node (lf 16712016101) (lf 1071957875780075532) (lf 16712016101) (lf 16712016101)) (lf 3482023)) (node (node (lf 15235080355) (lf 1053959967663112232) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 1130500274231050272) (lf 57729259970569) (lf 57729259970569)) (node (lf 991349) (lf 7453376406470775062560) (lf 991349) (lf 991349)) (lf 100064886702120)) (node (node (lf 8633913991695749628042) (lf 8633941017687197483062) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076770979996205891734) (lf 1130525565414785092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3514795) (lf 909828291207708714) (lf 3514795) (lf 3514795)) (lf 1116994971498381370))) (node (node (node (lf 9887652990688889487364) (lf 837764092583575580) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135802505322647) (lf 9150639008433912496192) (lf 135802505322647) (lf 135802505322647)) (node (lf 107598678058756990325784612) (lf 1071957875511640072) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3162439)) (node (node (lf 102265185853578) (lf 864785690750451752) (lf 102265185853578) (lf 102265185853578)) (node (lf 4765294659) (lf 1130514566271811592) (lf 4765294659) (lf 4765294659)) (node (lf 1126029114627145898) (lf 891813891356016662) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3375485)) (node (node (lf 56628540153895) (lf 8486322023603420708908) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663117) (lf 1130514568150859812) (lf 1663117) (lf 1663117)) (node (lf 16577781975) (lf 7453277329477995986980) (lf 16577781975) (lf 16577781975)) (lf 125351036780555)) (node (node (lf 97318390292645) (lf 9150548930943806783542) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794139) (lf 855760904141242376) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 1044936280431722544) (lf 3293455) (lf 3293455)) (lf 1116998269764829248)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126450682986507) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819226795) (lf 1035930175722291258) (lf 12819226795) (lf 12819226795)) (node (lf 761885) (lf 6125039683181291503624) (lf 761885) (lf 761885)) (node (lf 3391779) (lf 909835988728627270) (lf 3391779) (lf 3391779))) (node (node (lf 3288473613) (lf 864793387331960860) (lf 3288473613) (lf 3288473613)) (node (lf 1414163272302936090) (lf 1117019159478976584) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 131407277777063) (lf 8191264170624869285896) (lf 131407277777063) (lf 131407277777063)) (lf 3391835)) (node (node (lf 14966595743) (lf 981886979388424232) (lf 14966595743) (lf 14966595743)) (node (lf 11953868501719538221060) (lf 1130491477466808342) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2105583) (lf 7453277323980437848090) (lf 2105583) (lf 2105583)) (lf 94567328481308)) (node (node (lf 26940786647049) (lf 1035922479140896812) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698602707) (lf 1130514568553513002) (lf 14698602707) (lf 14698602707)) (node (lf 2056379) (lf 8560081975002093977638) (lf 2056379) (lf 2056379)) (lf 837769590141796363))) (node (node (node (lf 188423) (lf 1053962168901124186) (lf 188423) (lf 188423)) (node (lf 12953460909) (lf 9150620990736868098106) (lf 12953460909) (lf 12953460909)) (node (lf 122610177982622) (lf 855775197792616456) (lf 122610177982622) (lf 122610177982622)) (node (lf 3326251) (lf 972886383914582086) (lf 3326251) (lf 3326251))) (node (node (lf 963870386419851398) (lf 5637734428) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115691405487) (lf 8486529212276024311894) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731273498697) (lf 7453232280287582666764) (lf 57731273498697) (lf 57731273498697)) (lf 3539301)) (node (node (lf 1335331) (lf 126450682888232) (lf 1335331) (lf 1335331)) (node (lf 117661100425350) (lf 1130496975293464602) (lf 117661100425350) (lf 117661100425350)) (node (lf 13651122103079349665842) (lf 7305658338692754096160) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 125351036682251)) (node (node (lf 102816082665643) (lf 9150638997438796218412) (lf 102816082665643) (lf 102816082665643)) (node (lf 103367511432038939215151126) (lf 138002266783818) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 7969885243834116915238) (lf 3162371) (lf 3162371)) (lf 864793392365174842))) (node (node (node (lf 1138699) (lf 100059182333980) (lf 1138699) (lf 1138699)) (node (lf 1396146124410372118) (lf 8412679173491640680512) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15772475619) (lf 828759097586614280) (lf 15772475619) (lf 15772475619)) (node (lf 3391803) (lf 8560262136579375169606) (lf 3391803) (lf 3391803))) (node (node (lf 972878685320429704) (lf 1026940568519524380) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691389105) (lf 1130480481410842632) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930565173323) (lf 7969885229540465754124) (lf 59930565173323) (lf 59930565173323)) (lf 3473779)) (node (node (lf 1351717) (lf 1117012562409111592) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 1130512368859136032) (lf 58829979639883) (lf 58829979639883)) (node (lf 991351) (lf 6272640672762163413028) (lf 991351) (lf 991351)) (lf 105557411561483)) (node (node (lf 59926672416811) (lf 981884780365283382) (lf 59926672416811) (lf 59926672416811)) (node (lf 5973401685) (lf 1130531063107223622) (lf 5973401685) (lf 5973401685)) (node (lf 3211529) (lf 909831589742592042) (lf 3211529) (lf 3211529)) (lf 105558753935371))) (node (node (node (lf 253969) (lf 963864884028997660) (lf 253969) (lf 253969)) (node (lf 9076653869361651925142) (lf 126450682986568) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 128108474179749) (lf 972881982244192264) (lf 128108474179749) (lf 128108474179749)) (lf 3293511)) (node (node (lf 18143888236557) (lf 981879282806915112) (lf 18143888236557) (lf 18143888236557)) (node (lf 6644392003) (lf 1130534357481406472) (lf 6644392003) (lf 6644392003)) (node (lf 1639370194860933164) (lf 1044936278686892054) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3473789)) (node (node (lf 88859811120685952419553286) (lf 837764093523214380) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1613965) (lf 1130496976098770982) (lf 1613965) (lf 1613965)) (node (lf 2039929) (lf 882806693040783396) (lf 2039929) (lf 2039929)) (lf 128652189450280)) (node (node (lf 96768634470564) (lf 8634103147273783115830) (lf 96768634470564) (lf 96768634470564)) (node (lf 12765570287955625000986) (lf 6272568599774962565128) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227927) (lf 7453376415266868084784) (lf 3227927) (lf 3227927)) (lf 117656804573256)))) (node (node (node (node (lf 1335435) (lf 981902375571374166) (lf 1335435) (lf 1335435)) (node (lf 16040583343) (lf 1026922976333430842) (lf 16040583343) (lf 16040583343)) (node (lf 6376087639) (lf 7969714090555602108424) (lf 6376087639) (lf 6376087639)) (node (lf 3211559) (lf 1071965575314260038) (lf 3211559) (lf 3211559))) (node (node (lf 1812127763) (lf 981886979388424220) (lf 1812127763) (lf 1812127763)) (node (lf 1126004372998078634) (lf 1117010363385823316) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 127008828350631) (lf 8781695088973470040072) (lf 127008828350631) (lf 127008828350631)) (lf 3539291)) (node (node (lf 12819095703) (lf 105557948629032) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 1130500273559961622) (lf 1630279) (lf 1630279)) (node (lf 17248886961) (lf 909828290133966874) (lf 17248886961) (lf 17248886961)) (lf 102263909990428)) (node (node (lf 10920940892388331929636) (lf 1026915279752036396) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 102762974726248130400632900) (lf 1130534359763107882) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1711431637323710524) (lf 891813892429758502) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 100064618414134))) (node (node (node (lf 1237127) (lf 1035953265466703883) (lf 1237127) (lf 1237127)) (node (lf 1499315) (lf 981890277923422272) (lf 1499315) (lf 1499315)) (node (lf 6241853473) (lf 7969741112153366380552) (lf 6241853473) (lf 6241853473)) (node (lf 3457325) (lf 1071984267414585448) (lf 3457325) (lf 3457325))) (node (node (lf 1777815) (lf 126450682888220) (lf 1777815) (lf 1777815)) (node (lf 7084410014100092207262) (lf 9150639020528540401750) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 57731273269289) (lf 7453277316283856453644) (lf 57731273269289) (lf 57731273269289)) (lf 3391851)) (node (node (lf 3422904355) (lf 119852807913512) (lf 3422904355) (lf 3422904355)) (node (lf 48933166964805) (lf 1130512368456482842) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023603) (lf 104465953980448) (lf 2023603) (lf 2023603)) (lf 128652189450268)) (node (node (lf 129205167038635) (lf 8043618185729653817398) (lf 129205167038635) (lf 129205167038635)) (node (lf 135804653084887) (lf 138001864179780) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227907) (lf 8781559997477323096102) (lf 3227907) (lf 3227907)) (lf 963872584167505978))) (node (node (node (lf 614411) (lf 5637472284) (lf 614411) (lf 614411)) (node (lf 1396180759362191382) (lf 8486484164185122619456) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 15772442787) (lf 8560081958509419560968) (lf 15772442787) (lf 15772442787)) (node (lf 3350935) (lf 8781695125257353756746) (lf 3350935) (lf 3350935))) (node (node (lf 50029725442067) (lf 1035953265466703900) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115288670369) (lf 1130493675550572552) (lf 106115288670369) (lf 106115288670369)) (node (lf 13355938164705535475786) (lf 828752501456273430) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3408249)) (node (node (lf 11611185315) (lf 1053968763756265512) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 1130534359092019232) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974951) (lf 7453232293481722200100) (lf 974951) (lf 974951)) (lf 9060384808)) (node (node (lf 59926403964941) (lf 1116992771199664182) (lf 59926403964941) (lf 59926403964941)) (node (lf 8120901719) (lf 1130534361910591562) (lf 8120901719) (lf 8120901719)) (node (lf 3195149) (lf 8781541985277836836906) (lf 3195149) (lf 3195149)) (lf 981890277923356683))) (node (node (node (lf 647179) (lf 1053936877918584860) (lf 647179) (lf 647179)) (node (lf 1515703) (lf 1026938369496236104) (lf 1515703) (lf 1515703)) (node (lf 1892455) (lf 7305793433487435923464) (lf 1892455) (lf 1892455)) (lf 3195211)) (node (node (lf 10478164998020038606860) (lf 1116987273641295912) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15235326147) (lf 1130494775330652172) (lf 15235326147) (lf 15235326147)) (node (lf 61030076833839) (lf 7969885235038023893014) (lf 61030076833839) (lf 61030076833839)) (lf 3383707)) (node (node (lf 127005875364007) (lf 9150422824656682041388) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 138001461329958) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988130267224) (lf 972881984123240484) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 837764092583575559)) (node (node (lf 1433647) (lf 864793387868880954) (lf 1433647) (lf 1433647)) (node (lf 122610245066907) (lf 7453160220494521352200) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 108864403341382) (lf 3162395) (lf 3162395)) (lf 126452897726536))))))
set_option maxRecDepth 524288 in
private def p28361 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b427c4cf850b593e1e2a78eeb1f0b167c74286fc9f071ab42e9c5d30dfa16b274bce9715b93e0602f8f830072047c7568b9b0b2e04347c080851e1217ac16585c10582188412881769f07027404d8b4d01822b8a7c0c11f1d5a2e6c1f9810d00be00e40e885bd010a025c7a78b008b7b017c01c85e90bd616f42e0867f0c4205cc00ac01506b1187e02e8039027a3d9c0d7861f1eff1bb43174f619ec218827bec0391ecd3ad65c28aef1ece026c75a4f7b820a03dc042806d1ef3179c37585dc9eef0e0c1c38bd28b9719e404285cb0be13dd62e08f738bd602127b8c0850bce17ac2dc85c10baa19cc7abcf57009d3dbe042832f0bd63db636d86729ed700e401d8b829ed304dc0e74f0d96b63c345dc4f67827a05ca7afc5a10b2e151429c827905d60b027a4c2f307620cca756c5951d593cfe2ca859307060e1c5d48eb7174d3cae26e82f307e60d7a004c05d03aa025c0044afb9d6e2f524d6cf3f1e563c3c5de89ad15f62e3a7a0c09f1e3a2cda57dcbbd1e7e26b410d85a10b2e017457d8f4105d60b04162825104d6040c091811b1e913d1e59f8eb71681171604f85c49e832bec5de8f3f135a3cac10d81151e822c127a2c04b000602a27a0c04103aa02442c980670f2613745db46458dda191257dcbbd1e7e2e844d6cf2b1e1e086c02085970b2a164c13182d90592060404381030246046c011813702860da47a089ad169e2ce45818b65171a2eb45d480f707e6076443c49ad806e3d4c7a28f47135a074c0ea8afa9e8f08145ac8b0d16822f6c04e80f707123c827a2c59516022d8c59b8b4d172e2e6c0f080f707e621e27a0c11f010e3c3c7a28b1c9e7f086c0208f4102863d1c10d8bbd0b42165c7af81030246047c08d811505d60b041288f3e8b8b17140424f658db617da79fc0611e7e3d4c5d08f49840a2c845a88b3b006e027c04e80a91e923d8e2fb8f618db617aa2e2c5c50bd93d767ae8ae69ebf086c030804101213d760ce8bba8b9317243254f5b9eb22d0c0878b149eb3042c0868b2a9eaf001c1974009840a16542c9822d1e12190c0048037007616e458e8b270c5a3adc0d78f5589ba2ca27a9c05b00ba2cda7a8cb3702162c727a7c06100e53d3637585f29e4300dc7904f4b876202ba7a4cb21177200dc1c480849e8f098c0c049ad841201742ca8593070613744d681af0c5e16f42f48085013a2cc41f98b5a9e8b3c7401185950b26048c08f8369163e2c6458a8b291656074c26e83f313592dae5b58adf06862db27a1c59311fa13ec47d4f418436018479f81f700e53cfe2cb85930296073a5e8c13b00ba0ddc1b78bd117be00c417880169e7b11fc1994f3b8b2e0b5c79cc263058117162e285f901513cde10180390b2e021478485eb05961704160862104a205c279ac2cb1e6709441604f31821602a2797c6eb0c393cb637686009e57165c2c981f903fa019410b8f29828a073a337c6eb0cdd3c9e37685e89e4b04542cb821105b60b1278fc09f006e3c7a782cf0501ee01845894f238a8a14e401f804104f23bfa16cc597022a0b641624f21813e021478fc5e90bd616f42e086010bee03a420f80aa9e3b046c73d4f1b8bf21b243114f198152012c2f986eb0ba93c5e14482c0977b3c5c1448bbc9e2f165c160827f17793c3e2cb859300ca3c3a78ac06706d13c4e2e486248d7f1bcc35f4f118c4a02142e485ee9e1f085c0e54f0d8b2e099416c82c09e1704f40b84f09845a3c1e04286430dd6179a782c0f700e62c4a781c5950b260e141c08f0197b23adc5ef4eff8b2e022c04682c89dfb010410d8efb8286060277cc2810b153bde020821b0286060a77ac5570b5639dc2bc4e7b8b2e165407ac06301e90b0e2ab8e7a85830b0c04782c08ca7087c28745d18ba2194a779c14d029e15322e7c5cf0dcd3bc633082d09ddf02cc13c4eed8ab212ec2bc4eeb8aae16b2765cecb0ca93ba611082ce9dcf048c21a4ee58ada0a042c64ee38d52173c770c66705a13b7e75180249dbb174c3304edb828a059a76cc5630b593b5e168825b1dab1984326c6ff0c993b4e34486f30d4917362e686648afb153c2be4ed18836169a767c56b07d63b362d9828b0b191b5636a85368d171b8c345465b8d3a1aac32d46958dfe1a52765c6ff0db93b262e6865104b51a4637f86909d8f08d40484ec5842a0722761c4411d831b8437186a69d7f158c12c4ebd8aa60f641c6839e828f051c0a282a49d770a841528eb980ca051410b81c89d6f019c18083689d6b08bc759c61d1d631bac32142a58b2e0a92757c1211d5b0f1c2184eab8cea3aa636485f89d4f0ce4247c48f09321532752c241049d1ac62cf86b10dc61bd2751c14702921532750c04306713a7e02183369d3b15ac2174e9b8a76151c1e64e998b66164274bc3ef1d1a3a4a74ac08f02690f460af802487970f4429e83ca9d272bbc1f98af29d23010c17c83389d1f00f402a4e8d822e10ca745c3990a963a1c1274e898b3e0b3c37886f30cc53a1e0b180249d0b1bfc3774e838296071a740c54f0af611b473fc6df0d5f1bcc357463f8b3e18fc36786f69cfb103c1fb4e7b8af639e62d58e778dba39d637f86fc9ce7153c26383e90afd39c62a7855d0af939be11d8e6d85520a4a735c40f083e0e541fa4e6987be0fa451e4e6787be0fa44ea4e6582de067a2bcc54f0af1) (ReplayFast.packedGroup 6 0x5d60ba847f0a1d2dce04c808f006a06340ca823903a241447d9820b1fe614545ce900916e5414602d808f010e164c2cb8137000a073c580901f81ee01aa7d9c05b0206188c047859302f211fc2878fb31fe72e7c8048b7489fb00d408190050bf21b2431986230bda016c04c808f0b2604f4103808502f211fc11c850f03a206bc80f84fd02462f2a5b1c0990206023c01a8ff300b640142f985f90dd61b242ea85ed0c4618cc8288191031a0654829901304723fc40e88b6316e604f41038515035e02140bc84fd16e9414e081808f0b262d9409e8207010a05e479f847f0a1e2ec2828c0990206023c01a85931e32012c1018207041600140148b6502ea404c23f850f173d3fce04c88fd0206023c7f98f190406081c59c9013166d3fce47e808f032206347f98b38a09f2e1c0918b7ea09b0dbc5cb504b84022e8a824c51b1795411e13f8276a08b023c2c9837f07062f545f290438946143a820c03500560d3c0264f9b8b2a164c7cd503f8a362d7a81dc5a1207614925b5c087006a01142ca859316de3adc1b48b6d05da0bec1d88b6b06593cf6047808b010e16542c98bc31d6e0da45e0802305da0ec479e8188a07b13745c84efb811e022c77d503b89462f0281cc197033a2dca81bc343065d40d623f81829eaf023c01a85930a1e128c819847f164e2cb41a48f56a067023c2c984970a1d40c604780870b26165c78581711ed33da45a64f19806a3d14350862502e200440028f189e8b00d42ed85fb1e8940be1c48f029ec33d840bb502d96ba14545af502b96b23adc5ab4b49969a40245a45029813214845ae502783220654812cba30a422f22811d01315f140862ca859307020e145948eb7164d23f604388fca03f081c09e805d0b2617b4311808502f211fc27e850f1e062f927e1c59704223f0a80ecf650c053c9e00b80851e4e16ea794c6a10c692d962c9859716ca2e340328f28a03709947ed5009828a402280cc3691751405e2f883310cf3197c33c501583fe404c5bb82090a2a2e2a809c0610b26165c0f881ca9ef33de404250118bd2021279cc5971e71403e0328feaa01b3fb416a500b81ee3fbc58250098b26165c03281ef03993e8e7d18130a00f3e842f05005813e02a2801c59720053f760208fdca007046c800c21105893ffe02e81ac833f3f640cf862b0dc93f662a78fd88c530abc11382d48b9b17343144ffd85520b3a7fdc20d039d3fae2c985971fd5195e37986569ff300d404c8107026202a47b286129fef1b243194ff58c6a1a842f24ff396663fc60fa82389fdf01840fa80729fdb1b843324feb829608540e74fe9841e06027f3c57b1fcb167c36f86f30de118ae367862a9fc714e42a180c301a60f327f0c0bd1fbf02e417345cf8b9e1a327eec20f1df53b0676084429fb7165c16b82c08dfb1b7437f86fd08423baa7ecc5570af53f5e0688b789fab0a241274fd38e021a5e37986969fa310845644fcf9eca18c2778c4f90a4919563a386550dfe3bc2370c6e30dc13f362f780849f972cf47a18b228d271a4c35587068d131bcc3444f1d9f963c5c78e8b3a9f973a5c59e4fc986d22f0a758c1cf172118b63168eb104593b761678edd0ca93f1e2b084230b593f165e1838317953f0e08d82c89f7f0d3c015804e9f7b12d47404f43823239ea74bc06311fb16542cb80f28e8f08ec14a40c19e1e08842ca85410a72164c2cb80c1177a26b41028fbd11da23dc47e87490e8e3d0c28084b11d6e3a3c74b8f1d1f7d3a5e0718e850136027474b4fbf966e13745a04fbd844203044d68f1716fa06447478ae681833c5c11085450a7216842cb821f1f7e0b2416282eb1f7a09e47e18b7d032203045734e939d262b6a7e1cfbf043e3c5c791874b01212d0e071842b16853ef62cb821f1f7e0b141648f170b2609ac28785a104420bac25184971f823ef47478f5c9f8316547464fbd8b2a23dc29c854307a63ef447a4fbf843e3c5c78782210b2a14e42d085930b2e150c081811b023e048c08a850f1ea60bac7af84a305820f4c1288fbf176a2ee47e088f7085223d27e0c385044a08ac5908b3b0762027c0574fbf8b2a261c4c28fbd88522ee27ddc20104062dda7a5c03717362e547a0810f1e953ee601b8ae3173a2e541a480529f370e141c08f9a9f6f165c08f826505913ed604380729f5b165c7d682c89f1f3e3c58a8105162d3ece01c85ed0c46021428281789f6306bc0428f270c5d3ebe375862c9e2f165c13f8f169f5b09f41624fab85960b022e0c5950b262e5c75b8b948b7300e410280850bd6170431085e70b72190c2cb8f0b04a23eac1604f3780ca085c2cb85930396073c0e881371e6d3eae16582309f533e4c7d3c02700d93e9636d86209f47184c7d0c6db0bb13e7e2ca859315de3adc57640d1817a26b47ca80d10b2a2c6c7cf8107021e2d2c7468b869f2b016c7ca40d1813a03445a54f9f935a2c6c01b8bbd1f3a081404285eb0b8217dc7cc80370b2a02ac1d3842f08462e1a7cec5950b260e0c1c38f9b970a3adc5c140af806e02147b180ae81a3026c0688ae09f33027c7ca4f978dfe19527cacf1d16693e4e2ca85931d6e0dbc5854f91813a026c56e4f8f820e042c59846458c5e19141174f8d8b2e151429c811505b209e41644f8b970a121c5e94f078dda177a742cf07045d1b4629b859f1d0a)) (q (ReplayFast.packedGroup 6 0x408447e8b1500b6040c047803505be2ca41f984dd16463e3458b8099010a17a4376867f06b90b7e47e8b1500b6040c04380350b2a164c75b8369164e0bb417d8487164a0d0c19786730db617ac0428099162e031c59042cd8002048c12ac121164505de04780870b26165c09b813d039e2c72068c5950b260e0c1c3902a8013171c0bb400181a20b3481388fd059a2cf40008b5301a23ac4053808f0b8a184c12a80351766002416f8bcb0c0e2e8c04d85fa8c0f164c047850f0b2a150429c85150c9212b216fc8fd167a016c7588103011e00d42ca859304160e2416f8ba315aa05cc31286a10bde19dc042860701262f0c58383f3202640f45304ad58b2a164c2438bc10c933adc5e183f312490b7e1058035013601ce04285e70dd6190c118400991fa2cf402d8eb10206023c04380350b26165c16f8ba30136080c2fd8bcb07123c240e881cb172200240398b068bf7080c04785930a1e11fc0b985c79d6608c2166c08f014e00042e2861304aa034447e8f8d16620b3432485c70406081c5a78b4d046e3c3a2e3c8fd1662016c081808f010e00d42c9859716a20b5c5a7809b0b8e2d7c287847f0462191c36d862102e63d9c7b445c7969e0e2479b85b916990b3647e8b3100b6040c01a8191031a06545a88b4f16920b347ed42558002029c47e808f0b8a095459e8f8d1661171608b812316a5095602d82cb01a200040538103011e00d42cb861304aa06440c68195204a3e341608b4f16920b361289029040e40b41c485c484ab023c05380010c260b2c0688649160a2d4c2fd8bb304aa094c758809f006a171c0b986250d4219dc3038bc307020fcc1664607810e16542c98eb706d22f0417683b1070a0cca2e3c08f0116164c23f850f1796121c5e08fe306750b3656a805b020600d42f785c70c0e0214074809b05623c6416680170cc60bd417b8b338de61b4c29b45fb9d62040c01a8b050bf605c2582c203041641245d1464981a20004053808f0b2e3e3416082510c92080c105903f169d192601a8103206217ee31286a10bf64012309cbc71f1a2d6a2f6c1d1035913f62fb900481a30004053808f16963e345bf400189fa2d8c00080d10bda09447ed8b7c8bdb034427e8b630002048c5c38f9b1f323e5447e8b350132040c0478035200a3fe42fc80f70d922bfc2f69013010a2ddc104851b171503465b1812309fa00045c38f990132049c0538103006a2de47af80d10a262e240ce8175009641040138b8106ee2bfa0bac5d50dd617cc21180aa8003048c04c88fd0206021c01a85950b2605d45828b731666184c30a86db0d9216fc2ec85f70c4217b43248001009606440b6816b16722eb402d809f010a005c1c082ed2031000604c8103006a0004001802701562d9c0c8816d175a02141d883811f262ea25b3c3a7011e022c01a8b6716ca2eb41038f67076211fc19d8ba696cf026478f4b33960a05d404c8035166617cc2fc86eb0d92175432185ed16ce012c013802b17563c7e101823097572c0c1bb8ba496cf026447e8103006a06440ca816d16722ebc02d80851e7e144c5d84b338b42165c0ba82510582049c58282eb02462ccc0c88bad087a033c5d54b33820602640988b730b42165c0ba82510582049c58282eb024623f401a8b33013e03dc5b380ab0c8e108c36d8b0f0bb2012c0158377179d2cce1268b3296e7165c582809911fa040c0478087006a164c0c68fa70baa176437586db0be6184c323813116ce2ce4101822d03a2074c0e58b3696cf048c081809f01ee02ac2118bad161e080c11681d11f692c160ba82510246026447e8103011600d47ed8b3b1772016c04f8b0516ce00a409c8fa70baa1bac2db85f3002e02ac17683a707620cdc5da4b0591fa2cec02d8099020600d4804900b171e04c478f82070c2a02143648381070a178c7d48bb682eb23f40818b73160a2ce459d82d702e92c160818b73013200d402d809f200a3fe42f985f901ee1bac36481750baa17b43118fa720a60b5c5824fa7806a0634014804a960b2c147f78b669e8b3e843234603813e016c30180e689fb165c16584fd04a20b045b1cbc511fa2cf404f8127014e049404c8103006a165478c804d0baa1bac2f98b629e33009c0158f19160d3ac604780870b26165c09b813d1d612f1609380a711fa04942ca8f45177e0d0c1a68bc1178a0ef42174f4591fa2cf404f805b024e029c0928099020600d47a280ab0be61bac2ee8fb306ee3e9c5834fb381ee0ddc5834f458b2a2d8278cc377177d180e2ca86030db617dc5b1c0ab16c30e9c21744fd8596026447e8103011e00d40ba8b3500b640142f985f90dd61b242ee85d50bda13f40428b6316c200a4025819b032e2e245bc8239202a074480f8afe96c70264043803516c6012c0138aff1fde01cc5bc81f31f752d8e47e8b3500b60b2c04c808f044a2de47f7823915fe07445a2c027203d13f67cd904e82eb026447e810316e613f459c81751666402459b82071e3206542908b4482eb026447e8103011e00d42c9818d02723c647a2820b0d422d1c312817489fb040c5b98b63013200d402d90050be617e437586c90baa17b431184fd1606414c013818d00952dce04c819104063c6227ec035020640142fc86c90c4617cc37585d50bba2d8c04c808f0b2613f45b98f190096082c00280291fe6) (ReplayFast.packedGroup 6 0x2c1c2f48fef1f6a1bb45b481d10b7618bc0ba4b5d91fa00048078f53035a06c409d8b7516e213745b54b19963a2be458c8fb50bdb04ec2f64b55806a02aa5a5c4dd06bd2d262f586db0ce60bb40118035068640d41974b3d963e0e1c59ccbbd17952c7e28d80c0962f17145e3811516b52bfe79d8bb886633cec59040c1800223f4081808f006a164c0608b391746047c09189ad163e2eb428790330b96027c23f8baf174e0d241c283b101563aac19845cb8b26410a27ec19d0692128e01a8f70818313f4000808f0b26143c251847f2066030447e900f1ea6040c01a85c50b962d345a98b5d16ae2d6c100811f06920e1458b80850762405a2e5c0c10b8a13f4000808f0b26143c251847f206623f48078f53020600d4089811516462d145e48bc1178e0d241d883850b960cc227ec0c111fa00048078f53020600d44d68b4509f903461c185950b2603441c48387022e2b52324ceb717b513f62e28b53167a2f2c5c88bc702262cc45918085013e17a4376867f0c92099e0818b31010a17ac36d86730b2a164c5e18f3d1d6e09445e083b1015d05d6000900f172223f47a98087006a16542c980290276005c0d782ed09ba3f22060c8fd0002403c7a98103011e022c01a85a102ea03044d68525168a099c0fb81f902860dbc0c181810936094416f80850bd61b6c59e84fd04a90b7e7bb8bd906fe2f7a12ac255178d099e000900f05be099a309c0010bb3403c5c842df806a00a40cb804b0bb21b6c323822f03a62e42133c00104ce04845b48001011e022c2a285390286411c0c04267811e022c5a48b70818305d409388fd0002403c7a98103011e00d42c9850f2066128c06082670402075457f812317c60b7c587861306de17545ed86eb208a2c462f3808495ff0004819804515fe40e47ae827f1df52bfe060826703aa0004819808f0b26143c25188fd201e3d4c08180351696184c5eb8aff16220dfc1b78bdc9697030413381d504020004819808f0b26143c47e900f1ea6040c01a85d50dd6179c042903b06fe2c1c59dc36f1785184e01a805320820d245e683771615099e0008175201e2e6c0918b9081830004819808f0b26143c251817511fa403c7a98103006a03040fc836f04ce2e6c5ce8b95172e048c0ce837f168a3a12133c001201e03040fc836f02ea049c10086130246099a309c001011e164c28784a3206623f48078f53020600d416f8bd517b60dfc74240c18002403c0608b4504cf000404785930a1e128c819803517922f040ce8349045e192c02986a10bb505d6000900f11fa023c2c9817507120e041c286131e061704287903309462f4c5eb836f06d63e4c0fc8bcd01ee07541a7887282eb107409388fd0002403c7a98103011e022c01a8175135a04945a28267032e2cea5a4c143030613240b34b3b96922da2133d00f1676050c0c08267176505d620e812711fa00048078f53020600d481982df02ea04945a28b3b16932ecc1338efa968b412c5c84b3b9d0a2e440e98b6882eb049c20e800120660b7c04785930a1e128c47e900f1ea6040c01a8b3b1e720b2c0ba820100e505d6000811f201e040c01a8045163a3d040ba8fb89677000420e811f024e40cc16f900f0b42165c17582c104a22cec1008b8e967723f4000900f1ea6040c01a80850bce17ac37586db0baa19cc2fb8f57200a2cea57fd00f173a080404285e70dd6190c1188bc905963ce45dd42df800223f402290391eba3bec13382630249000616f811f00022dfa309c5950b260e041c28f46859b2ebc24a8ba680032bfc04785930c26143c23f82df0226047c1668001020600d47e58b531d622f1c02d8099166217ec0c88195174614545e44b318b2a164c1c0838517862cb675b8bc095ff184c16f811f15fe080c584c51b17452bfe16f811f16fd184e16f811f0c262bee5e5820b16fd184e16f811f17960b7c08f82cd0c262f1a56acafb17b5184e30982df023e2bfc56a8b0916fe023c5968191031a2d92596c389020600d402d80850bce1bac321811f011e021c2c9859717222e8c0e581d1045d2c2616f811f11fa2cf256ac2df023e23f456a8b3c95ff3c741c4861305be044c081803500b602142f386eb0baa2b5457f8b4b1f4e2d2257fc3890c26040c01a805b010a2b542f386eb0bba0b7c08f805b011e021c2c985971722072c80981d1168a2c1a56ac3890c26040c01a805b010a17ac36d86210ce617a4376867f0bce1bac2ee82df0226047c04385950b262b5475b836905da0bec1b78b2d15fe2c2458580f71f512bfe02d8b8115fe00ac07b806c9613016c01a84871ece0cbc02383431ef62c22596c03516962d5c5aa8b05890e40da56ac05b07122f0c324c3f306bb13741ae461385be044c08f860781322d4a16fc2cd000223f4081808f010e00d42c98597162a2c6c595805b02ee408416f8b1d039e008c0a28b19031a181c597820b0c2617ec04d809320462c7a309c08b08fe121c19c8b268c0f000447e8b15059a2cac04385930b2e023c16f8b1d039e2c6c0a28b19031a40840bb805b020600d4287847f0c2617ec10186068bf73c440b942df80020b345959021163605dc47e8b1500b6040c04780350b26081c16f8b2f0a1e11fc2fd81730c4a1a842f780850c27026c303c51b163d17ee0c88195163e145459642df80022c6c10382cd1656))) (q (q (ReplayFast.packedGroup 6 0xdbc58741b1978e2c1c1f98b3a82eb2e6c58083f32099037e0608115000e034604d8b088183001c04d809900022d3c0608f3b16a1030630380079e3a05d406088fd0002403c7a98103011e00d40688007022a045c0d88649010a17a4376867f1782172c301400781a205d447e8001201e3d4c081808f006a16542c98337024604840d88611000e095475b80df0c021bb42f48fc50109037e074809f1645001e3088337024605d42ca8593000e037c75b8fc481bf2d5c16f80f71f25001e06f8611011e00040ba8337024606c409080d111fa403c7a98103006a16542c980850bce17a437586ed0baa19fc5e58bc11d6e2c8c5a98bc3178a2d2c003804c81bf037c19b4611811e000419b85cb04a90cde000900f066e2c7c047817503622ef410480c11e762e3a19bcb1f000203040ba864901a223f48078f53020600d404286111e76047c5de88fd0002403c7a98103006a02142f486ed0cfe03442ca85930c2618bc75b83370026027c5a58b28866f18bc30985930b2a3adc47e8001201e3d4c0818035010a17ac36d85f70bd21bb433f80d116422d541d3833716962eda19bc08b05da0cda317c1751769184e000900f171d18462f486ed0cfe3d4c301c5950b262e442f8cbcb17823adc1ae8bc28b8b17c404240d182ea034408a81170661049659583f3165103460ba8001011e16542c98125024606c406882551d6e172c7e24255824605d45e041b18bb208245e085cb1795034606881250242048c0ba88fd0002403c7a98103011e00d42ca8593010a17a437686010c5e2f0475b85cb01be06c40738011013e06d47aa8b2e836304942f586db0bee048c20e81030b2a039412a40df8246184a068c1250242171458f80df01a22d7a06fc001201e05d42f6808301be038406088fd1ea6040c045803501ee06c41c18f9316522c345e98fef1f6a2dbc0e88029027606b431886db0b7e17dc00b8b5505da0e9c19b41b181ee020c06f80e10c063c14589835703a207d40d88b7517a218c436d85be8bdb17041c18b9e8b8b04940918001201e18445b98125024618440708175018223f4000900f1ea6040c01a85950b2602142f385e90dd61bb42ea862f0c2617b475b85c501c2048409180c111fa00048078f5301ee2be45e58b1711fa00048078f53006a06d40028bc500992be657c8fef163117b65ab80f716163fbc7da85ed16d918460ba8001011e172c5e0412582ea030447e8001201e3d4c08180350b2e099c3248b3d024a2d845de8209010a179c2f586eb0db618442fb8b25164e2cac5a48b5a964f2c94000900f02ea099c47e8b3d024a2d845de8209018219247a981030b2a164c1f98b271d6e3c845944b2782ea23f4000900f1ea6040c7908b26964b23f4000900f1ea603040ba8649020600d41338b3d024a2d845de8209010a17a4376862f0b2a164c0708b5d164a2f525aec0e111fa00048078f53018205d43248103006a099c59e812516c22ef410480850bd61b6c2fb86730bd21bb431785950b260fcc5b18eb716b22ca407b8b0d1fde3ed40e88b5c96c7037c0818b2708522d525b0c0c1000223f40928f3b02ea023c2e58bb4967b05d408f83308c9316542c9851b205e2f548228648964b2d6c75b80f717b62c3c26e8fb503a206c2301c5950b263c02198c5950b262f045e38eb707e62f0a133c5c107e62e6a0bacf1d163e000480785950b26165c198826702ea28cc301812317222f2c5b38b1789ba2f0a301c5950662099c2c9859702ea28cc5b48b1f063e030447e85410a7204945de84fb1462148425341758662099c5b48103006a05d458b81230c062c8a58bc33116d22cf458f88fd0002403c7a98103006a04945de8b17010a08245b5809f16392c5e0ba8331164905d61988b69167a2c7c06f817502462dac5b1433196d22c7c18f8001201e165429c85930a86049c08a8117162e2e445e58b6716460f4c1d88bc309ba0fcc55a426784ce2da459e8b1f11fa00048078f53020600d45b08331010a2e2c18f85950a72164c2a183d3024a2d945de433196d2030447e8001201e3d4c08185e90dda1804074809f06622c8a5b0c26716d22cf458f88fd0002403c7a98103006a03945b0808516d62e2e0918b73972208245e54b6b8002403c47e8103010e00d42ca8593024a2ef41048b1d17360ec41f98b55172e17e41b486c905da0bec33a832d06862e4a5b0c1030b2a17ac36d85f7164a1074091825584aa2d845aa4b258bd61b6c2fb85e70dd618445b480c1000223f408180350b2e049479d8b51164a2d260988f3520092c965b48b3d0002023c04580870b2a164c59583f316520da45a482fb16492da659e8b1f11fa00048078f53020600d4053811f04aa2e445e58209010a17a4376867f16ce3cac5e14b6791fa00048078f53167a040c01a8b1f17962e441048085011e022c04385950b260da45a482fb177d099e58f831f11fa00048078f53006a165429c85930a86038406e8b67024e044c08a8117162e2c8c1e98b9117960ec41048ab509ba099a5b3c17502462c7c0ba8bbd023e0c7c000900f0b2a14e42c9854307a62d8c5b2c209163a2e6c1d8850315692d8e0ba811f0182000479d8b3d11fa403c7a98103006a02142f586db0bee2c845aa83b1177105d659e8b1f018223f4000900f1ea6040c01a8b9117962d4c10480f7010a) (ReplayFast.packedGroup 6 0x192e58383571721190e04f8b548c4b2ce410f80010b2e0b142ca85a11d1a3eb4175461d810a3d8c0554007800e184e2ca8001086518462ca8e8d16a5181e06c8597020a3e3c5a985ef84d60b222dcc59508650da62ca85931e290cc67918090859b08141058b7881c7150429c859301c5095610e85ca836300d423f85fb0322065416641758e0216a2071c2130a1e1454256400984320392003c5950b26002400381b11d6e2f540718175178e06b47ac81051e1906b65f2833104120e1c02d8035027a06b424383690bf505d6049825481c700240038be50b2616540d88eb717aa0e1c5cd80e302ea2f1a071c007173606c404d80e3041a2eb21b4c191175906c600381b10132026c5ad8bad1e4a2f1a1abc20d202506c6004800717ca2f6c1c18bc702ea2e6c26e81b106632e1c57f89ac836300240038be502ea2e6c02d80d90b26165c0d68bad032216e45a1891a835b00042cb82110c960b120bac05b000200d42c9859700ca3fac10b8f0f170e073c16482c503a2082c09b814504a20b2c5b8818d02e2189430e86a10dd617bc3218085045a04145d68f2516b5001e00081ad02ea001c04981b10436177a003c007001205d459c8209205e043402d8035010a179c37585dd066226b45d1826703610cc60d681750002083c2ef426783aa0ce20bac1ad04ce0cc404981b1042205d2198c009035a001c1338b3900ce16542c9836905f60bb40ff8eb7205e043402d8035010a17ac36d8673066208441ab8613090e128a198c009167200d41988b7f160a2efa251cfd716f90d5e59c8bc11706181c5d34267835a00042ef40078b2616540d68eb7001240bc086805b000214e42cb85431672001c80782671722086c16482c5135a038c128826b05963c9458e83d3169a027c1d88ff9015e03842818a2a800f002459c81ad00ce40bc086805b0b2a164c003835703fe085c106836906622dfc5d182fb090e026c0c884a3177d0d5e00381ad0b2a164c0338597039e008c1b440078b2616540d68eb7001240bc086805b006a2e7c5bb8b910416001c0718f7506ad001e0048b9f16ee082c5c881ad00ce16542c9821106d20bec00343578bee00042cb82c904a23d2c58e8fb7171d05d61b7862e81c7019c00085930b2e024c07181748673009c03741ad87e60024817810d00b62f7c0d68339172e2f0c10d8211034e23f219cc1ad07e60d5a0d3c0990136069c5ac41ad80120fcc5ef8339172e0824817810d00b600d40d680850132026c5ac8ba91e4a2f0a0d6c00907e62f7c19c8b970412043400080350b2e17ac36d85f70c422f0c16482c504a206b43088b84867300241f98bdf205e043402d83390136024c5d49013161923f65c28ba90c0f06442dc4357842e2f0a19cc0350b26165c0328feb039e2e1400d8023026e05141058b6f031a17ec23f83391f1506b601a8f0b03222edc16b8ba88013016c00080350b2a164c004860706ae019c75b80df06d22f545cd82fb179e00ac1a1836f161e024c2ef81ff042608745d68b8703aa04f40c881ad009e180e7d0863086af181c301860717b6002402d80010b2e146c2898bad01ca2f8c0ce8b9b06ae3d6401f875301210d5e100819d0136164c287847f006a23f45ea85cb170e04f47b385fb0c420d5c36d8631036923f604d837f09f9171e0c885c71e15192e16b8bb88c2309ac80281248c0f016c086860703fe084c10e821f06622e8c5bf86110c93144c5e44613806a0e147ba86128c5f026c0498b028c2700d43398621065e0d0c5c08ba5027a06440b9400787e6043402d803502ea2e342e08b771726024c01383850322001a308c09b070a121427e40078686001c04244a38686128a303c3f3021a016c00080350b26165c287851b0a2611fc07285df17862e5c5d48bdd058a026c100819d059608c4323864b0db61a8431085ef1ece02145c283850b962f4a2efc5950b26177a0d3cf25175103962c9859700ca038e0e7801b00ca0242004c0e101ca002407181a70c07087c5e341a7965600042cb8bc705920b1412882cb1ff22d6c16c8bb881c70384071805b006a069c0ff8213043e08640d88b9116622e8c049802703aa3de403541a7800216542c981a70bbf019c1b4801d0121069e2c9850f08fe144c28d83f30012039407080e300b600042cb812517862ea45ee82c9058a026c12882cb1ff22d647c6900f0b962e5c5e98201070a13f2004c009178e087c7db8bb88013000401a85950b26165c1f981a70662087c16482c504a209ac16586070a26143c75b8bdd0a3611fc5c281951752026c1018008834f0fcc07280e101c6016c00080350b2a164c18f83850c06181c0d88bc30126009c033836905da01b42f085df0db61bb42df85e9002e069c04246078a8214e42c98597043e144c164850f04d612b2301c03f000203045cb8b9100ce0cde10f809081bf165c03285930432073c011859506d103062a085390b2601947f582190a1e144c25640078bd63e8402740019e3a030408a808f0002001c04d80df0c02180c5e580931f262f0c26e8b0717460cdc2ca859315160ddc2908bbf069e2f22301c001018204542ec46018b96146c5d340df8182045c08a8113000e024c000900f01be0cdc5c885430a720c7c1e985950b262f1c5918bcb160e0ec41b78b1715690cde0608117022a001c04981b084ab)) (q (ReplayFast.packedGroup 6 0x2c6c58a8ad302ee2cac0928381047207440248b1d0012081c53081af14660aa4318863505220b3c36d86a10cc6188434186f302f20d7c369855f05ea0bdc29b4049800201bc80d8ad90b2e084416b82c5010e012406840098a360022068c5930b2e3fea060c00115cd021657184dd0a362bda041c03700722c6a040c113012101ce0a1816680df00047478ae88093006c02a40459ef201ba00ad0031f860b5c13c400980122cba000c0011e39002626e8b1c800f19bc2ea4001800216542c980070012026404d8015008a18bc5a7806106de069c0398bbd01ca2e3426e804912a901ce10f82d90661011600a8009013220ba00ac045000e002404980150b2a164c5838b3906de2f0c26e8955008a005459c80070012024c583836f178613742ca85930093012454540458012026c5d180090126192a00ac0d10013001c00080e3002a020c0408009177a26b403983871f3a03942f6819103610026040801501c6001c00080450b2a16842cb84f9043e0b1416482cb04a2002428985df0182010413182eb1d1a02440428f5d0ed103060418625010a099c7cd8b86810b2ea41c08bac8013087c27c80010012177c5cb83810c4a2e6a040c015010a0054000808104aa08742ef8bc106fe2f0a040c2df035a00540408083000200d42ca82cd16622dfc5e38bc1032210dc1e383a71646027c5aa85f30bf21bac36485d50c46012c7b3802b08fe0302166c015000216541c28433178d06b600a85fd010b40bc59c83870706184c2ca859315a901ce79f8bb0802b038c0038501002a01cc5de89ad035a021425181b1806a01142ca85410a72164c2cb891712aa13ec0d284dd12a63ad475b84b0810b038c00a8073135a06b45de8501000e016c06c8001006a16542a085390b2603945bb819112aa13ec4a984b1063e17047c08f510b7a0212039c0150a02001c00080450b2a165c10f82c90a2601cc02082631eba1da40484073802a087c07180010b2e14040d88201059a144c16282cb09f2016c01a862517122e1c0ce810d00e50b3628081b10402000400a8597043e0b2412882c50596099e01a85c68363000400a8597043e0b2412880350a26177c0728b9d0362172c13585b9172a0d2416641b18a0200040718015043e03942898b9d033a164c287847f0bbe2e5c2cb82c904a213e402d80d9006a150429c8b770c4a12b47dd86431f023d6a00ac0e3000e016c01a85950b260d7400a900f168a02142f486ed0cfe06c427e85f109fa06c41ae805b006a14040718015201e2d1404285e90dda19fc2f386eb0bba001c59c8af917860dbc1338b0689fb176400a41b186ba016c28080e3002a403c5a28593043a143c12a847f092e2f0427e8bc881833a445df401583620d7402d803501822bec04285e90dda19fc28080070b2a164c5e08b7f1d6e06445e180151d222efc1788358802b02142f486ed0cfe11fc00a85fa83630d7402d803501822bec04285eb0db6188428081b116fe2ce40c884871ecd06c60608afb06ba140402d80350b26165c5bf8b911672064403284870bf604dc0e681d11d0903061ae850101c6016c01a80c10bfa412c04285e70dd617545e08b7f032204f40d88e910a262efc7df8bc88bfb00040048b9086bb0414308835c81830304071904b0a02016c01a808516fe17ac36d8621006a06447b384850c91030618f80c11721140607182df1e2e2e82072c21701c9128e0c884a285bf038c5d142cd863e2e6c5cb8b1d05e63d2c1d885fd0cf20cb20d6cafb059a2ef2071c007000216542c9822101c6010410781ad05be180459c80910a0220da16fc20f063e177c28d82de835b038c1078001035a181c7928fc106b906b6071820f201e01041108007000216542c98597035a28c479282c505920b2c128826b0c022ef455a85df0122018441b84dd0e6a2d6407b8b0c956b00045a68b1d013e02447fc806101ee2c02518c1ad01c6083c0208221000e00043008b390bbe28c404841ad81c6083c80780070002165c57f82c904a209ac28d8bbd16062ad42dc81ac956b0c7c29c8543083a0f4c55a4b0395fe038c000820f0b2e0b24135900f000e016c01a8b1d0bbe0824594808515f223f42f44ab580b616542c9809f07622ad428180ae95ff038c107900f000e016c00080350a362dcc04285e90dda19fc5c88b390bbe2be45e14a3194622f0a57cc2f3169506b60d68b9a9067108c55a435d821a2f1a071c35d0b2e084400082c505ae3c8c00385950b26038c2ef851b01222e145de8065106e13745bb40e386ba001c28d8bbd0b2e084400082c505ae3c8c2ca859301c62ed475b8bb70122019441b84dd171d038e1ae85970422000416282d71e46001c2ca85410a720c7c0718bbd0962121c41980908587153c161482f800208442cb82c505ae3c945a846439ec202122fbc2071e150d7600380010b2a164c1ae851b1f8a20bc596435d800e016c00080350b2a0d745e38611020a146c21b8afb105e0e9c0428bc10bd63ab436d8b230bee190a1aec00700b6000401a85950b26043428d8afb167202142f486ed0cfe20bc5e080431d6e2f0c5188091041a0d72518c5950b26019481e8836905f2ce45bf85950a8214e42c98597063e121c258882f10662b145188091041a2e4411981a5135528ae33888fd8dda19fa339c065041a02421aec35d1721) (ReplayFast.packedGroup 6 0xb66608819104f7009c0254255802a08b60638d3a83630b646c640e39d1e06c46c98d171b8e316c0638d3d01c60634100c24d1add038e04c81050402038c05e8cea81c7016c04f80e2840300ac10040e3840e04f401c804b0baa3d34797862f0b6e02ac0718f7c802f02ac754801684030ddc6fa41b19d1e06c46c68d1318a2080c02d8191013602f4674810b013e095401c81391f4e00a42ea85d70b763d3479782ed015605cc1d3832b08fe03546ed41b19d1e0b640d8818b03221aea098c63102623d9412885ca83633a3c0d8822d05b218cc05e8105024a027409e8039040201740d7861f0c623dfc23f8fa11eca40440258053000600ac191837719f6390413d86488363304433e81b08c670b6400a80cb013a1aec09e81d30c8917de055901d01d104c608286330bee3eac098401585b208b40c580151a6609346a240158322062c0628c2b049a0052361c11502691ace28e85a68c07090415240af84a202ba116c2d9027a0804359809b045a180c65481d5035e3ca42f283388d7b031c664467b8096009c6644171827a3cbc7d78171036a094414782be8c0708b4359809b05b204f410080c7199207540138602845b08b43598d450cfa19ea02ac0e700aa06d2116c6b3034e045404d8f4f03a208b416581348d77093461546b98c4a167a359c6b3183a032c6a246b3818a1aa60638c6688e31ac42384647827a19161008645035d0b6616c868d187a065c323466d88ee0c72323c0e51b4100160358005035d178e04f81050bc217742f18f65010617dc05480e70262094414782cb057d0b663358d390d1a30f43548da0845b080402e822d05b2191c002866c8d531aa40e980e48d570be418e46a98402027407286a1827600a4301c1af0c06012a016c02d02761a760358ff5035d1a360658da08d0b167c31282d08d070ddc6d9467f85fe0bf42a6467d840200a40e9813b035e18c430d815a8b2316c42c8467b849a34ca336cfa1009509ee1d3833a84e709cc29f827a8cd7031c6d04669821a3c8216cc20105b1011602c80448bf700e42fd465f80863a9a32ec3811e9119462cb8eba8c97010c0484649820e2d5219cc0590671187e103861e8c870004749404f806a013a025c0350095014601a8050809b00d40264053806a014a237c55108dd11c62a8847081cf016c0734171807205c20d9c05d036506be02e81ae81d3016c07440eb80b603aa197c03b065d01ae02c806a86b7017c1ad432d80760cb2199c03b066505e601c817882e700e40b940ab806e02aa056c037015902a601b80a886b3017c1ac406d80b201b2038c05900e10e962a983a48747154c1d143a18aa60e820dac05d036915ee2a7857a8aff153c2bf439f8aa60e7a235c55108d511b62a8846c8c831b8c36a463b8dc619422f5c6f30bd5050637981408c6b1bcc31d460b8de6182a2dfc6db0b7d186e36d861a8c5f1bac58845b78dd616da316c6eb0cf9189633586688c4719ac32e46218cd61902307c66b0c1d186635586a88c2f1aac34e46158d561a32309c6ab0cf51836355860c8c231b3c36146078d9e1aea302c6cf0d65180637f86bc8bff1bfc35c45fd8cbe1b322fcc6a10d9517de364861489ef1bb427b45bb8dda16ea2f9c6ed0cd917c637686188b3f1bec2cf45ed8df2167a2f5c6f10b3d17a6377859e8bcf1bdc2cf45df8dea167a29bc6d90a6d170e36b853689ef1b1427b41418c2e050200bc5c3002d16fe2df80168b7716ec00b45b78b6e005a166c099006a0b322ecc0390bed172e04f80371e61171e0208fe88b830194762418180820602275c59309d506260208188830b01040c241838082060a0c3c041030d073e03281ce838f01940e341c980ca07220e5c065039516f60328e82839b01940e642a18b2e0a82202c595080913be2c984ee880f165420344098b2a1022201c595080502de01f80b689db164c27644e98b2613a2153c597054d0a8e2cb82a2853f165c14f40f180c603c2077c06301dd03ce03180f288171654205433b80860cea004c355001116e60008f9e8b430c0474f450180022bda27ec00115e5128e0008af0878f0004577435f80022bb21abc00115d50cf60008ae486630004571432980022b8218fc00115b10bde0008ad685eb000456d42df817a380216cc62d035d0b367d1804a85230934656426788ba009212ac24d1ad106c61268d08835b15ac2c441a7834e032c70041a79b5a37cc6928dd718ea380404d813d00b6064410181a70c8a06ba0d3c1d302ef09346be412583a23d3a072c24d1abd038e1768329074e11fc6fb80d580860cf2068c433086a0e5c20440559fee1812024c5a505c900566f4819118cd002603785450a7200247a18014801300240378fdb01823bfc02a4009809214e42a28009017609e2042c65f0d09012606080099d1e0944004806f0b2e084416b82c502463c940008ae11d26012400085950b2625547f88adf031e148457a404980022b7478e85950b262b5c07b88da80130024037859704220b5c16281231e4a406c7c7805f009240241ab8f0f03a23a3c0008adb15ba3a4c56f8ad7013e00b407b809500d603a42ee80838dd617fa024c59700de084416b82c51e4a0124091808309ba146c5de4083969a2e6c06a843d173101260008084801301bc2cb821105ae0b14091901b0106088402f85950b26)))) (q (q (q (ReplayFast.packedGroup 6 0x99e120829e84ab05140e4422d80be01740bb42138dc21b02100c05b00b206d615880fd825e03f20d9c6e10af905de22584e482e30e3c1fd415d807219dc7b68f131ee600340b9415b80be0e0c317413188361022092c2f91d3d040e24486070b85020e0778d2880f3115c274407787fe03c203ace990269014e08880ee800b3c1c7bf800480a3117c1334031893a12842a64015860a0c0c2a64011802a014c0088b971d1e314404c80931a7632ec1bc8083026a04546eb401180a6005401880010132024c0088d05194e0de40418135022a3492008c0530062024c04c80110d7a32a2008c0530062026403a807700f2004400a8125020604c46a2821105ae02f47f88cdd1a66027c014805082630b6c3614125831a06547a781f504a9040e0298031013235240638e0080a3084416b85211aaa049402881030baa337408f8170824b0d3c1bb8d4c820704f401c80510402175423f8f4d0b6e02ac17683a7065603546a7408385c2169a018c05300220054041803102062fc404a86a91839040e06580c5024900c67478c6704220b5c7f88c2b0062063c098403184220b5c7f88c2b027a01e47a781d106ee06bc64086310062186c08141318a423262092ccc9012a3512074c3ab015501ae08a809080a7004400a805301d201ac6e78125032a14846f041259a26049465d80270096175c783806d01ee08b2092c2d704223fc46b4813900523e9c2eb85f102073d3c0e8815a81d3014c62880cb1b9d030e11f824e80d7014c6eb40558b6a0b9a029c011002a015403580530186329c07481950a4234ba074c0270096175416e8d1e8187014c10880c3031a342468f82d71fe1030e0298d1f0422081c16b8ff11a123e9c06185d5020605c2061c211040e017401c8fa70baa18bc0b880e9024634b2029c053020604140618d4505b604d2061c0530206084416b80c302ba099416340c380a6042c09280c304250496029810502060844103813d02ee04946548027009617547978faf0bb206d4128828f059104960bb812500a6040c108820705b604c20bbc0530c8e018410881b302b90496029810b020a040c108820705ae05c42ea8fa70096009c09280bd1945049616b82111fe233840618d3280a7081c09e8053024a06540bb85211c4505de16b8211047207440d78f290bca0ce42908cd8824b014c16681250cf6175c7838cc91a8a009c0bb42cd80a60494108820705b60454098c1710baa19ea092c13d040e04c41664053840e014c2ea813d1f5e04940d742dd840e04f47d782cd835e074410882d70471014e1088fa700a60b3416b82de80a73e9c025805300060b7416fcfef1af10b761088207027a017401c82d71fe208e40e880bd035e187c67086311efe11fc7b2901101560c8c1d3833b1b010b360ca8ff104ab14846c2406b9a4a0154008806b032a00542908e3c84270634670824d19e105de07b806c8263081c02e80390c623dfc7d08fa52022012c0298f7d0056009c191847f19a63a4466a406b8022015416f806a81cf3b54167406b99f201ac700809f02ee081c09e805d007200a47d385d51e9a3cbc31785b701563df417683a7064e11fc06a8e3480ab004400a808300aa039c60840e98712146c69840559d1e01545ff80bd18cd0156633809f02160844103813d05ae084c5f880c7183a03dc02a828f026203a2109c3c706f20cda074c0e9047107fe228847882bb04140858cdc81d307440d740e78196347a069c2130471020e7478c74810300fc040406b821633e2008c0151b1a0044104851b1b7d00466c680151a1a1a3461e80d3196e36b40738d3903fe04140ae82110126009c01a805b0a3636fc11c81d104aa01ac00885dd010618bc0748389070e0fbc6dd8db502463abc2f18ce483ff0b5c6d0415d81ee19ac69c40d38d1a30f400a80d302ba3fbc6af415d83361a72073c0150c8e36b2069c01500c21a3461e8d0d1b1a034c69c815d1b5a0844073802b0d05039e04c8105059a012c16585d51e9a020c0d98ce5013e19242e580e701d2107c128828f1b76048c15f41b3807e047c048415d813200d402d8fef1abe04ec0148f4f009607442ea85d70d423d347d785f103fe06cc0ae8dad051e038406e85b705ba0b1408f8ce51e66172a16ecb8505ba169c20d837b127e0c3c6d94647822a0b6c108864681a7368400a8d0d0d1a36b408a8211187a3fbc6af802900c2030c0698ce51b72042c04f867d0c9601446da85d5075a3d34055467d8cfa1a762908dbc8cfb0d440698db88c8f0b14322c2c70c67091415242b98572024219bc5230b4d0b66108812301210a460918336805b115c2774015805a00546f44201824a187a00ac02d002a373a0d8c67f0639069e01380f70599038e22884ee802b00b468f81b1027a080c07181d5035e3ca42f28097002a03dc03840e3805a332400a81b1005a3a3c6338191013a0494323402d81c6069c6c98d171b8e32fc10380c71a7a03dc04a820103b200b212ac02701261a720d3c0e3034e06c41018255013a0a446898ca7027a07540d786311f42032c16c42918c8a0a4465d802701ee064404e804b0bae3c1c0364291840604f414880270c650a460c8867d0521191632280cb18a1191632280cb017a2ffa322c13d0406032c04f8105013a2fc40ea80f7035e015414781308c67027407b81d50d39) (ReplayFast.packedGroup 6 0x1b2e2ae84170556153c03380650d9617ac36f857d07d21c5c40280e30ff91c5e11d84170e451b2e033806509e6204c071881883bf105c26b82ab0a9e0a2441b806700ca0f940ef87170aba15f436f86dd0bd639d427984f510861b2c276471787ca105c2a78b090f5a17ac36f857f09821e820efc06700ca038c1f284170556153c03080630e2e1d3c3c78e710dbe17ac27985b50b4e1c7c68781df19491e3e033806501c61ec40d28dd3098e1e823a7c2ab0a9e12cc3a78b090f1717ac36f857e8e9f022400f818100ce019407182ab0a9e018c73886df0bd613cc2da84c90b4e212c38f816f1a151c5e20b83e50556153c38b85eb0dbe39c43a7471780ce019407184f30eed135e144877d0f161c5c20c82ad047615742a7806700ca0f942be86df0bd61e3c599844709de1e4c26b84d91b9d1e3e033806307160e3c098878e960f01840328b06964739cc3dc4b2180ce019427984f50f96038c3e2471f88361c7a58fc1b30bbd2c6e043806700c62c3c21a840695f3112c23648378112021c164806e8e3f20dc39f4327864e177a32cc38f0741020e32c8089010e020c1648087016e02f45808af90e891966041871f010e02dc04482bf0cb202f458d448d891a153258dcb190e8a0ab411d806700c62c6c311829501c220ec58ec39702612c6e0318709163620ec0708d189637019c03183970816107476c4b1987d61ea62d88b028cb3021c05b87b307d602f458185a5161e04d458c87a88c0b184432c45e78bce18142354b0782ca07ea1ffc3ff09c12bde7c285aa95d30184032823703f11c8e1558ae881071c8c041808701120b243ce4af581c20694687483781c220da3cec5a51fc11c8e041871f0112021c15f87230e361e74156840d0a9e01840318af50bd6198c1688127017a2bdc68c4af580c20194584877d03f207ec11082cf0cca1b840b287ad0e9e130c583857e8e47020c206854f0e3e029c03080650476157457a87230552096c327863b0cae17ac3328e6f059e08840eb81f90e2d2bd60438089057e018409a80bd15e92c66031871b0f3a03840978d02810702fc0414b158aba2c5258bcec90e052c5612d857d162717443744083810e022416480829613019c03284f309ea2c243d84b11883a3e1a041c087017202f405b80830e3d1cd621083f681072c3c03080630106204439a8d271a9603dc6684b0f80ce018c586c3970811020e04180e10e5a0f94701408380ce01bc04380631a4e340c21e80d101052c2e013804d200e0ce2584c0e30f5920461f28810960b0aa45824b0787ca1e8a582c55d04763b5a57fc5cf07411c7e57f871e960715ac2c64aff817a2bfc2da8b028c8319043814b03810e02241648b028c3f187c2ef46d78dae0e7a16ec54f05b92c0e05e8fdf15fd2c062b583eb0b66163257fc08701120afc57cc0b900c22bd657a8af7998603dc69f4af580c63462579c2150296060a578caef0286171c2b8820f04720b6c11f80b904ed2bbe1078ae495db13cc575c4fb0bd61c0456f4ae989e606942f48f9705252b9e0a881530a992b960a1818287070e0c179848706652b8e04f861c95c3106c2024adf8abe16aa56ec20d03de2b6e0a281c695b312ec7318dc1090e395a56bce7f0af52b5615782d0878b0e641e283050a99097e01f80430795095e12b852f04bd2b4e1f98358956b084411c4a3384220b1a518c6190bd926b603282170121213e2758eb68b7716ec2eb461d806e1872424c459107f15c42a64831823202da353c3bd06751a9620a84410d4a1a9c34486e1074a0e841a0852d0af120be15a8245053d174e2e98e70904b05bc6cd481791360ac45004801889211b239dc38d07ae0e8237fce751f8d1bee2ce86f5871a1bd237cc4430def186438346f587ae3f1c1d086f38d161c0a378c56d099e1aee2d8858a880b0e5c2024647846e0baa272c6f30c8e1aec30c84e5109e0f541f586f08de71c1c32384e5109e0fac7e388248de32094377c42308811bb630586a48dd7085c163469985520a5a180c3011d41162626785888c8f205c40084e5109e1a6420a83e30c8e20c42ca86e38b62169a36dc4cf05bd1b662a4847c8daf18542f6469980b6017c34c81710dad1a6634c86d7883620c234cc6990d160f8c20685a509ca213c1c7839f061a0c4441f84cf08f214ec2c446d588421b4e2078442845b13c411646cf8b26169a366c6890d5e11ac298839e8d9713e42d546bd8836155c228836508061af427446c981661b162b983d28d8715cc13b46bd89f210742d444e589ca1aee20a88168d5315cc05982768d4306fc152468d883a1012341c7010b59178e22884e889cb205c1f284a1102e0f9434186471062017c02e8441083a178c36f860b0d121afc1d085310d1a166c27288490d3b106c1b284028d1b016c02c80ff0e75178e2f188168d07191c418838b072e0e84412867d8d1219ee21186a5088119ae22a802487f310841fc464b8c2a1b9c2be464780b6017c0b8838f0d32187e34583a08c370f942f8c5570afa17962ab85d38ba61b722f1c3e50bb3155c2be45c3842e0b122dbc5b50b4d128635286a70d121b841d0852d0af9127622a84530049080620b820087ff18042f4437b846602420b8c41102e10cae7f682d0864f1b8473842ed837e13aa170c40d0b4d0b7e228847a85bb3f942bc42cd837e)) (q (ReplayFast.packedGroup 6 0x30d4636870b890a1c2a257c729019e0a2438784ae8e832ca4621470f8082010c255803d07d22b6464d8c3f0e17063c3b945db80a6144c29085db019e04e6020803f007a30d45fc8c6f18ae04e40838387090e062c04e870b1085176e02985210e522d54020803d187e31740c585e0895f1d0409787ee80a7014c06784af0966176c1a3870f0afe1b9c30c8441081a2d0c359470f8bb60d1c25780530e52010412687790e1e06340cb85211b291c3e6b081910a4235c22edc72916aa12bc5a18729008601046db85210bb637e2257c0530e5212bc38780cf10462d5440a482386860d1c7248e6106d62d2c72e470f8082010c2558351069e0d2438748158116010c72a84350ade208a387cb430086033c7218517164d12be02984af102a033c1a88043008236dc0ca82890e1d2056394881516ab0fa41f1881a909b16d440648158086033c72b44af80a60d0c1a48347095e033c72444af868e1ca402980cf06920dd40208dc116861a9424384af1cc51a9642686a510292d2e179837f011611fc21a8433074e0fbc5a58332895f145c2d344ab895e14ec25545db832212cc3bc857f0dce1864220840d0d650efe1b686b280a70efc0648b430086176c0298e190686383c28e8b2680a7010c2ed8b4301160d1c1a68e1b1c160dac1ba851d01a2203402945db8bb60d441a38e1c8bb738641a48e26877f00fc01e80d7077e1ca41f645c98b920d3c1a18e1c8b93382c1a48e1282b7010c020803f00660d0c0158d9f19de350c6f3820b0132041c02585d50bae176c0ad8f070b92385c118836f025e01b466343bf87aa0efc1a48343168601045aa8b570a422c8c3368d9d03223792336c01d0cd92c8e5888b2296af01046d38e1303220dd419b8dee96ab1ca42f0c7790d4a1d7a007c15d001e0cca1dfcb430086386c1df85e096a7010c0208d9f032a28c42908e1c8bc3022c21980430082367c20d883d0d660cdc28b8e1d095e28c470f84830ee505b66e681d51bcd02a602c802700da17842ee8fa11eca18bc025816d01512c06264856f16012d462ab85a8969f0d942744b4d874e10d25a5ca2b06b12d26179835895c7042c5714b45811603c25a1c08b007a165421984fc967b082c1018c6f0a2a315a2ddc5bb00992cee20a84429673103c7c447a5899a1e92142c56d050a1ce2598c38d073d2c262b6828116111d561eb83e30fed1c3e3aa808b008604d4387812f1aa108be7a2822e9047022c021803f086a2cc42194729851a1ca401e8b3918d61ca459c803f00860f2c7128e1b19ea0d1c1d687f68f4b208c3d2816f0ec52ce60458043007e10d4219856b16630e5c1e7483d8b2a3b42394c3eb0e52161c0458041086a3694394883d011610d42c380430a26386c2438e2c907b1ca42c3808b07d610d400e84cd099e1ffc40a883d063a0c447084729851a2cc404583eb086a023439482c71c091ca61ea87390aaa16b438386190882105420b8728966302340458041007e09cc2b682790e7209141624b2f9db22cb61678b2b8c4a1c22594c18b18bd2c9e1ba85a6964b07bc11c4b23808200f461a8d91032e356a588c191031a35b236cc1650db2093a584c041007e08fc13c4b018086010422784ac9463010c01e8c650322379a0aec20302b9210e10185fa906f042c76b48218a8e152c0aa45ef843617ba40ccef30301204e01b810f1f990c26184854c82f3081c0bc4637835e18dc2fe850690230cac2bf480d8b2e169a404c5730a991f2e188846b889611aa3e2c11513591b3618886cc8deb105437a47bf86ca0df23dec40f08420fd20f6c4f5055e056411381ec805b019c032802c8f63385463783431c3d1e9e61a8d9d0686367a3d1c4fb09111e666c48da109ba36a23c1c16f1b4d1d3e2b487398b66162a0efcae903bb0a240ef87390f9e153c3c18b210e9e1d4c59187990dbe17ac0ee84c70f71077603080651ba607746664799882a1ef23c9c54f07d2105c58f474f8512077c3c187990112007c0c087530e9e05bc3e384c90f8a059c0ac8089010e0b246ba474f8f0601840328d89196607542908d908e73077c3c187990512007c2d987930e72162c266874f0f8d1e8626e8d988e9f133c3e281670ea605640b78d5a8e7302242b585690e7e1cc474e87bf0f8e108c3e5850f09f638b2398c06700ca14ec27741df83be1cc439c8289103a1e5403380650e9e038c38b88528e9f1dec404881d0f2a008400f8847063a059c188874e8e2f10542a987168efb078465c474f82b235da398c77d05121d3c58087308e9f1e8c3be82890e9e2c040438063104210c43d0474f851216cc767874e8f47019c031841d0f46106c20347a38efa0a242108b011041069e08281a68efb0e9c1448089010e1df421882c9084638123d0c0e11a411e4e044878f803e06023bec3a70b660a243a7c73f0b16106c03380610042133c18e837c8e7f021c03380630a7a10d4205473983be1ecc3be87a31d9e1e9c58482ab082a154c2f686150e751c6e1c683a08d9728c42214537994a076468344d78a6e0c9e30a839e83bf135c0ef871b0e5a10541f2823b0556153c03380650e461cfc071873909ea0c9a0efc1df0d961e8a38fce8f01ad1b2e0ef841709ae0aac2a786cb09ea167c2f586230dbe39c41ef880d0e3e204407087468e3f019c03183971622102a38bc23b0e45) (ReplayFast.packedGroup 6 0x2c0630887050b552b660978a31865639c2422c5eb0dbe3f623fac3e307ca2a4a3e5c3e307ca2a623dfc5571d011e0e25e876c8e4b0004392473f80021fd207dc12f01f51cee1ee8a9c8ddb04bc22286ed01f51a960a58215039d19761f183e507ae2a1209ac1110269191e2ab8b1e8ba7158c2e945ef897a1e0a1dcc55b077113f64228ad887f313c43e543c788361efa08bc11708690ce620783f8865300ec32e431f8b6a191a0adc56b0e7d037e08f85ee815f105439d403d81260ce200ec05b0b26165402f8b411d6e2cfc02e8b37201e2cd406f8b470a8214e4518401b8b2e006c2c9808d039e022c73d8f53007e00f418f82f5013e010c1af801d0b2a3c541e3837f0d4a0104194820302b613f421b83a7021601bc7c68f91015e0b222f0c4910bc101de08e80768b7b08542de4a31890e12c427248fd828606020f4c63503d120a625c815909ea200240bc20f030d20560a181849017152c13c47db84820a820bcc13d02f11ec640b82a9055a22a23d2c2a9055a22aa3bcce231c5e13746e943b987b60e341dc47738ae615c406a47638ae2113c253475f823a03ba3aac45b00491cbe15282c8892b125475045c182961702387c5b10cdb0a342c5465988ba0d8c2744643837e07da2f0c53b0a82151c779820f0305176e1f283df10151726208838f073d150e02c805f196d14461f7835887070b441b4c66504bf1b847ec40538c32199a025ce2d1c4213746e84033821e0ec4055400f83e63d3a000c001019e003c02580530086010401f803d006603046328c3517f2318c1c285e1021e0ec417785130a421ec462b8487066619e412f8bed06a70de435943518a22169a12fc0590406025c2e2415b883a022c021803f007a00742a185390b2a0c7c1b48e7b07a60ec4321881e801f00040ad80cf001e000402180c91a85056e12f800f009600040218127019e17245a985130a42056c70f425f801e012c0008043019e382a007c34300a60e1402580010086010401e803306a2043c1d8825f0b92367428985210f623794243809b0322003c0014351807e033c676404b8096097e067800082730694737404b8086010401e80c106ea012c6328b530b4e1acc2d885171c3a1de4255870e80970004029804b007a0dac633825f18da19b406485130a4230a409c8c1884bf0bcc01e803f17f2010461a8385011600cc242865d0ce223f41ac83ef07e603c4604404b80a60e141bb836b008200fc01983490096388c67b8da7199a017c08783b10126097c0018dee84bf01046d3803f19ee0dac71180330a3638bc10583530705012e1a4801d063a0c3400083d50cda133c2908b230ebe1de42bf84150bb50006000804b04be0dd4021803d068b0d14632834d1c150d161a3833f18c5097e0258001008600f46348e1906ea0d0c70740a98ab615f2025c0010b4a20f45a2836d06f20dd42068053083a097c01f803d018e0a3414480a900960d141d88c01068633f21a2c80b0e5e20a43ed84a102bb04bc22240a98eaa2054405404b8086010401f803d0066323467f8db71aa2335c7278d2b021e02641c0809f0151000632c805302ba0d1400083508007026c0c882030c5e18742ea800300950d4620e825f06a2010401f8773069237ec6e087631a011dce20e825f06a2010c020803f006637e467f8db715b2026c087819104060dac1bb8e4f19ae017c1c08e8503c21dca1a8c04306a20d1c1ee87a5087a031c6a947a5808601043d2843d018e34da1a2c15d00861964029841d04be010401f83451c3233cc6d18deb0ec70ec40c88762868b010c029841d04be010401f834719de367c51883ab0ec50576021803d02ba03046328c69068a1acc636415d8cb2014c20e825f008200f40ae80c716520ea458087a5087a305a594c043007a2ca20aec043008200fc01e803318ba32346008c3f070a043c59e8c9b068212140c98c8306d60ddc64a8bf30cba025c0ae4b3d807a128c359434b868a0d2c63f47a587d220a414387a4965310f460d4b01807a0d1421e8c208cb3196419b4ad995b2390c1a88e4495b30d341a78e56908b0d0c1a483471c91210e09e85fa9047081c7be400180021aca40ac3e107b2206a3b9c24d1b051db62f28fd88e1f12ec3b9470d99220cfc64346a5807a0cf432cc041007a00741b4800980120f1a309c4110cb11786636834118c5176e36f85cf8d120e92054c0f7015112be2e7857886a719d47b68ea91ee6002c0554053895e014c021803d06a631940678c8c895f1ca45aa43538e522d540298b43007a12bc2f08c6d0d660d4c2068ec286a71ca402985db095e00f42f08c6d0a42315c04e8041186a144c6378487070e2cf401f8bf9020e31ac04580330d4a15fc35a870d0c260d4c1778f731eda2d3419944af819e12bc029803d049a30b2352c72900a6176c2578041007e00f40198c3517f2041c2f0857f18da1c342898521167a31bc62b8387090e02747e686a50bf2132428388450e17112c278846c8bc300f40298c69008230d4394801d0682121463183ed063a2c0435244af80a61ca42578b550bb700f42ed8c69019230622edc0cf018e307a257c0530e52010401e85db095e146c3858c4318be062c3bc83e90bc11c2e0ab83450e1e063c385877909821db43f7c44f08f51c3e020803d187e033c61a44af8086010401e84ab095e))) (q (q (ReplayFast.packedGroup 6 0x2245944d9582460b12697c571095930066978c009b1b11540b0847a9b0b07ec0fe847d0466115422881ce988715cc6214d8383f607f411981ce9b031f6c08a86ea9afb050c6784d79847e21226bbc3e50e7d35c60d281e69ad714242754d678a5e16b2660c06300ca0a923becdc30efa359a17dc06705f532f609182a0995f32bc6e48cc103b235c2657ccaf03a6078465e4caf995e07546b54d75882a1112202c41d080935be04482389ad3114c18d84789ac312ac66a85a090130e5c4044bf399aa2fca6afc20d038d35560b78a5e982f0f9460b4d53811e08e26a7c14503990bee17d80249a1b0f946864d4d846e07f26a4c217039d34be1f48d2498b7316c6974d45855e29c262bc5ad1db2315a69ecc691bd606446d14d3b816633c43618d398436060a69bc3d507960f723c5c54f0f1534ce15482d09a630aa43a34d2f847e2022695c2ab0e8d34a61b385e2991b0d046464d278dea24ba692c9d307ca277a68fc3e3128d345e2b88d050a99344e2118a2c96230be4683418b831630a45888d5a9a1b0fa45074d0987ca2642683c2430049191e2a786469a0b091c0124b5793360f8c4d146c58a9e2d5a0c5c18b0d89340e000875a98bb155c62e4cff88422a32001c039000533f651c84fb146d062e0cb818b186933ee1548a3099f331b46f781911b4d33de210890899e7107412f4cf18ae63bba677c54b04e933ae36483ec980330044f4465d8cba291c1f18a528cbb0f9432e4c578abe27ea362cd911622315a05ac0b50d8933a62108a628e0718ec3814ce5822a0b1266cccd91b22065462b4ce1847633760b78ebe99b3064c0ce8c348573059423e425f84be2d4215bc2b705712a7654e83e707b62a0a54eca7907c22a7266bc31108d530fe1c78411187d33562b784a889bf112c26f4cd38ae212a2668c38f071a295261fcc3f0bd1333659585aa97670abc5d94cc98ade15343aac4590ea92f565ea80248bcb10a42f24cc38aba2e9a349c02302cd0ede34983b6997f14d41fb4ca589e205646524ba7889613c45d34b8b971611b25b6cfc716da1c0a610c2af184132562788c94997718642204ba789862e9a65cc2c7043e086c2554cb78c6a198a656c39908b22ef2654c399109126de27a84f1136d177631685dc994f2bfc2bf4af982b22be42bf4ca589863252651c4f509e2268264ac57915f339fc57c4c918d120e8237cc6f90b592e6e2d8856d05022e6a580cb010d63112c270446b8d6211aa244c16f0911321e011839c96bf0e8c5af846a864f0f8c1934c7f802a03525bcc55116f1317e10e881898bb39e42be4b5588220e3c5aa847c98b70e64743405380a618a2621c3990a99186e210861a987f1a541fb467d87c619f475e4c2d850e163a2e0c5c104c60a7a375c2a50dd60a82615c55f150130861138b2e82eb17ac0ba4c1f8ab612bc75e4c1d883a11022dfc21d030104ee09d85bf0c623ffa5f2c14517c9306e761857c907f113c41f4735871e1cd260bcc17097612f44974c1794ee131c4a14c118aba15644f24c0187c6277a538c227059d19761f48a3a87bb197453883dc967f105459f4bf997da0a7a5f9ce9f09550f7654f83dd14f52c7e2a78b1e97e3018c03282a297db09240124be5841a07225f1c4fb15bd2cb659685aa97bf3a7c2564bdd8cc60b5259bc3d7166d03ee20b80fa97b7238427a887e8ddb105c3764bd9844e067a5b7c42116dd2f5e2108ed897ab15c422d854c97a7103c20b88dc97a30a94150821703912f3e4c38e6b13092f36260891e9797103c4314bc9881e22b25e3c549053d2f16760857c978739fc2bc4bc1882e22d25dfc44f099211e25dec56f0a992ee627884f310f52e962788ba4976b1834770443f848a0aec14f4439976a10fc21c8bb785a22cac76c4bb59ce228c436e843b16892ece1138e889763103c20b88c695af13c456b846a8da313d42f5432786220c9c23546b586220fe4193c3270d69119623286d0975f0f8c188839e975b06042564bab89f6157c2d44ba9871e1b5a5d3c1591d012e9627989888c8b03c432282a297132e2435a4ba3884616a25d0c4490ab23ef25cfc4f30f2519ae335847a8ddf18643774b9d8ae209e20d6c3eb035916262b585b10b111b5e2a986d6820301a40804b9b899a162a5ccc4c107f12e162ac8b8486130c1c1844b9782ae2e1a5cac58b099a2a3a5c9c44d09f6137a5c8c245056a0a8231fc63f03d52e3e000879e971b04bc34242d3844207da07ec60f0c4a04bc15882a501b203f41698069044207e25c5ce7f0afd2e2630a83a4970f113c264847a970b12d42bd4b3788462cda5c1c4230d951916078864497030a7c08d80f096f3112c2788b778d6211b25bac5690961256626384bb12b12dce2b784b096e3038445e4b6f88462ac25b6c55703652dae00088068fa300043e84b69842e2d9e08d82c496cb0e640124b63a01a15f20bbc4f102ed2d862b185aa96af11342ac8b3316ad2d7e30a86b484bf097c3814b5d84ee2d6e08c80f096b30c3423e4b578dbe15ea5aac30d07452d36265844f16992d4e15e8276969b15a42534a7187be0fa45384b4b871e1ef25a3c4210ed92d1673a8ed8968710a47024b418d2a1a8a59fc3e507492cf605b80d68d731ae41694b3b889a13ec2734b379f8e1bdc59d4b3586223af2594c08d00492c8e1f183d71505) (ReplayFast.packedGroup 6 0x15b45f441798c060014068835f096612140bc84b90ef606262b68df482f30224043801f108e0a141628183186d0016068835f0546121400281891096180c0448087059205e20c4c06700ca13b2002c7af0ac6022400f81890076021c033806100ae019403184f90a1e134c13280110a920dfc39787ad054e1f9c3e38b61055233345f78c0b18961c2407b8105012a081c09e86252022001453885fa8547022400f8189010e019403182a30a1e09942a4872f186d0a8e044801f0312019c61e806504d2311424084ed10950996033806509dd05e6044806509a6143c132817884d330c426e8c4484cb312c26e8c7c82f3019c63a40d18112021c03280630546034429f85710e5d0346068826502f2029c151835f0112021c0328063096609a42a3854907a61cbc6fa806700c620ec41583ad07660ec464b8c1307e236ea134c2a30112007c25984ad04d212cc25682a310821aec06882651076108463540d185460224043806700ca018c25980d1081614f42a3854b095a1cbc6608775058903462ca808700ce018c0684179810e05e4132843500ce018c58e4265810e10ca0bcc2a300ce019403184b302f2301c6288bf718a60fcc13241798cea12cc151826500ce05e42108c9684cb0224043806700ca018c1328cb90e5e02dc767854b081620ea132c06700c615c4132826b1a5e151c20586bb107505e61af82f306fe0a8c23f80870f66189c1ac86811eda3e94199832f074e0d0405b825104d605e461c462785e60dfc23f808700c612cc33b80b717ea189c33c832f068230341f98c848cef0bcc1bf847f0112021c032801f00c60e9c2b783330cee3c4c5fa872f0a922eb25fac25104d605e460283f318811ece010831c8ceb11fc1af80670042018c5fa8c0317fe0fcc1c282f306b21a047b6832f06820c745fe42a386be1ecc60782a30ce9034620d80d08ceb11fc033806318ea302c33a8bfb065231e2151c06500c60a8c041467580ce01bc0438063191d0ca6085809f076219d41944c0f8ad22fa62598df48f67318413f8089010e006403184b30f661dec3c784ab09f21eb43f98b610fb630dc38487cf032618947fe47ad97e2077a3bacd3b15d201ca301c06500c6180a0f0cbe9184a0784623435f8eea1eb41af48418112021c032806304c61cba3d6c4b30ad21c3a3bac775181e1eb425c84b70eb91eb64208089003e1dc40c18c3b02de0a043d64c0f908e12e43bd435f86be021c0338063181e323e068841b0865303e0318c0f00ce323c70f8423107620ac1cb840a908312cc35d8089003e1cc42b6850f0312324c2418c3a8eeb1dd442084c510053abe29f824e9d5b105c20a889a9d570e6c6cb4ea9882e22a2753c4c1178507c60f88211054a046c0484e9d882a233a74cc417082a23225e4c41717913a4e01281bb17f13a0e032806701c533366668d329cc3398475245e195e617842754e7f8566105c2f542319e8a08c2003c0070395179e22485e688d713c42354e7b8aba0caa3fac7f5155139e63fa8a749cd714342924af78ac60ab457b4e6388ae13aa730c1bf038a059a244c5650911397e6fb88170a49397614086f09caf3ba40fb42d3855239bc16781a305a539561548e889ca7086c77e8181029a093a727c1590e15392610d88189b2f04c43af84029ae30aac6b84d638a9a12c47798d629ae706ec1524d63843609a61348180997b090c1274b1382ca1fba3a0c55d097a1d045898fd8985f047465e474182de371a0cbc1970e8230ba0cbc197032206346b941979ac6065c6cb4b5188422d421dbc561076e16b25e1cb9907ce2f0a722c23b052535ae22b8d6a9c87142403c4e419bfe12146cd4cef8a7a33ba71ec219039d38d676e8e6e9b7f2d845958ad49b7b154c20c85ea9b6b36d46de8e51090e397a6dace351b6a12046df4e35890a120c729478f8f1e0242317c24d05d50c8e01d83230c5d38be04f80aa9c5b2b9c0e34e2182360a740774e1f991e0fcc6454e1587de03c217ace9705e9384e013804c9bf70d54201425d884222ea10acfef03e205520a5c14b042a060201bc037007209726fcc365026137de10e81868da7106458f422f8166035a027c09b045e013a20fc41f0da51b2e20b86ca96db0f7c5b64df585021aea6f9c459066a12b2653c38d07b6329a6bec27f047e35f458b45a98ab213ec2d446418c8216b26f7c2b105a1379e2a5853f07991c1630387049bc30ab42f54d3b84fa030a58bc27f1a75196e32d83f690370f6c40d85d8810b158c58b8ed880e30bcc1bf803b00be042c2e29011010a3dfc78383591ffe038403841cb86fe0bcc19641538396071c0a984e89bb7114427542ed88ae0bb233ac6751d5202aa6e9cb2b1a65374670484871bfd373e1aa84e88fef00043fb43b5871a0ed240fc4230842207a6e6c3e91d823bb25e2c41507ca2f126e4c38d15ff2bfc2bc4dc784760962358c4f10d5e1afc40086b102ae068c0fb4dc18b6a08dc292481b8dbe1a2459845db874e176c1eb881a81f70ac407d44df89e2137a358c4f10d612ec620a8bb0906f041441b466980b619a2571c05b15c51b462a886d09b77110437b85ac9b7315442f54db388b23a7a195c32b0af536b609784170885326e1f283e914f1323603180670811320e27e8c83191a326a33ec4150cf92ea62088ba89b33290c27d8a449653)) (q (ReplayFast.packedGroup 6 0x256253ec42314f910c620084309687042c71743fd823a0ff2405c53d10152d0629d85490a8231fa421c5b310852cce2118b0a8def1bdc6d64b2b898a159c192844902de122a592c55b07ca105460d46ef882a1bba585c12f16152c860be81548c3f154c30f4b1d8ac23ff459585ac908b153c42245df8566177a588cfed1a652c2e76c8b2b1bdd1bce2da86f29607375466781d51be12bf627884f513191e8e22687a295eb15442a98a7495cf01747d84ad3838a055245dc4cf08f5225e20686e29097052c13382a50436046c16348478502030a421c28b049e14fc2c648419daa096241dcd7d018520ae20b8874900708ec59947fd872e1a723fdc53304b11fbe33c85471bf11f9e14387c787d62c0a054c3df01510f1e2788cd6801f114433c8639001e0f1a3dcc4971bed1ede77587010cae1a5c65f82948f671ecc43882a910dd1ece15782ab112d1ebe0218b1080d301a40ea877c8f1f0e04569460589c218141494777847e35e45ea42b9893a0ae2088c11101e10fd61cd8e8686e7110c5a083f4839b13bc1b981fa838f008c0e381cd043219623bac3e505b91dc61568b1e8ed306fc0fd4765816209145a9475d8a120bb23acc50b01211aa611f827f0d511d4e13f80c28e97116419a84a68e8b08fc13f8cf08e5f0ac4154889e8e5b106445d472788462aca218c11d08611c4e29e854b04ed1bce11b82e48927081c24946bb813a3a1235cc1a504760aac149468d9a56036434685f08d170abc3684681837e13ba33cc36509dd19de20b8e9c8ceb169431ecf4f06f901ae10f806a87fb0ff4078420d841a2c9231cc45108f9129624f84a50a9918de1548e348c672b9c0e74627823e02da24ac21f092a00840484621802a3a7a300c67f004917ee104863689270174421448d8926123228cc3e51499136e1e083bb0a9910de4c183e5131d0fc61f2892e87672af4261894c875b2bcc57781fa874703b43ed432d80260cb20cdc19b1af6369c0c68c6c8337066c0ca818f1851066e6ad819b18690d7e152811b053d0d6666c8cf8865f105420b885e832f157c666419388662c6c04840e5832e0cbc0728193032e0cbc0728c26865f065c0cc819b031e30ca0c9c19318450ca615882a9113103e607c81ec8593158461542a78ada3be20e9c2af056221ca0adc6f30b91021e1f5842e800b0a9c197808702b60abc00281d30a9e180c5908753044e103c744415b8c061eda043c32f000a021c3ac84c70fa9021e19782a7000a0b241948e8303a6153c04384c7044e103c40282ab09e6167c3108d71172e200a043c2ab051e1184044808700ce0194031815b09e606941628dd71a220fc41f98f86854f0b241538005098e0b245838786865f0014574832f0e96131c3c3432f95d20b2430181dd050611840e9806500c60cbc0ad871315ea1d4a197c603000a131c1ac832f0f710d661648e8310090cbe00284c7034a2ba430181dd0506074c03280631a1e03843934329800a12f425d875c8593001416484c309821d72164c0050ee2131c3fe41d3800a074c3fd84c70ed10afe1c683db07410a9e583874a854739c47658e6e833b105c20a872c82b71ddc7418770800b00140ad802104ca115c750415b82b606740e9c41b163506764298087107610cc40e84210aa6019c0318745033a180c3e780e1055a34b426d8c3e833b1d1403280631a2a0384153415b800a00847508005004212cc2b48e9f07d60a342c740718a7e1524253401980c201940fc4005800a01c4151828d0032021c044878f033a019c03184b3035616c42c5856b0e62056c05b84370a1e074c0ca8da519c636846858d9f1b52120419441d3810e10dc04482c70ed22d0c3b241ab8ad21aea0cec4b3050a05e2072c195033a066c6ac40d18112021c0684071854e1d143bd80e510a600140cd819d032a022400f84b3055a01c40c1818103561d8c27c81d315d21e5427981a51ae218e47cb860109c214cc14941d3960e022403282390f2a06946b2824d1b8506ae044801f03021dec0728853000a0674423855109e206a43ba87f28353105c156812f0d7103960328e83108e12e46b5885080e31d140028071035603940d48065049a355a072c06701c906ae1268d5c8353136c002807100c20d240d48cb115fa32d416b87f3103a106472a41a9834a036e0498b0a80e300d4033806100ae01940318da11966342c6cf8d890126009c06d80dd06fe0bcc0d481ab1e4d00160448065003e0014741807103a6060c0f082a310a621443e78b070f2a069428782bf090612046c542bf9bbe12146c741e180ca018c31941d3800a01c4259876303a608847478e83011201940318bbf170e1464186815703c208e41428b91047e214c3ca87cf09e606946b883310c7a169c41f868b081a0e2c1d1881c83a73a3c5838e8300ca397430188530ef61f3c3ca81a5188e089c3f9827d189101c603881d303c32c1c00241d3811208e40bcc60303bd05b60b68cc680e301c43018089010e077c15f408383c2020c5f381d317d5020e0ea81d9184d01c60028e8300ce018403280631d1e05e44298bf101061f3c6398c0b18962fbc63a8c5917f606a40d281ab012e01c2153c6030f9d05e60028e83011212cc0bc850f0b6214920bcc089089e15a425688fd0fdd0016747800481a3180c1624005800a03440bc88510547) (ReplayFast.packedGroup 6 0x391405380dd0226105c09e8389021e15742a7877119f213c40d785fb0c6211247b28803075e02aa089c657055a39140d1874709f229d45b88dbd1f8e135453f8a91072e35ac0898a2b07a512d604b85d90dbe1a242da8a0f107a184c509446385661b4212ec5b50ba620f412e4207812e16d4600883d08c5025e1948097040e34341ee865d1cf20e9c25a812f10470f9445b44b5847615741688383160a210433184b50986195c41142079a4a025e1948d030aba15f436f86dd0dd2195c326862518ba226411d87471c8a2c5401b8259021604f41038ae7012e301433440978aba15f436f854f114e2ffc51d87710da20b7404b8fcf1685226619489ff15b22262573c5d90dd218942f88c5d07121b7c53a88bd148236f451882cf09aa075c0968ae69a0726ec44389c3025e2c42231c55713ae118c2108c1a99f30aac3684a7d884229f2334c23b1ce2174c3348c5099cf1c0432b87469673108459c4cdf88422eda669c14b1ac133263f78a78892708ec2ab8c511ce228c436f86dd0dd2174c08486570c9a18941c48e4504b23ff404e84928cd328c436f86e907122c5432b86250e8e39141678209013a19a2650c4f9083a33622edc4f90bb52dc65b88a868e531ca465088b698a713e46294c43988622da650c419082629ca32fc0150cbd31e620b8c5698eb12f45474463881e275a194c32908c627fa62dcca119be07646734c3f8a8e152c61f4c4391860f6c45c4001800231e25fdc00118e92fe60008c42809300040244bed80023b7a1fac00107e90ae600082b896cb00045b2475580021d525e3c00119911dde00087768eb300043ac449580021252300c0010c0101ae000806a83e300040f84b8f80023a4a5b5c0011a2d1276000849c832700040c94b0180022fe217dc00105f526b60008c5a856f000415b49998002341a41dc0011a09207e0008bec8cd7000433547c580021f12339c0010ce5201e00089ac86f700041bd429180020a4216cc00105b1135e0008ec687a300041e8446980023a1a233c0011d1502460008090804b000401241b38ab60f6c0d9446583a6229c159898088c70aa415688a685bb156c1c6823b05ba1194231846909ad0b762ad838d05ba15e436f86891006119c59847ff8716100a36bc6d70a5a2c7a3fbcd0d14351e7e1aa8e428e7f09fc41d472d89ea13c44cc472988221cb22edc1a309d516ee26184b5126d02a6000845106ca13bc0e28c75000237e4076869d06ca106c0c98759038613b2045c0011bf21a741b2829d052213b2028c1bf178e1a02021c00100a1010601580990b75006e0be8cd28003022c0008ecf0e52207c20d801a8003340c5b580010bb602a439f86df082a00fe1c68c9080031fdc0458043008200fc0008d770ffe1e7c141880b17f61b223ffcd771ce21b7432686df0d121cfc20a83a1071614d45fd855d0002010c01f83d30ade1ffc0b782588dff1bfc36e47d185b6380a00dc01b0b6a022a00dc01b0b4d1c9627d8b008117022c13f808b00021c9414688068e4b00043cf87250fa21cfa584c55d18ad1f463e882b10eb70f9456c44a18dd21894603446588ca1b5a045c08b0fa22dac39f8d77082a12840ae8724811b106440d408b961202340458cf9058e2e3c266800100821ffc412875a99f3023404582c70086010400085b11c0e162c2b48e410ffd33665a785470d39317e0e282a4896f12dc62f8acd098a2a5a62fc4bf09722a4a25bc93b12ba12dc4b040718a9214fc2a2854b095a317c0384cd789d213bc10c8e2c97ef085c5fb4ccf88aa050c23d4ccd89ba37a2660c3dd1c4d32fe2108ac28e071c0c76c4cb98aa2154c5544cb585de32d2621cc43004932d601d83871edd32c61b685a6992f15c4647c23f208d32161ca8a4a98ff0ac45bc4c798b2a153463ac39b00490c1e1838d788d0b0ac434241af827a081c0d74c59837e07e262bc54f1fcd314e74d8cd48093012403582ea983b307434e4c519ce239dc5b04c4b9c9a376426e8e4694570c04276411f872e0f32089c53b09d5015608f811300aa354a079c0ef01e6022c20d8bef1a0d072e5a48a2b0395311e0df8dda988b14fc2a484a8936f26dc4d984f3159d31060de8154987f18842584c3b89f22d3a61cc55f084216b2420c84105a1039e0738ce088d715442354c378cae1a5c14a85351cf9303e60786de98670f943094c318ab212f42bd4c2b917e12f442e4c29884217c23dbc4210f6d309e34f86170c461c1c60541b9837213b2611c4f110892f366118bcc984b068c6b54c238986131c5204bcd979a249a32dc41901c20e3c32d87468f6f038420987b698271c4c10d880a84f7024c13d4c0f8d12184a606c4171719302e6b38b52980f04bc6f74c05825e34ca601ce7515bd1b2e09786ca97ff1054754409789aa06ba022c09700892ff60978ccc96232c442ec46f78dee3b625fdc41d0be12fde29f85450a9618ca411c74705262d0c78d88228f47157c3d146ef87b21bba5fac10701592ebe20a8bae974715845d14bef86c23aaa5f5c4f31ae106d620b81b496930dfc5a4474b8ade1d2a5f4c1f31db52f9e0498e1297ab08dc0fb4bad8ade37ca07ac11901e9135e2a984d6972f3bac62b4b0189e22c02193c415064d2d7e2788b5e972b16c45ca46ed85621bb25a9c2a9052920262ca88088e6b104439a49598982))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60406584a70aee01bc1ee84a7019606040378bbf061a08e42ce8465098e06cc4304239894e032c0c0806f0aae2efc18682e10afa131c36f84b504721a24598899309e62a0a037cb8702c62efc002856f1a5e0ebc160806f0c010b8600280cb170e058c5df830d082a0b841208331075f165c5df856f0c010b860658415177e0c3417083318aae192c36b8b3111ea13cc4a742e181962e1c0b18005089e129c2b78d2f075e000467b85f083670acc15888ee8303032c5c38005094e153c2da81b3066206044e98e8f05c20a2415b8d2c85c3264453c8a0f1a9e0b82198cd11019506062da80cb170e2efc00284a709660cc4260816303020f842868255056e099a198c1b30b6a032c5c38bbf0aee129c2a784b302c6060428183db0662310c54e83e113aa264c508841909f213cc57b45038966129c0658b870b6a058c0c08bbf06621e7c1f0c12509550cc625984a701962e1c2da8163030200145d684688367032c2598b1301960cc4426840d0366131c5c38bbf094e153c42f84c1128a23cc159893d09e617ac1f0867a866306cc26380cb170e129c6a785b50a9e3a3c483894511e62454170c1a504760cc417087228367131c1f381b301962efc2bb8e8f0b6a0fb42518b2683033f7473581808367032c5c38005094e12cc0d98d8d1b82143447e8bad004906ce0658b87177e129c0d984c18b2e15bc00281631a5e18020d9c0cb0b6a2efc18684a703660ebe00280cb0ade2e1c5df830d089e129c0b18d2f00022ec41d78493923621a40898954875f15741d783f1163e13cc42a811311ed0fc615682ab10a90ebe4768859122e13cc1598ba88367243c475890109e60aac5d4883d1211032e0658b05019606cc1d78b6d14fd0ebe06581b3098e2db44a541b3875e155c0d983f114ea265454884f3117a0acc36943f1898e06cc06585571282252c2be86ef0dcd0ba64508669115d06ce06584c109861cb42ab854f11e224bc5b8885d083206cc2ef4239896a2c7a065c3f10196129c1d782e913b208e45208493056222f2249c64114610ba626380cb075e074411c82e90ed61dbc4ad8bcd18a217c4281849305622192249ce710dd21894628838914620b3c08486ba875f129c26084c304722f344978905127239c427886df0c622172174c4a71216131c4ec4239800a12cc6e08ca5046e16d42868d0305d204cc04840cb875e0fc425984a701963bf42b7800518ba13e43aa84a88197155c2b784a7000a12cc24982c1179a165c1208ea501961d545e385d3072e19140aa81c1095208e427c80e518ba16ac5398d570e011916160814b04360a9408d8644892734bc7ea43af875e11fc48c8bcd09263b6c1334d57926a24bc42e872d0c61124e25385770925246600282891a59124e04b84c714e624646ac82a9092534b62da8d2d05c90ebe2b7847f094e001425987551a5e3f546ab859704ce1f6c7528bc70296032c1cb80f10952354c27c80e51ab22d84628870114e61ca41d789349ab3129c48284c11215355e5e684a70aee025c3d984c7098229cc48c8493121534be00284b300e20cd44cc4d2d85ce04cc26b4d2597f6100a68bc4f3163d2e4e5c9841d1bf5345654a84f3132d34462598b129a1f261c15988ac9a0f02c415e82729a0b0f7c50e4d038b6a0b5c7788c5c99930014259849d0c0211e2430c81b10c1314e2da8b26916f22dc263885e894f129c629831b000a11a400284b30cd519f633e894c994b0c7c00284b318eb370403586f298a7129c2598479000a12725f0c4231b592ef615782b110f52b9e06c8ae092b3301446944a7894e16ea3d9c7b315ce0ab415989748b7725642dd895918ea24d25b8c993150624c46528a7e923324644894b6f8b6a001425984d71cd6024205ac397085a02d244ec2b111391d2e15d874a964b091407682bd05411d2e15e8090894f1d2c25384f9160a3172253c74b094e16542178b24894f08fc2b884b316de05f45b88459002a129a5b8c00500492dbe11f8571000a12cc25584a9002a116c0124b258aee0fb45828595164a2f825aec435023a1022592ca7d09822dba58ac4ab1b6612a2582ca73160a130c53f83db14e92c1649883db125d2466260891895cf0ac43d9474b87e21e7c259874b000a1d140be802487e315dc5398e7909860fc2539c4c709820f9c4a04a2b8b4a1492365c2b10d95226609180909047091415a8b5d17211fde2118b24876f089c7fe439588520e5413c80a7076d1ede20c841111ad1e7e27c8c5c8eef2fec3bb4771847e09fc1e8824e8c8304bc45e4631856236f22e9cb6517790e661cc8bc6896b105420b88b688c722fc1598996875f23c4231885c84bb0d9c3404207855e2112089c2ad17ae10840708c370e01037604b8a9313be286c06e8a7b0476044c546813d8b6a20f2089c5510ac62f5c210838f0e02190434b844908962d2c54b879f1531037604b8a1b13be2a4c52388c3025e0aa42a88c0d1616195427884230842036454c8a85151a0e5c6fc4097840e025c41187f71cf20f7420b823b07aa15742a783e5027a29cc06e864f0dbe1c0412d82591fb22e1476c85ab014e05a4259811314ed04f615687b68227107462940dd855a195c6f087471c8a13c406c81a31991025e103855d012e176436f86dd0cae39d4326825d096a08ec2e982ad18ba2c5412c841d0e8e) (ReplayFast.packedGroup 6 0x260c2798488830304ec2ae8bff08c601bc2448c5703023a9c232448997fe241c62b413b80de04ec3d281650aba15dc5ff865d0af21b7c34484df170e122226fca570749122650089210e82293a129c41904a504ee0468bff0aba01bc2a7857b0dbe1b9436e86570d12181c73a87d90276146426f859b0912281c16184d51c891226120861b124e297420d83a1115e14c42448a6489bf15742bd86dd1cea1b7c344854f0bd6137c3cf413b8aba15ec36e864d1cea1b7c2bb854f15ae3a9c18a830f0cba2ffc27885eb006e32441c787e1027622b46f08a048277165c1208a7319222d941c78bc7131500de1cb841b161e0ca420d86af0e16055c35f81d1051e324429a8393006e04ec1aa84030cd2064c1bd81b703ed1f663ec8a4d09e217ac3d8859704822f8c5278399178e00941cb8a728dff1ecc4c485970c06090435dc56f177e2e1c33f84688a07232c4fb885e891313ec24444df8482165c3f283a107162f1c5f18a64811b0234250c57707b90afe250857a811b023428184150d7601bc15f855d0af61b7473a86df0a9e21c42dd84de8a0701bc04686bb057e15742818c5709e61bfc45588769173180c1d2849d16b121c67e3899c8a07140c04642bf8aba15ec37486250dca181c36f86890cae059416987a51d5a21c415f8165170e1c9c514487182ca28745c38a0f122a279451047a582ca2c1c33582b9063600940dd8a7303ee147c41e46bb8d7601bc3d2859d0b323a6420a89911007217c66188748f4b1574037857b0dba39d43d28bbd134a315a3d2c55d0af61b7c278868b16120ac41dc803f10ed1aee03786bb0f4a15742bd86e90c4a1b7c32b8e991d5a32543fbc15705a51e962ae806f0af61b7473a87a51f8e289c51d88d0854715742a782a28f4b15742bd86df09e22c243d8803f0f491aee2ae806f0af61ba431286030d7616742068e99176232540ab8e57036e06ec01283610cf6024235dc55d00de1aec0ab8c9510e21bfc56c88d08dff157437f46bb8aba01bc2bd86df0d121fdc62b84f10d7604bc08047f78aba15ec36e8e750dbe1a2415887f709be3a9c01f88b889b31524121847d06360092151c2a309b2200a438c55d0af61b7473a82b110e1137e7e388c4827708b426f8177041204ea51dc12f19f526962798fc7134922ae097881090e33f1c46846ff8dfe15ea410cc6718de13746244253882222b211cccd110410236734855d00de153c2bc86df0dca1b7437386070d2229245ff8a3b115629dc62b84f310e2260c4c0808d04a60c345df823894ef241c3778464947715740378e690af229243728607147605945c38a5913ee248a52bc30d057128ee52481650aba01bc73485790dbe2ffc37286070d122e1c15f8a3b149e27944904a4980de157473485790dbe1abc53b8a3d14ae2e645244a7797fe15747348423183529ce12481bb14632e041524a2b86362662335cd6908d219aa501c4f315f127de0b787a293cb11340b783250915267e0c88de29323105c3c5498b97c6297a4c4cbe30c011b1639388de84a70e342ae825287730ac4157887484a7113436283250916094c1dc488385620aa4441498585620abc43648ab930a22ac2ddc4f31cfd025e2bb8096896f16ec25b466b9ad219aa00dc45b003525f620d8bee92e3153c65c429b85362fda07ec41701f90dce20783728eeb10543ba41f180c207c2034c22100d125b620d8d9692bf08fc58b491992322d5a193c4f1064d0ae658382b892ab2fc45c7494b97e22c0248cc3e91a11227644e82b30556228a44ec97d055a21fa3d2c7a5113a246235ac59d178614b435a4941910a0acc4b2493d93720ab444249198f4a280a46ac8cd057e2352483c983056622a2480c901131a0acc4594901855e0ac443f48fb8a7a30fa478c2b10552228a3fbc59d0fed23be7258e590686327245bce3918f60d0c71948af8b2a2c3c1cb8bc690c3105c4664859882e21b2410cc85149107560378b0881b7075406d43f187e2216415988ec8fef1aec15887f68f3f1e7c45082b1140d1fde52b82bf14991e7e15482ad115d1dae20e8ae68e5b068c410472789f63142080c57d16c61b7c110860b020207f2391c62701ad1b5e09782d08da7105420b88ca8d77232415f88d08c97090432542c784ce0d7c163467b81da19a4203854b185d19a607684088c970dec0f7835e8c8b10843934181977a060445741b38366216c15788548c03180443e82af1161180615882b31315177e1f289e48ba70154173812307a5143620a8417111110e62ce84388a070ac41578b6d10ed13063fb88aa896b12d44b684f112e112d627984f513ed118e57e8ba514cd0f865dc8bda87b7012451543af9946267c2798aa685c304bc314406f894e01bc1ed82e107c2156425e84b511e230ac1d78c170566345a1f0c4b513b634542318a770aba0f9458f42e180de0b841edc005096616ec198c1651b1a11ec229802485c312ec263806f05c223ec159886685c30b842ae806f06610b8625d84c700de0b821d7c06f127212f454a43318976131c4af88fb173e219a170c4a7121908e653584f313150606159898881970fa456c406f819612cc5898181019615dc253823900de0f7211cc0cb030208e4253806f116e155c2be86dd0dd239d431282e108ca131c0d942e185c2131c51d8a7113210b867e3893c8473)) (q (ReplayFast.packedGroup 6 0xcfe06480731a7a251437a894e84b7036c15c85ff0d69036e26784cd051216d412d83d51dca3b3424c85390a42196c0b385031db63d3c01180d5067e104c28980db077e09a61348191104109a66e18ccd1be1036e1df826907f232cc06d8d88867f0a2428986b306da1b141f0833f18c91b161a683471c15196e2da828905ca0f5476682eb0a721a3212dc4cf051216d432d8ee509321ad417185030fa2096c69e841284b70a24266825a8d6b0a24251831f0de61a3611b87c50cd30d4c0fc465b8b6a0324290862e8bff0a24064831e8bef0de40fc457994f2329c54c451991d22abc51c865b1591140e349831c89bb02fc13c44af87e620ca24ccfdd1dfa0b9221bc0c919810b8e391843705c50c5618a8c4b05d30d0c1744489871e2d7a231c1ef17c910e624c8014886f035c02a8b3c8827349c49843f99b0e1e846c9426984d230f21dcc31507c20d041dc43e1989a322426e8c808773322c64984dd189d0c5664c8c5509ba327a187c4fd0e190ba672d8e5109ba37720d3ccc51a82069c68d41d583aa383a118c5ff0d0d082e1888b8907f1026e7148c691bd6368c665820b013608c413d42dd8962358c7ee854b049d0b562a883c685733b3c15c8a8307ae29e215ccb230e750a8e54186f514f1096e7078e8f0676075663483431c31074e1c686fb0c3d06d66e58e011c0e137424b8e08835f1edc550841311910606122897d107500fe424875516d500de01b803f139e224c4f383e5025e0ac40378810807f00dc286803e820313cc475408d960e059436c8a2b049d00fe01b8577180200dc037803f011a02942bf878b0dd213cc31289650dae21b2046c57702ca1e9415c811f061a30042bf86df0d120e944e28889025e04045c38c10807f00fc01b806f0302308c0464181807e00dc037857f0f161ba4278862513961b5c447403f806e01bc2bb8c010afe1b7c0c086dd1cea00fc08f81af0562223c35a8886835f0904301859719220e2c5e38be3139900fe2bf86df030206bc158803f111506be01f89c6830327141588888823f220c49e40a5930a2502046c3e513c500de01b813b011a00dc48080a5023e06042ae806f0af61ba431281b5035e0f940e9812f0c5233ec48d41b58dae21fa0c0c2410aba01bc2bd86e90c4a1b7c344860b035e0f9445c865101b206040ea81d3025e06d40f182d483a71574037857b0dd218946a28868830301bc0c0887e835f23344d082e11289047e05280371166047c505892b035e074c0898a6083a700dc3f580a5011a2634037855d14a20f942bc86df0cae282c20d83f50d1906be5c3874114d5047e3f58a51023e186c530411f8b2e106c28c40a58aba0294037857b0dd218940468037023e23844d8812f0c52256a08fc9010aba01bc2bd86df023e36e409dc41510c1047e2ae806f0af61ba43128c0707c1023601b855d00de02340b287a505720c3408f857b0dbe1ba432b86890c4a0b4c4518a23143210641f383a4823f01bc4598a51148a10641f384af09bd02360e88037014a047c04688f10aba01bc2bd86dd0c9a1b7c32b854f11c2233445183e5082a08ec6988e6f1b8e0b7412d8837013e06bc7e780aa823f029401b808d10d21574037857b0dba193436f8689119a10541f282410aba235461983a111b614d420d825902de22bc47240a5806e1574037857b0dbe1a245288a67167e0c44522408d8aba01bc15f40378aba04ec037857b0dd2189404683a7023e00dc3d981d3054639ec2ae857b0dba193436f83e50eea04bc052886e85471b5c43a41d38aba15ec36f865709e604e47568b08814b195c6988cfb020a029201bc11f006e157409d806f0af61ba431286df0d12195c0e9816505a6343475684de814b195c2ae823b1a620a8c12d80a5071e17da0e9c55d0af61ba431286e50c0e1b7c32b816505a62e1c51089f71229047e01b855d027601bc2bd86dd1cea023408f81d3082a1bfc037855d18ae13cc2bd86e90c4a301c1f282410c361c9c43c843710f9074e2ae806f077210e462b84f310ea06060978e7a823f1e9401bc13b006e01bc08f859b075e1d6c5dc411f823e06045de8e99161106062ae8ea703a61dd208fc3b916123a6420b8802806f047c037808d027615742bd86e90c4a1b7c32b86af08c6122401b859b09e239ec09783e505d100de2ae857b0dbe1abc32b86e90c4a118c36e864d161206043cf8ad71d4e0f9418a830f006d1226037857b0dd218943d88c5709e223246028a1e88c73a6475687f70e1506062ae8b090e5e0e3c1f28afe823f01bc046813b0aba15ec3748625023e06042788c070482118a0c0c11f0aba01bc3ba855d0af61b7c31882410302118e1f2861b0d8a235c21bc41b115d06062ae857b0dbe18c412086030b2e1b743268e7515ae3a9c18a830f17c61674344855d07ca30cc648803707162f1c46c411f8aba01bc2bd86e90c4a047c2788c071191047e2ae857b0dba39d437286070dbe1abc08f82b1082e2c2208fc8c90e16055c2818ea51db22f5c2b780bd019e107408f88c6827701bc2ae813b03022ffc3d9857b18ae1b7c279865712ea08ec2798975058613541494181830204ec046806f0aba118c5ff82410aee15ec36f86890d2e122462b84f3086e22e432880d90cd2106c39a89868cd3180c2cb85198d6619aa244c55d0af61b7473a86fe88c7) (ReplayFast.packedGroup 6 0x4ce08d81328393023c0e4835e80d711440aa806a84ab0aa42f5859f0cc6188c169424b985e0ff4375423784aa0b1a11ac2370469090e45b824318e20d247184243869e0d04639423785560abc506423592fe0aa44c7420f9c7e38ec1a48c7c83bb2abc27d8aac838f120c2408daa833714f429d830a82f311740e38048829339e41f487f482670ac444041278f2a06943e7411b85660abc45a40438eb2010a088c113147d04062a88b7681370dc42d3407192fa106c58d802480ab043c690404986c613ba008ce8f051203040088ecf051200440248d3b00aa057c0b28ae90236134411f8ca90049015600880491a7635f402480111a7616dc02a8375177d0156039874480930a242da85b700aa0bac172809b02f21a342da883d00aa026c038828905d6012418082e5022a16dc0bc8495056e3a8432c80910436201c2598127081a04cc088819b02020fc43c58911128e247438b88fe822304442bf86e70c321112099cc010292066c09982428293227464d8148820313cc08088f710aa044c47641798b6a0f6a024c05501360122099c3e91a3d04460bc89fc8137180c00c81dc8093004414480550b6a0bac06480b90266092c41e811105ca0454729807118a62efc2b785b7081a3a3474d83cd050a0e2c0af8145028e01246b580dd16de213c04d8d3d18020fa40bc819b84d21e620bcc89d02933f4428c409b92e20fc41f0809b09e605241f4878a8293251c193895c826716d4175883d049e3a346f3405580aa08dc03881330a423a846b48692826708dc02a80710602069c11a85b5107a0a24752824f0a9614fc2a487af1c5a335c23e84b709a2146c0cd814880ab0a2411b81a700e2004426b80550ade05e412582e302ce04cc15180d682f3004419a856f049e152c2a4820f0a42146c5f94071851200442da883d00e20bac74682da82a711dc2684071851216d441e817900e208dc16e8817046a16dc20685210122146c1b683751a5a0adc335805504de054c16c80dd096e34dc47783151fa222741f0857f05720c3c36f84b5075e1a242f783110c262b02171c24b08ce0fe216ec011049e152c29f82e905c6174c21942b98afe1b7c34483a51446279c3a08aaa82931de41f04071802215bc14485b50b6e20f4038824f09320c7c0a482b9095a14540244071802215bc038813308660b6a038c0710a9216d417582e70a2a0b7218fc24b05090b8e17183d2861f38ac3c58fd08487244c482885d022624ca0cdc24f0336090c2e342e9819202e41e742e3817e0f2216dc0b901920f2a15cc56f0eaa12c2107c20f10310a8e0a484da8537320c27e834b061d0a161cc802484d714247218cd31ad5077e22a847c8237046c18f41d582961ee46ed41a78c060772071c42f050901d61a281d480d718e417d80e280233a3c008401f9ad6376c26840118022164c14481df003e34ec03581a704d601d200fc1df0512004414d8133023609bc3ac801f1d06059a14dc1df051216d4008831f05d6146c137c04300ca19ac76d41df851200441378d3b1faa3a9412181df004a0a6c09987590cb10a6e2da831f05d614546af804284df09bc14485b50d9e0a6c09982a305ca0ae42688e8308e61d6440384ea85730db472142a38a2a19cc021429b851216d417582e70a2a010c03282b715b909be144829b1faa3a94421854904860324137831f0a2a357c275429b851216d4367829b026603242c6853b0e621d641b684e88537133c144826f063e145476d8042850b29f4712404389d613b4033804284df0a2c2d982ea84d716d46a683790b4d069e1458eaf0e71026e1f883e111f20f1c47940119d1e026c14480111a76093c29f870f034e01ae144824f1a763a940ef854908f614fc38785450a9610dc25b8d2d1c9201ac62241a7863e01d61f682e28023026c14485b5002204cc05c811b00ea0b9457885b505120b9413987ad09ad01d6144809b00220324099807507ba069c71381d3800a19ac25b41a782360b6c1ee84a30b6a069c03983591c4e01bc33b895d128e25444b184f103a5069e5938bbe82372ba463a40118496026c14485b5063e18bc17380110b22035c171811b07ba09bc2c884a31c4e12dc0b18cc8823709bc13583dd0946146c31084aa802316d414482e70c5e0c7c75c809b07da1ce43a7853915de004420982a3066e146c1b687790f32065441040118b6a18bc144823505ce004408d80630121036e33e8942802316d4317828901361d3c57787390a720a147f782e7063e3ae41258651067616d4173865303be3b9c16583370cd6106c1b683750f4e036c1dc801107c2069c26284bf1595069e47784af1829036e06d83e1034e0d3c17440db832a348c4778779095e388a04dce8f09660a242da80db013634ec127854b0a8a14fc15c82e507ba0fb4724829b1a7a2f547a78caf11fe23d442a88f30ab6105c6e442b98512026c69d824f0a8a036c2db82b909260cfc06b449381b60fb204dc0db0a420a241f683dd094616d417284930bfe3d3c14482cb1a7a144c04d4439867610e474f45ff8b6a0a24175868d05c9124e0a18efd043634e415a81cf099219a40b343f99d4615345f6845302cd0cfe16d80c907ba380a15cc6270f39096e23b850281b70a242da80db1086032429082ea81b7133c14485b501b60ae429082eb04b60cfa1f0c493121d))) (q (q (ReplayFast.packedGroup 6 0x2e6c2c6810b817e08fc0858c8e8373111c275411d823a20f20d9c4151055053e2ca8776823f164c1838078821b164c1838e4282173bdc13c40b19a0e02c41398ce501ad03ce25984b7014b115c1354055814a015466d40a58216043467a409789ea0c52024c0e10e6900b60168011006e012422b83ae809315dc23084b6805b004401b8461014a00b402484571c861d746b583550346025c0088fd90dbe03cc2cd859d07d21b343d840f39fb21b7473a86df0cae03cc08f8e6f0365047e1f483db18522232079cfd90dba39d436f8697002200dc07983fd17ae2812079c9c9110a26e407083388093053c2ab857b005a029436e8e75002200dc02480f3023e2f5c39741b387b62f5c44f414f8aee155c2bd86dd1cea004401b802d014a1184268804901e616ac27c8659029e155c2bd86dd1cea16ac0d983db07f106ce1608ea1030903ce36f8689002206cc0dc8a091162044c52f4049848206fc024849301e6142c62c836f09d906e636e8e75002230e44928741140906ce00889c913860f244e2402d814a004401b81b30a12115c7218d6b0cb209ac1aa81a3029606e401682af05623f6437e8878805b004401b8457005a11fc008803709a63f6436f86dd0dce1ba473a86190c4a0d0416783fd1db22d8410282d107120424283809d0bfa0f4c0f8877f0f0217121e9c68b044e11121a0c4370da212320dcc01103722d1c68741b980222f2401b84570b263f6442286df0dba1b9c27a86570d2e39d430c848d130e2f3c722808b16e625d41c58241091d06ce05280110aae15ec36f86dd0d5e1a2473a81b303720abc30082b1187221e20dcc0a5037215dc2ab857b0dbe1abc34481b30dd2189436e8e7508c21344008803709a63b645b082cf07060e2408484f9040a027432c8ea1029e0d0427285070bfa2ec42e286d10f210d06008803709f219640c282c101a20d040f8c1c50049061671c84871b61053e0c28af3029e13aa0dcc5570af61b7c35786890dce18640d9801103e212320d9c55700220f4c0d981b887a7261c4c083c913050296008803706ca390c2ab857b0dba39d420d82b9014a014441e811d07a6126408f43d38aae15ec36e8e75002200dc24c897d01aa118404b857709a2155c2bd86e70c321b7473a8011006e399c1e9849508ce0f6c448446780220b041928e3887a722144e384171746119c61d41b3836620a430040a5814a004401b85570af61b7473a8498837313d40dc882914861e4c45841b988e2216a052c011006e0d9472185570af61b7c34486af083602940dc81f112de21b44b38859025e25a46e68baf083a1ffa0f8c5570af61ba431286df0d5e13d40f888290c5204bc44841f188e2215a0dcc9cd12ca20a4481406182660f4c5a74049837e190c3b4804900c2207c0f8894a823b0d9420d8b1b072e2c3434e811d0a2e06e4048449996c2328476c449587b6222a249c1bf058d1236436896712ca25ac1f484211b59120620d8b1b00a111c620b884481172d4416f87bc80a30d9434080510a8e022a21bc417086d119e2a38c1c888b105c5e54437881e2232209cb4f0d3a13e467943fd9fb21b7c32b82c30bb639121fcc89117ae23621e4c31107910fc6730834087c3200460186ac878f09241e343db825e0e0a1e9c4f90c461c245b043cf981e15fa0f5c15903d502a674180a8878f117c56940638482018a123c45b048d012622e8048808300d402040f38c06192a031c06301e50a0e14182b50de50ee60318067080d0d461f38c1e85fb0bec69242df89f2373a14bc82f17222bcc5ad8272848f091c59041cd837e07320eac297160e1364008824f05be0a5c12781d50c710b7e13f803683ab0c6c13f82df08a22c1c0ea8c4100490a5e3a98296845f05f45908b9d19de02c42e1417b84fe1d14354822f02f6339214bc1a7052e09047ea8ea50482165c2bb803708a218e416f81d5017a033c56982fb004a178c33f82fd05f212342ba83cb04960d4214bc011006e18e418684510f660ee47ec86df0dba1ba432b86891cea189414b83c7079e0f4c1f389c313760edc4b343d39fb21ba431283cf0dbe1a2401b84510b920b0c27c8b4f139225ac1db89be879f27144b483b713790f1e3d9803708a218e418683b91fb21b7c32b86890dba39d414b83c7079e0f9c16184f909d62d3c0d18e4516aa284a1e7c7b3006e11441e38fd90dd2189436f86890cae172416184f909d62d3c0d18e4512f6351450243c79fb21ba431286df0cae00dc16184f909d6068c7228a0114e225e214bc557006e16ac27c84eb169e068c1e78e45052e0f1c42b43cf922a244c48b83c987ce17221e3c0e11211069e74181a7006d0ee625982df00dd0ebe259826a8733089c6e24363837a07320bdc08902f600921a5c14f093a02240c14345856230320f3c2af03ce32dc6a24341848228c219fc1c301210c7e51283d714590a8e3c582a318ad085e11982170bed0c560ac8100861f061440a8cbc861704bc32a4301830a075466742eb91c604bc53442e9896607fc03742db85b622d41568a0c85cf06fc51842e5882e238a171cf830e150b762a8847085b70ac415488a485b31d6427542b984ca151c64641339a6204cc73742b787ca3412151c5590aba177a099c1a301b21fba08dc11b0266263a137ca9909f62a5a134c5510bcd07265e881c901e1) (ReplayFast.packedGroup 6 0x16640bb86d30f4613ec0f781690e5a13820bbc44b0b2a10342cc817d048e068c0dd817709c20d5427c8d97072e23ea0c0cbb1033a165420686e30cee129c7ec86dd1cea1b7c35f8bfb03de1b4c3aa818083e710742d641ef881a16645c985a883032ec40ce81810ae2000209fcbb10b2a10343718677094e06747ec86dd1cea07bc09d813f0da613242278d691b1a2fec5b541ef88a219e40de8bfb0d7904fe5d88595081a1b8c33b84fb092900262a08009008b059423d40098b4616542c9859703a204fc352800902c207bc23b81f31a9238f41be8afb06aa3adc74785b91ed60d5c17a833d05ee14041c3802f06ba0112004c5970b2604fc352854108fa3a3c1bb81fd06d6002209fc54102ca07ec1bb847c81fb03f409f8a370f4a0a4a07ecacd002229b44738aad0aa60ac407e8ad109e2303207ec293155a239c09f8a37002229b442881bf00a22b1c2108b0b13f6091407e86a10d3e125a149c9b505262b34008896111ce04fc51b8a6d05ae2b44054812f158e18a454b84210cce18646d683e315590a4e0088a6d11ce154427a837283b70e3c193413f91ce004453681db027e26d20edc4ef12c2004453682a9076e05643318661159a195c73a8aad1b7a076c279869905262b44070852f158e10542d544ef802229b415488e709fa26d44b08227076e198c31a8beb15a2198473a841709de3f1c67c8ac7157a0b7c56644fd91ce0044536813f855221440978c050232198c3308abd0cae39d42778ac7027e10742168b970b5a0dec2978293034635f40fb413f802229b40e8813f01b20aa4602866309de2b1c097811915c22af209fcc050cc239d4331865716a61a64294852f027e0d145fe85ad09aa10942fd44ef8842038461b44d7836e07e2255c56316710b7e20d8365072e02a46cb417588422d2c16f817482b7056c5eb449781b21cd21b9c961044e0abc09784aa85af26d453684f311ce0b5c331863115590b5e4b089b51a8a29b215ac35506e5031e063824e81030904040421d892e0874572426385e21e3c2ee806c829b086c13182d70b8e053416382c084d70ad413e826a8953004401b429f87d60a7a1f0c4f90929073622881cd0c7109662b1870304b1064622784cb0ad22f7c47e821d1d3e2d3208ccdd31f8d01e60b281d4808701e4540811907c213e402184fb03222a0a021c0110952010c16084d708e10f8649880791502004425480430582046453f84b909ae0b0c2388a84808724c403c8a81023229fc25c84d70ff20904752815709de0d7c1f0804315050f8627d84f107c113be08c8a7f09ae01e41648a81034639843928a82895312a449880791502046453f84b909ae381c23884d08953135c4988079150227540b7830f1b35046626b8011126201e45408119090e059418789d51d4a05bc1608d9a8233004451e893100f22a044c982af044e12a44ea80e71422090408c884b09dd12a60088a3d126201e45408d450cca397437084a889df24c40088a3d1326089c26b8079150227540b78ab51b21046603c824109ae3a940b184671262004451e8227055e0b2454087f908d2046441289d48233099c3ed8ea504e62cb46f1811909f2118c69480f089af09fc0088a3d00f20b244988a8113aa0a3454280370e8212f42bd8a1105861ba427c86251a8a264c623802d14fd12a66188a8480f301e427c8509095e2a1403782c2840701bc3df4079802224c451e820300f2264c1578227095e004451e8a85006e115c16786650dc20ebc7ec420384062e6c5428191094e132425442039506135c5cd8931150a080c4c98557174e132453f44d795062e6c542806f1fb21b7c35784a914fe1c2c25ac1570ea512a62b88011147a24c42278b1303aa12a44c9815702d22f6203cc01100f200dc54284af8ad21334387407988ae398c03c814b0b4235845ba8a850407004451e84b31fb21b7c32b820313aa00dc73182ed034639bc50842038aee12cc7ec86df0d5e1d4c0ab816514fe06443858a82832324c45428a7f09863f6436e8e751dd6107466c8a7c809f37f46cd8dff18c2378c01582030686064402744ad88462c720cacc611b36065470344a3923e2c2c42e420980ba082465a43d798ce31ac1f98c08865b0f5c05489f9065a27a21ebc895082e0d9472189fb13d20cb44fc84a307ae10da196c895095a25cc159841706ca390c4fd844909ea0cb416e831113bd12b644a813d023a27444f7812f166e27a21ebc39713d227bc21183d7174632ec38344ab9cfe2f72057cba30e021a2405744a389f213ec1fe89fc865b0564488408b8dbe1b7434b8e7501150a7e2b5858e8423178c1b581fe83cf018c12740339e9a19bc1d88385065a00ca08ac22703cd020614f8211058d00ee0488081022a1c4a01ac0350076319224ac4a705850e666b780650ef61fcc3ca8399024f049c429433580221aa43a2817f02fa365401283350d9112362e1900103f1121e0b280c288e307c4061446795e634e414f445588aa058423e445d8daa3b4c309444589f613cc0ba443788360d946cb441589f20ff62288b4e87f31bbc38343d388422a1a1e4c31b10750dbe1a08963128e24ec278844b06220b7212ec45d04b90d0649682b110d50c564c78881134625fc18389ae84bb09741734307884201240708c26852f0ad4135c2970ae2208a0f8c56d0b62)) (q (ReplayFast.packedGroup 6 0x6960738a15005622f41e98b0a832f09042cb86e3059a085c2494191810e039c50a8191152504e60158a8681cf0a3c0088a410552039c54980dd094e19041c140e7895e0a3c0088a410272021c16089d90b620aa449a8a8f19c2039c0b7864f0ba218ec11086570e1219947378adf05a6068c27c881503f214945bf8352827300445208935132a0edc33186650cc2195c31d8e750272065c4ec4139847639bc66e813903462a3c6b58a90832f16c43f38fc70085064e0088a408323129c1418a410aae0afc45e418b85620caa0c0c4c9014905f62668b871ad206420bbcd45055e07a4331414d89962c4a0a4c44b05b904d627d89f70e0a2d82098c1a50229049e29d866c824709bc5238197143504862af8b2c822f114c23e40e5933e3182015c117005620f420d8b1b024219d41b28361004a039423481de81cb14742d88971015216d401b811b136e090442585231d1e048c01b80e48247055c126835906de2572072c0e500990486015883d08362c6c08b867506c200940908b25012104860e0843e822f106c58d811706ca048433d833e822f048c08b80230639045e091841b1636009417d82fd05fe090420d883d0cf600ac2da85b1083a25c421a88af101200dc08d89b7022d048e091841b163619aa091c51d10790136026892c81b7036c49b412188360d9415c87ef09da03b43ac4117815217a473a80fd175623a45578a6f0f961b2a015c83d090216d4098811708362c6c09a867b0242064c21f8037024601dc01583a706f607dc20e85950dc60fbc120812702ca099c42588af078a0a4407e855f01521acc07e83771b6a12dc747814905360f546dd414984de072c72d4131822e106c58d867b036e0242091c1310a9635cc5fd41178242019c08b837b02460e8a08bc361024210040338117028e009208bc11703ed048620d83b90242106c1dc84070806151c2a5839b109a04d44aa80251c42052411981f5042a0b1c0a680c28293106c203840307360ee40934135883619ec2ca833709ae0242090c361024203b41bd812792aa009414e815f03ed04861208361054a045e0dd802482070cb44fa40f787f23f1a062c38f011502b65fd841281473a0c0688398814315b4616409387161a72046c20d0101021e140847080db0c3c0034041889a13ec0204063855e089c596404d981a21aa020c4f3034a08ec302403d81123a0c28740339c82381a018c5a70b620fb2015cb5d085d009e26681aa802703dc1314007807a009c01e80cd186a004c0038d9d00560d3c3d38da7099a0fac19d402b807a02fc671801307d6010c0038d9d074e00ac177818a805700f41d380cd186a001c6ce802b013201342eb85f30baa18b41ea80a9062e0e341d086870d2200cc6cf85a11b4201046858063006229f41c085108063367c1d383d516fa36941da86a700ee1554018848f162901063168f4d0b961e3c2b383b4806700f40668c35000e36740158099009a175431680130066369404383ef08362d2458d8da108620d84685802500b6027c09b8040802700f41ea80071b3a0fb406483a7019a02fc69a8c3519c60264015806d009a004c2ea8f4d17ea2d0c1288011005a291c37688c280db00f40648d35017e338c0668c3501320fb41d380071b3a2df41a787a71b4e0ef4289852102d236946d48d910712081457180631a15004e0158099074e01342ea85d71e9a17cc3248013063100f66d1803d000e36747478c35069a01b40a480110cba023406e8241005a230c0978d35026a3602046c03d1b461d141ee406d80da001c01e8e8f1b3a368c61a834d07ba02a400886d90e8a3d3c32e89191966366c0688ab5093a36445df8479044e078c25982a3127501b60038d9d1b463a3c61a834d00221b64232403d807a1ea4036403d9b4a1ea46d180071b3a00f421e8d34807b031405c8c3519c60d341d58042800f02346cf8007007a368c0498da50752049a049c03d000e01b621a811702421c7a01ec375000e0fb45be86e2800f05f4066817d074e02346cf83eb017e338c0038027819234d2003cc3506ee32cc1b58da1000e0d246d3837f05e6024c2a18b7b004e0ccc23f803d04f6041c2ea83231e9a18b432480ad06b602840518565089a13fc081403d89a214840bb4027986a024c01386711e0e00f403681d101ee096c0f38d0a82fb0e9c0468d9f1b463a3c61a837706d632cc0be8da0824f010c1a38180811b02340d986aa811b0be43558065000a3a0c7508d891d3e369c2658011011a180c3a28037024d06ce17c819d933211a4127418b9b3e0bc42d08da083033a3c61a417d868e001e0038be682ef11dc0c5416987820eec32f413f999e16fa09dc4a70ed902a609d80a91d3200b409f8676815305f409d850d17622ffc09f8677006e114403080a91d5904fe5d88595112d04ee5d88595081a1b8c33b84a71fb2155c36e8e7503e62ec42ca840d0dc619dc2ab8169027605dc27d86d3027e06cc5d88595081a1b8c33b819d065e2e9c74c84c90cd505f65d88595081a16da0bbcbb10b2a103437184950ced05a65d88595081a1b8c33b83e119b104fe5d88595081a1b8c33b84a71fb204fc36e8e751dd6328424a413f827e3a6409d844b1762165420686e30cee16641018157030204fc74c8bb10b2a10343718677094e3f6436e8e750dca181c36f86bf0896) (ReplayFast.packedGroup 6 0x5c402c878d07fa19e410c802b15b5016602f805b0d2e05c40ab86570c6a02b402c805d055e0794113812482ef18d4056805900ba1e2415781e5044e1d8200ec635015a01640e5801d0f1207b43b0401d83961a5c32b8635015a016c02f805902e200740f68125815a016c02e876700561a643a8401d80be016c34b81710cae02b402e878d0d3200ac3c0401b8036053405682cb006e05dc00e401b8036007602d805d015a0534165803703661b7c32b86990f921a5c02f802b067220d200dc14d015a0b2c01b801b0d821b840d9401b829a02b416580370426139402b805b00be017410184470a5614c429981e30dbe195c34b8125170e132400d801d015235a427c83fb16d6138c27983f5029a01e43c64125815a016c02f805d1cda0492101c14d015a0b2c01b821309ca017c02e84e709f2006c0e586df0365072e056805b00be017432b86970d3204963e1802b0395006e0a680ad059600dc02b8b8709922efc00e801b0ec6080c092421380be017459d41eb829a155c0d981ea840309842e041eb829a15ec61884b300de029427240ad802202b20e5c339105905de0d98213045902b6056872081ff07540a640ad8eae053402b805b00be03fc3f181d500f2058c0ab87850566105c0bb84f30fd211443e98e73098e1b7c34b8339015a1f7a0bbc14d0a9e016402e863e81ff053401680ff096a05da07fc14d005a06cc36f860b00b601642cd859901fd05de0a6802d03661b7c35f822d0fd2195c31a86af0eae130c02d805d174211b40f584e50a661e143ae87b5055a0a620a6c1cb002208043cd814d0f0a016c02f81770c121a547cb8d2b0f6a1f5c0b8802b0fbd05de00881cb02ee05343c282b300b6016420b80fe840305dc008814d03961e141598247050e105c3ab80270de2139404b87e2839705dc0978177040218343338def02ef0044390814d0e2a016402e8711044e072c2cc817683970044390814d0e2a1cac2a98711044e0abc123805900ba3514744866309e613d431a873d0e6e07940ab86da829b099402d805f029a1ccc19c825b0d361a7c38c86110c4609bc132824703960a0439b83f1045a1cf20a6c2650022016c02f8263055a0ac43da87df04820ce434d8611029a0b9c3f4414d848e004402f805d045a2cec0a687e284c7105c132801100b6017c02c82630fbe0ce434f860f01fd05360a684e484df004402d805d0e3a1a643904265848e007420d86e284c704bc5da8200848f00443f887430402182434a8263048e20e2131c74300221fc410086091f2e098c01587cc84c700443f8825d80b6017434c425b80b6017c19c8fd317ad091e02d805f0671007674b801c83d7016402e82b303d503e607c81e1810e03f207cc1b303c203e40ea816312be07843748625048e096c43e8d4510cd096e0f086e70c32091c12d8263044e09744d34263929a09761ef8be084b71ba4312801103c21804167824683c301e425381b304b61b7c35781e1047e1dc43a9825d02ae35f455b870b157503e60d982630dd2189436f82470ea635f44d3894d11a603e455b426384b606cc12385e500561ba431289ab1a8a254a12dc1b30056096c2f28ac084b700ac0d98247094e08fc173825b09e2098c2f288d884c7155c1588c7884b71794562424780221cfc52c86f5149d081e37486250dba39d47e38958834b0904425408b834a022c1238207055e1304454420784b600b20d2c02d03a2118469d81571db620bc253808b0152091c27a85570366211474086df055614c434482b70742226a045c1d108c200b4045823f1a7609f40398cf0811700b425380a909ea15dc04582070cb9022e016823f094e02a427a857f0dbe096c157826302b206945c584470a62202404586fd147d022e36f80a909ea1b34528808b1495098e09c86cd1241096e25380a909ea2112123c02d09ea0acc25380a9108903e607c86288467121470c422f9186277c5858a46842f3a3c0604215925a04bc435420d925a0d144354203879211d45fc41f7800a381a04bc4490972025a0fac4770361048e1ec871a803f1344284801e805f048c07e4013805e004a0f9cadd1cc2118a0f7c165049d07a62e68e6483cf340405e8e2681f30abc27a863501f236e20f1c4a70af5072e0b28846826313cc09840638ac6018a09fc7b9027d0706227834a8377099416c41a7960e069a0dbc54b045d06ae2a581c8834b130c5014193855a0c2a030c45100c1010615580408323158c37c413b87d6380a09cc13b032204e44978193034904e62678138834b004448f885d027202bc27889390b6220f449983f1060e244a0c9c28d0271064609c828d125e21740c88139053e2cdc0214191802204bc48f413b8022247c42e81390b6204bc20b813b1dca24142518685084615440218589015d04ee42e84170022247c158813907aa04ec021842317062c2c2a889051cba02ba09dc3eb0273004449d8557123e2174097892f07ca2f145888421122600ac49940e79436230c523812f023102be0c981a513b206ac057813b152502be0c88995034a276449a82270ada16c40738a1500562a1c0d58245055e04e457a8a75050e2e6c3f382a7172a16341648043085e11141ea80af1bda2a441ca84f90bc106ce2538fd88357039c0d58a14827329d40738a15082204e20d5c02b07a506460c9819113b2)))) (q (q (q (ReplayFast.packedGroup 6 0x13d4727846d03722aea01fc0fd00762adc4d3803f07660da201dc9a7007603f44a6803f0cca1b847398042807f25340088d4514b100ee4d388d3129a00ec72e89ec8077004452c812f0c52198473a8663044e0abc54d8b2f0aa619142dd8499157500d606d81c7030900c6490803b1496108401a8a5300621e0c527403b806a294c0188a4f005628044908741002a271201ac031149e24840438069138900c625780150062293452984c9014a00da018ca53002f0054016400b8016005a001c00b000500a600588128047002c30e40218016171200fc00b2021005613f823f049e0054002821d0046007c0218471096604e4008802109a22bbc77b8af302ca11cc13384eb01ce3d3c7ec86e90c4a00ec01880351605008601180050966005410e814300423a3c060801f047e15c4248854d00020e7401180050966005410e8143004208fc2b884910002055c00f8471021a00a401f80af02ca072201fc04300aa33fc54c856105c500a60088029002a05fc6ca8571047e3a3c060830900460014259821d02860084248800102ae007c2388d49007e121c057805519fe012c54c40558086156c2508c9514f20f3c54540298ae208fc00a8023000a12cc10e8143004212440008028807f132403940298ae208fc13b8005002a3a3c06081f502fe126c23f821d003e008c08f80b900521d9407882a08053030407a807b18c234fc6e58d191c1237fc6fe810501320822010c01100ca008403380d10052398c0da8804803f00542388005047e004400f8487018613440af8e8f092203045fc80d10d51007e00a8023047e007c35480c302863bdc10b8284803f04e400880d10faa1e1c6b782271bc500563a280230022010c00a8471000a12cc00f8ea501ce07542ad857b015e1ba40458625007726044398c0512ed007e0118011002a11940218471000a0fb41ee80a901c6007c0b1802b00e1007e0ab84b3015e3b6c5bc801f0af1005623880050966008c09c823f0022121c06180af09a2055c0af8571173a09d40688217004a053c3aa8015021a32b425880bb017e14543948d3d0942291c4618c7f1531001611f827f049e00146be803b014209fc660803b0142074a002c03b014215c401f80050eaa015433580730d261d145ef40558046129c4618a7b0832004452382b104fe00140af81650ee2053c057810d151a2a641c784f10c3e0f745b2807d066900fe13f823f007602840088bbb1d1e389c01f83dd195a05ea01fc603007e0f7201dc18904fe004401d805b1d1e03040a18055047e02fc13b80d101d22fe41f6405b84fe08fc26e4055807609fc085403b8ada15cc1f640359b3213ec314812f118100c60118139002203e450b8a43076e265a011c27f004600ec74780750182030c01a8030807f08fc3a28d7d02860a1201ac0bf047e0224609803f03e235f41f64031817e004401880d1113207c467583ed1016050c5b2403184e6325c5724023806209fc01180a7007608fc05d80c1017e06c42b6857109a212dc02a4031804602ec01180b304fe029c01d823f0022030401a80310cfe15b413880070ea602fc0a98055094e03f41ee823280ab3874636834703cd00c60088030806b08fc2b8867f006309fc3a9846908ee03440fb40299652060a011c23f002209fc01485390ae615b42b88023006a03441368e8f049e054c1bb866b0a060dd402d8031011e02c201ac27f04e600a42b8856d0ae608fc008824f15ca3a3c74a827f07da035a011c0290ae209fc11f8023006a119c1394035857a0aec30180908047008c06f402984fe08fc0088c8f04f2034401485971d4a19fc0a180248053323c13f823f04f2086c00880d116ce33941628d951d1e015406b80c1036219fc0e08469090e00942a681b7156a16f47a781371176002c13f848703aa00ec01a801101fa0fb41d380b5062a1df40b6805d18b6020c29b8321195600a404f801681bf180c13f819d063900ee01d830506060084011823f04fe085c5fc803f067500ee13f803a80b70044246403b81fe1dcc7508e9f1d1e030402d801101a21d2c11f849f02fe129406f84db00761c7a07fc7731d423a7c74780c100b60044068823f173a0f0c5f6824e80b708fc361805b04e903a622c8024811b023416040ad965608c459a407f9d4a07cc133407d8b2e09047528a31028a0a1203dc633190e073a034c16f00bf0a34036405d8efa01a40ec8d6c80b70f0c252405982d210e202bc2af012d01461598096803b1094282825e8037105c095842708850036005839f07260e44793400b829a007436f81b300ae1d3402b8051003a1c0436f8663003605340568e7116c23b6427c800b00b2311c3a4843d15a9002e00e86df029a39c4327801b09a60034005807f00f601f428386c71eca3e940b980e904ad01660a6801d0dbe2e143b74057803a1b7c0f5405180a202b40a6801d0e023bac36f86630bb210f46994051803a1c043cb8b6109f21b7c0a68fd9005a1f0c00d814d0bc60dac174401d8cae006c02b801d00b201743dd805100b5017612e80ac80b7016434b805b00be0ce44074059803a016402f805b0d2e05c432b801b015a053402e80ff105a1a6401687c1048a0b9a07fc01b00ae01441b280ff0cf206f45fd843681ff151c4b64059803a01e40a6401d8d2e006c02d805f003a114407f815702ee) (ReplayFast.packedGroup 6 0x15c25c8879010e223409a819711b501f6008808100ce0174158807d14ba12e404389c9026a065c5304081924a0ac4431406f82de236202ec05d00cf1cbc03782ad00cd01be0088a0480bb020402e806e810301f402ec05d048201e40b281ef039a236c56482b10516298202ec05d01020ac401a80838022298a040c05d006a237203ec2b3056200444c3406f90f20abc033c01111590176269824103aa01e40b181c8807306cc36f86af09a601bc0ab870b007228bc46b82b104d6297201cc23f03661b7473a84d300f2058c4bd859717c606ac41f80f88053117c0e2824900ba19e45c040218042094401680370aba00a453284570a122d3c1d78a5d0dfa15ea014c02104a200b44938741140e00ac0338a5c8043094401b8021096615dc25b82510149008603e8251005a00dc2ae857b05861db436f86dd0dd213e4326862500420b3c5de879f05620bb446f40218cae0084432822710f6237c6b581a30eba39bc4504021840a0e242698def0212027428385fd0bf20084014803904ad01f6128855d005a020425e807d10c90206016855d006e15ec3b686dd0dd239d43128c070842126446b407d856201f40978bb71bde198c33286610c1618ec73a85ab0906210412b8dc7047a0eac0878421015617d479680eb01f501f61588ad880f70904152835f005603c203ac011002a010449640738296398a032c7230fb500be00a8065095e00ba032c0a900ca00445218073015e154409c8075132e01ec03289db005e13c454a8593032e1b8c50b841b117e044c544407b80ca0d1445f40758aa213d45d94073806a00ba032c01100e604e400a806508fe01d4017407380e61c045f140738d7e00540328073005e00d4057844900f6166c1948139097201f427d84e10d62068c040407d91820ac4522407b805e00d40578551002a0194054847f0bd613c409c807580d22772032c06500e600bc2d88011002a065c41e88a7138604444ff4065859604e4039847f005e00542d8819700ca05bc4dd883d110e275c18389d280e700bc01a8073015211fc01780af0272015c00a806912cd01ce008847f005e005409c80691385019600a805f005d01860088015006d00be00a802f09520194017801500c101c619f81ba80cb00bc00a801100ca270c09c80050992290c3a089ff005628fc033c61b00610196017813900f200142598fd90dd21894032400580f2005400880a5000901966a28066805f0054008802f151a1084117404388423082017c02f1336004400a8139148e277c11380631a8a13e433186570056286c06e86370d72068c6ed8a9880130024198402f805600bc00a80dc805f010c01580090022230c523812f162600ba021c13d148e00ac50d811d00863f1c3808657026600544ef4061805a02ba02ec24918bd016e018825304720e7a026c10313f900060008553170e055c22784c904a20b2c5898d6900b6251c4d1881d1842018c0988999084613e45128a9f10963352000cbbf170e0c342648163000202a402640019626113c6b4805b09e61e544cd8919134626640ad80f7135e26a42b7800080b7214c335404d809a132458983451101013616582af0b3e18946a2804c808303f4488805b001223fc02e895700562474020806112c5017616582150682337a02dc77b066203f447f82cb042a21ac4888c07161636fc330842109f639d44ab849912c5011611381e91a89001601a8005006e155c0ea830100ba0114032857d0dd218946a280050aae15f4374862500b6019c02a824d000d01562be86e70c3201c402a886c80e305bc30083db10f9019e603887280cb246460b83691a890116002804509f20014108803680bb001401b81ff061a017409c885b1252105c1f484bb1dda1b7c018868906a2172449182df1249017601a8005006e07fc186805d1386290c61887410dbe27fc344802b147e00c432e85c880bb131c7ec86df0d2e001401b845100ca017427c8b4f09d2297c1aa8b4b0061019600284c71fb21b7c34483e900ca00dc0ff830d110a105c018881b0b92271c16f89c880cb07540028037060209342f7405d9486131c161405b897a131c4cb405587d2105c0ae40458272011448684bb07d23bd2022c3e918a100f61138120806b00440438035007a011426785b1035a05f46a98a331d1e397c02a4035807a011426785b1035a05f4069833b1d1e397c6a98a330272090c107830d006901561468194807b133c2d88525054e06b40be803d0cd501162d88009024e0114004c1650f4a0022025c04b0429002602a800903f6054402d80cf03dd016e004805503be132402d81fd1d1e07ec0a881a3075a0884267801100f2005406382db058201746a58d7f18ee36bc0c6821480bb03f42af865d18022cb431b8cfc80b7016c0fe851f0d9d016e1b881fd0a2a178a004c055001207f46c18d850a2a147c04d85e280ab00241a9404b81fa05bc4e8812f112900fe1f483e3154900ee01f8ab70076209c0b2807909b203f414681ee807f00ec0088a59009613c455d803f13da00b407e8055032e1c2451488d30c4a301202ac49917ae2aca01fc01114b203e401f82071451012e0088a590aa20d14469403f8366078201dc03f134e00ec55b84f500222964043894d13da05646a280630cc6045427c81a300961314021404b8d5e269c01d8ab702b2)) (q (ReplayFast.packedGroup 6 0xd9400640c781da0032059c367001902b6216800c81570e6c0064095872e0032009c0950025007600e830080572c1c01540a3815203aa015c6030145006e61383f68017004407b802f01be00ac016801b000a1314005843d041600c2015c01101be005404e80210cba2d14351844080170044005800d01ee00bc00d8005098a076c059401b8022029c00d84f30109002e0088015013a158c018802b01ce02d42d6800b19cd008620e80d108461ff401040a7802203dc00a802f0036038c04280a700f2027406f85630062154c6de859f0bda1c0431186ef004216b420e80d115c200ac06c87470169029e097822700ce2cbc6a2843b0cc617ac2a9805e810b02bc09780928017004401783e30156002c04e82b11b5a04bc771400b87c602a42b18ed90dee1be43808707018e01a408286890dde0e84053853507260e441898259010a05ac00540ab87c602a4033807901623b646108701015e1a2405384df06220012053c3e301520e92050cab50a49027e6a185871aa10106020806880f701ec0df802b001a032c01680110f4a00144b884f1005e022c04f83110911027e0028011098a03d2045c031068a017a016c0a1001a00ac0458011015602b40978119013e00b400880ab161610740158ae1011603640c940a1814e02b400880ab025e1f2c22e402d802a0282002c005005901d60028074809b00140264001800a0002025c00500950106002804081f3001468940f7800a085207ac0050419028e00280a281e3001407e40eb800a0dba074c005063d039e00282da81c7001408d40df800a2f0206ec00503b9035600289b681a7001411a40d1800a33a2065c00517a5031e00287ec818b001454f40c3800a27ba060c005145902d60028a0c8167001452940b1800a21aa057c005110102b600288e88157001453740a7800a2aba050c00513f9027e0028abe813b00144e8409b800a27a204cc0051345024e002898e8117001451c4089800a25fa041c005138102060028a2480fb00144b94079800a22d2039c005114901be00289a880db001447f4069800a24b2033c00511290186002894680bf0014467405d8636045a02dc29d16d1015e2cb82450a99015601583f0808f107401fc7fd001900ee06a85a11c8500de201800c805b00b40088a68805b238c0168cbf161600da016c02b059628d40168ab905d60462016ca35007626cc165802c807728d44718c050cc600ec3188aa880770b2c51a88e3180a198473a86630cae0ac420d811d159e00fc297803b0b5a1dac34c403f9cda0a5426a80d9080a16ba01dcacf14d20b9415488e3180a2ff433184d512e217aa016ca6912ba089c4b8802d0352238a016ca6912ba35143308e750cc6195c11384ad157207444db802d001a2f5c01bc01513f100b61cb8df90d3a036420e8c0a8047384470683f31a35008600f8021003e008c257803a8047248c0b7847f04a2017c00f4021810e271a00fca5b000b0054002400f88360032002c00f00c2007c2598004801f3f6436e8e75003e069c030845100220084006800f018a00c2007c01f00c2069c7ec86dd1cea00840068451005e003c1f486e70c3203142108dad10bd00860ea83f50d79003e7ec86e90c4a007c03c81d500c2155c2bb801102ae11440178181000a054c007800d1a8a0fa47ec86dd0c9a39d402a819f0456089401080c512d1008676c8b611d7e0e24214842b04ae08f4011401f805a004401b8577005e03cc01b84d30042223c3d589cb13c6242c20c82b11fb20f9c32386e90c4a00fc09681290be231741678d450712081427b801e807f00842ab888f0316272a01cc41d0126003200ec13f00e5005e188802e801b00bc006801d002e2b0c0088a6311ba2a941f1812f008d0076017801d07c60a3400a8038803b0a3400a801d0073009c49f89e100d22a8a00ec28d005e00742d887c701ee252200ec28d002a0074446802700de01b200ec02f003a0a340088419007e00e402385b10f8e2954056802714bd011e20c83111bde173c3314039807e1064017801d098a0a340088015002e00e44e482d513e60fc42d889bf0f8e34cc4f586ef0ccd00fe017801d06220a34008812f0b621f1c02d86871cea00447e38a54803b004400b803911ae29740d7812f0022297400a89f1051a00bc5db8def083a198c344812307422ac41c5856b07d60f3405c8d46802f005c00dcb070011005e0068035135e23744ab802f0022298c6a2812f0cce1864552803f1ae9003600b8061002a0044006802113e100360088015005e00e4002818109660034492886301962422006c0791fb21ba4312800d111a2724170896a801b07540ab80790072015c0068227019621e2006c03903aa055c02b8fd90dce1864372862b0dbe1a2403c88ad130e1f745e48a5f044608a442283e9003a006c0b781d70342011c018805d073e00342988535028101767ec86dd0c9a1b94303855706861fec24540579fb21ba4312819f059e355201cc03900ba01f4158801114b900e603e82b100ae020c03e82b10566019c147805d005a020475283f1052e00e4530408184fe00b203ec05700ce017446b88dd005a01f413588ac80fb0abc43c805711ba017446b802d00ce0a3c03e88db00721d4a03ec1bf00f5015e2578057002223641588a5e80af0044040806700ba167403e88ad11ae) (ReplayFast.packedGroup 6 0x2346fe400b800200242c380c9019a0fac00a80110482165c127858303ea06942c286030a9a3a8c5f6875508e62d040b38309002e07442d38379049607e4005805b009d004e0178dfe801700042c383d501a20f5c011802f0016385c70d8cc700263472004c001002a0024146801a8013000401a800104820a341278011002a180c2cb8019058e05145f48025001216340fa83090b4a0df2004c0010482180c146824f002a004400c82c7028a00942c0880d06ea002200dc7a9017602e4418806480333a5438f40178482093c0088015011a01fa004c0010ad215ac004400b983200040178059013d002619d836d03350016047843480030044000807b001225c400280b50152039c039800b1719001600a800100f6002400280e712e2002c05485e90d2a25c4005808b009212ac0334005800200244b880050016022c2a980010152002c00b8015003617ac2f487011f2e007474482210032134c007804d04aa34c40af8070803b02740108ed88037007c0004017802e00b42a980010152002c00e801f0bd6037c235864f0cc6006a00fc07b01cd0076000807b01ce02a400584b501bd006e07a818f03323ff404e85631b8d0006071800b0152000404c85530bd6198c02b400180160004030855301e9000600e801b0152002c5d9855312e2000400a809a8003018c00080dc803702a400e80e30016006c04c8061003e149c2948971002a029c0c0805d0135007e030800b1765006e05480e30016154c01580a90016038c2a985e90d2a03c42af801f00620014228801b00a605d401b403188c200c200fc0f10152002c07185530bd6198c00e801f0063001400b801501e609a200fc075014e18a200ec0e30016024c01885530072001405485ed0c2e00745df80f10abe2bb4016845102ea00ea00ec55301c617a47cb85ed0c2a17ac3278069061a0054076809d16620074022801e807301a4018809301c6002c0ac8039005a112c00b80c6807300c42a980690126038c00580a9012e03c4015ce4308ae042c065401d81a602d40498ce10d7239140788c250059006e022806f002200f2004c02b0011002e00a80110082007400284f1005a002c018805f0136044c5858b33083a00fc062400b8022010400a801d000a13c400b80ed005a166400d809d0042002c0c8401b805a00e4026806701c2006a01cc5990b36010c34787090b920e7c01c8ed8808708ec31285d10c4634cc75f8e45184a012a020c01d000a13d402089190112011403780110085010600a807b00e6004403d808101da020c00e8005002e056c05a84f1005a010402386f68087001427a80af084613c401680930dee01f413f8054808301ec0608561016a166407480f9025e1be200ec01d002200540158009008a01b40c080370082010c05a807902260272021c0851a8a198c02186970136019c0248082810b02640448307015d01b601580090b3600b42798089012601b403e80850ac608ec000805d815a210200ec01d005a13cc00880538056002404c806f007b021459b403b8196003c31e401d87da0f7402e801d09a6005400881a503020104078833b007636dc0b7804b00fa030c026809d00a6107a01dc011002a11442cd80f700de007c061803d184213e421080cb09d100761f683dd00ba05e401d80150022060400e8041058203c46d78e3702de03dc061405d9d06024402e4037812a00da02ec16500ba0092048c45108aa05841b1407181b20244012406b9c3634741f98e1680af03540574051848202ca022c59700d601147218015077e0292022c011014601ac028805708a2180c2cb80e3017a055c4d680f100ea01c4022800b0cba027436a8421168a1a8a022c0cf008a00f404d8c0109f20e3c210812f056a178a067c067008a01e205ec05704823a9431c8015017a033c74883cb185e02c670a86ea814701ac028845100ae180c2cb80af084200440498b0b00fa26b43a9405180d60154051800501e202a402880b1012e02ba028c06b00aa25c400280f101fa01442af82890126021416886630cc2182c73a80fb187216b406c800f01961074006405184823f5427a80a900a203d207ec055000a03c40ab80fd01fe001427a80f1089202a425b810081ff005c04c40fd8892031c27a806d097211bc35b862505120356603809281470a24071406b805a090430180a90b2e0044071806b195a1aec002897101aa112c0518ea501fa009422d815503460ffc27c8cd5096611ac00b808a81fb08040d240a3805a165c301824100d61aec002801101c602a40ab8b7901fa028a035c01101c603c407f807500e2005407180ff005a13ec09a806a81ff00b4054897101aa2baa06fc1490059031e05482dc81670d7c70a82a48037103c21082a9003630dc2968682815b05bc0784091815602cc06f407181e212dc07f8074806f032c00780df0ebe00da035c03501c601f401e809c80af0904228809500ae0074741806b0122031c0384091812a0a940a281c3004a02440598c2f01a101ae04a8e830c720f1c03582fb0386024406380ad01a1010601a804080af15cc02b410b8bd21a540ba8b4b0abe0d5472180f0805f0d0c0174109868e00ba082c349005d040e1a6802e81ff12fc01740fd898a00ba07bc325005d03b61f1802e81d70fbc219400d880e003206fc40900190346205800c8197))) (q (q (ReplayFast.packedGroup 3 0x414680090006165c005800f0b1632c40cd8001001e0904146824f0006180c0088015004a0f440a28029046e099c10f80a0801f16c4000400b800216c41ba880c80130004146800100060a7c0008241001215a419d40098b2e1882001c0010482165c004858307d61884000800b0012161c06480cd002a004412080bf0b2e093c2c181f5034a001c2c28603001e1bac0a38c2f004a000c65880ab07ae00bc035400f800200242cb82410b0e093c2c181f5019a002c0648015002202fc0d2800700ee000c007801318c1003e2cb801100b6014400786b28007004400a8ced18c635047088e0b020e0ec41c280031bca) (ReplayFast.packedGroup 2 0x3941f580da8013001423f8187000e000c005833b1ba2144c0194005800a000e00880030581001600180010012023c0078e0307d600140008e8f18c212bc19d8dff005e37f41ba836b01de0032007c0011d1e004474a808f07aa035c3d480b680172c640004009811e03ac2108e0500220b0412080b08007)) (q (ReplayFast.packedGroup 1 0x9c00080031d1e31840028dff0676001c6fe81030275001e00180051d2237fa002c001000a061c00380031d1e31840048109005e04147018e070a42) (ReplayFast.packedGroup 0 0x20a3400080870002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28361 : (runProg 6 (evenMask 217) (s28361,get4 s28361 0) p28361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h48 h63 h64 h74 h76 h84 h90 h94 h102 h104 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28361 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4495 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1132 7),(R Z5511 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2336,Z6760,Z2336,Z2336⟩,⟨Z3443,(R (R Z7735 u28 28) u31 31),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z315 7),(R Z4935 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 Z1424 90),(R Z5675 u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2619,Z6857,Z2619,Z2619⟩,Z3665⟩,⟨⟨(R Z678 u10 10),(R Z5088 u84 84),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u65 Z1698 65),Z6056,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2839 63),Z7288,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3882⟩,⟨⟨(R Z964 u84 84),(R Z5235 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),Z6420,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3102,Z7546,Z3102,Z3102⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4592,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,(R Z5546 u106 106),Z1182,Z1182⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6791,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3501,(R Z7756 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z401 1),(R Z4973 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1496 u94 94),(R Z5762 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2656,(R Z6907 u28 28),Z2656,Z2656⟩,Z3756⟩,⟨⟨(R u71 Z749 71),(R (R Z5117 u84 84) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1768,(R Z6196 u28 28),Z1768,Z1768⟩,⟨(R u120 (R u104 Z2923 104) 120),(R Z7359 u28 28),(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,(R Z4071 u78 78)⟩,⟨⟨(R Z994 u28 28),(R Z5273 u106 106),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z2159 u10 10),(R Z6496 u28 28),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u126 Z3195 126),(R Z7591 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4324 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4676,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5592 u100 100),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R u48 (R Z2475 u40 40) 48) u64 64),Z6815,(R (R u48 (R Z2475 u40 40) 48) u64 64),(R (R u48 (R Z2475 u40 40) 48) u64 64)⟩,⟨Z3534,Z7797,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4998 u78 78) u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1601 u127 127),Z5823,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2680,Z6988,Z2680,Z2680⟩,Z3805⟩,⟨⟨Z833,(R (R Z5151 u84 84) u106 106),Z833,Z833⟩,⟨Z1821,Z6272,Z1821,Z1821⟩,⟨(R u121 Z2958 121),(R Z7445 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4114 u78 78)⟩,⟨⟨Z1060,Z5429,Z1060,Z1060⟩,⟨Z2223,(R Z6576 u31 31),Z2223,Z2223⟩,⟨Z3322,Z7628,Z3322,Z3322⟩,Z4391⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4912 u78 78) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1369,Z5628,Z1369,Z1369⟩,⟨Z2560,(R (R Z6839 u28 28) u31 31),Z2560,Z2560⟩,⟨Z3614,Z7849,Z3614,Z3614⟩⟩,⟨⟨Z609,(R Z5043 u78 78),Z609,Z609⟩,⟨Z1652,Z5980,Z1652,Z1652⟩,⟨(R Z2741 u61 61),Z7209,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3860⟩,⟨⟨Z897,(R Z5185 u84 84),Z897,Z897⟩,⟨(R u102 Z1902 102),Z6352,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7497,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4151 u84 84) u106 106)⟩,⟨⟨Z1088,(R Z5465 u106 106),Z1088,Z1088⟩,⟨Z2250,Z6692,Z2250,Z2250⟩,⟨Z3375,Z7676,Z3375,Z3375⟩,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4508 u100 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u7 Z1145 7),Z5516,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2346,(R Z6769 u28 28),Z2346,Z2346⟩,⟨Z3451,(R (R Z7740 u28 28) u31 31),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4956 u78 78) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5682 u100 100),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2635,Z6862,Z2635,Z2635⟩,Z3708⟩,⟨⟨(R u7 Z714 7),(R Z5094 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z6072,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2852 120),Z7314,(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3886⟩,⟨⟨Z969,Z5241,Z969,Z969⟩,⟨(R u7 Z1997 7),Z6444,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3118 u122 122),(R Z7568 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1194,Z5554,Z1194,Z1194⟩,⟨(R u63 Z2413 63),(R Z6796 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3510,(R Z7765 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4981 u78 78) u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 Z1504 62),(R Z5777 u106 106),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2661,Z6940,Z2661,Z2661⟩,Z3762⟩,⟨⟨Z761,(R Z5122 u84 84),Z761,Z761⟩,⟨Z1777,Z6212,Z1777,Z1777⟩,⟨(R u57 Z2937 57),(R Z7367 u31 31),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z4082 u78 78) u106 106)⟩,⟨⟨Z1038,Z5283,Z1038,Z1038⟩,⟨Z2194,Z6512,Z2194,Z2194⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7596 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,Z4340⟩⟩,⟨⟨⟨Z160,Z4695,Z160,Z160⟩,⟨(R u121 Z1279 121),(R Z5608 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2509 57),(R Z6819 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3548,Z7813,Z3548,Z3548⟩⟩,⟨⟨(R u76 (R u74 Z585 74) 76),(R (R Z5015 u78 78) u106 106),(R u76 (R u74 Z585 74) 76),(R u76 (R u74 Z585 74) 76)⟩,⟨(R Z1605 u127 127),Z5833,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u120 Z2693 120),(R Z6995 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3823⟩,⟨⟨(R u65 Z847 65),(R Z5157 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,Z6296,Z1828,Z1828⟩,⟨(R u121 Z2962 121),(R Z7455 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4123 u84 84)⟩,⟨⟨Z1072,Z5435,Z1072,Z1072⟩,⟨Z2236,(R Z6596 u31 31),Z2236,Z2236⟩,⟨Z3326,Z7639,Z3326,Z3326⟩,Z4407⟩⟩,⟨⟨⟨Z247,(R (R Z4917 u78 78) u84 84),Z247,Z247⟩,⟨Z1378,Z5641,Z1378,Z1378⟩,⟨Z2572,(R Z6844 u28 28),Z2572,Z2572⟩,Z3619⟩,⟨⟨Z621,(R Z5052 u78 78),Z621,Z621⟩,⟨(R Z1656 u94 94),(R Z5996 u31 31),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2766 u118 118),Z7232,(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z3864⟩,⟨⟨Z917,(R Z5212 u106 106),Z917,Z917⟩,⟨(R Z1923 u103 103),(R Z6368 u31 31),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u121 Z3046 121),Z7506,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4160 u84 84)⟩,⟨⟨Z1100,(R Z5471 u106 106),Z1100,Z1100⟩,⟨(R u48 Z2259 48),Z6719,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3384,(R Z7691 u28 28),Z3384,Z3384⟩,Z4455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4560 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1163 71),(R Z5523 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 Z2354 62),Z6773,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3469,(R Z7745 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4961 u78 78),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1464,(R Z5694 u100 100),Z1464,Z1464⟩,⟨Z2643,Z6867,Z2643,Z2643⟩,Z3716⟩,⟨⟨(R u71 Z733 71),(R Z5100 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1726,Z6096,Z1726,Z1726⟩,⟨(R u120 Z2909 120),(R Z7334 u31 31),(R u120 Z2909 120),(R u120 Z2909 120)⟩,(R (R Z4051 u78 78) u84 84)⟩,⟨⟨Z976,(R (R Z5248 u100 100) u106 106),Z976,Z976⟩,⟨(R u57 Z2091 57),(R Z6460 u31 31),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3123 u122 122),(R Z7578 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩,Z4233⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4631,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1207 u56 56),Z5561,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2449 u103 103) u112 112),Z6806,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3521,(R Z7769 u31 31),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z525 76),(R Z4986 u78 78),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 Z1516 62),Z5790,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2665,Z6960,Z2665,Z2665⟩,Z3778⟩,⟨⟨(R Z779 u12 12),(R (R Z5129 u84 84) u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1790,Z6236,Z1790,Z1790⟩,⟨(R u57 Z2945 57),Z7387,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4088 u78 78)⟩,⟨⟨Z1047,Z5299,Z1047,Z1047⟩,⟨Z2207,Z6532,Z2207,Z2207⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7603 u31 31),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,Z4356⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4704,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1341,(R Z5613 u106 106),Z1341,Z1341⟩,⟨(R u121 Z2538 121),Z6823,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3575,Z7821,Z3575,Z3575⟩⟩,⟨⟨(R u76 Z589 76),(R Z5023 u78 78),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5864,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7005 u31 31),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3833⟩,⟨⟨(R u65 Z854 65),(R Z5163 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1838,(R Z6312 u28 28),Z1838,Z1838⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7470,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4135 u84 84)⟩,⟨⟨Z1076,Z5441,Z1076,Z1076⟩,⟨Z2240,Z6628,Z2240,Z2240⟩,⟨Z3339,(R Z7649 u28 28),Z3339,Z3339⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4924 u78 78),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1387,(R (R Z5663 u100 100) u106 106),Z1387,Z1387⟩,⟨Z2585,(R Z6848 u31 31),Z2585,Z2585⟩,Z3644⟩,⟨⟨(R (R Z647 u73 73) u78 78),(R (R Z5061 u84 84) u100 100),(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,⟨(R u1 Z1666 1),Z6016,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2777 62),(R Z7251 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3874⟩,⟨⟨Z938,Z5218,Z938,Z938⟩,⟨(R u102 Z1955 102),Z6392,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z3059 121),Z7518,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4168 u84 84)⟩,⟨⟨Z1105,Z5482,Z1105,Z1105⟩,⟨Z2304,Z6725,Z2304,Z2304⟩,⟨Z3390,(R Z7696 u28 28),Z3390,Z3390⟩,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4576 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1171 71),(R Z5528 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2367 62),(R Z6783 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3489,(R Z7750 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4967 u78 78) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1472 u61 61),(R Z5703 u100 100),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2647,Z6872,Z2647,Z2647⟩,Z3737⟩,⟨⟨(R u71 Z742 71),(R Z5109 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1735 u38 38),Z6180,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 Z2913 120),(R (R Z7353 u28 28) u31 31),(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R Z4063 u78 78)⟩,⟨⟨Z983,(R Z5254 u100 100),Z983,Z983⟩,⟨(R u121 Z2123 121),Z6480,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z3191 62),Z7587,(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4316⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4643,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1229 u72 72) u84 84),Z5582,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u48 Z2455 48),Z6810,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3527,(R Z7780 u31 31),Z3527,Z3527⟩⟩,⟨⟨(R u76 (R u74 Z573 74) 76),(R (R Z4993 u78 78) u100 100),(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,⟨Z1582,Z5805,Z1582,Z1582⟩,⟨Z2670,(R Z6972 u28 28),Z2670,Z2670⟩,Z3784⟩,⟨⟨(R u1 Z814 1),(R (R Z5134 u84 84) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6252,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2954 121),Z7417,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4100 u78 78)⟩,⟨⟨Z1053,Z5418,Z1053,Z1053⟩,⟨Z2213,(R Z6560 u28 28),Z2213,Z2213⟩,⟨Z3318,Z7619,Z3318,Z3318⟩,(R Z4376 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4907 u78 78) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5620,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u121 Z2547 121),(R Z6830 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,Z7830,Z3594,Z3594⟩⟩,⟨⟨Z599,(R Z5031 u78 78),Z599,Z599⟩,⟨Z1638,Z5964,Z1638,Z1638⟩,⟨Z2726,Z7025,Z2726,Z2726⟩,Z3840⟩,⟨⟨Z877,(R Z5178 u84 84),Z877,Z877⟩,⟨(R Z1893 u38 38),Z6328,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3020 57),Z7490,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4140 u84 84)⟩,⟨⟨Z1082,(R Z5448 u100 100),Z1082,Z1082⟩,⟨Z2244,Z6652,Z2244,Z2244⟩,⟨Z3353,Z7665,Z3353,Z3353⟩,(R Z4432 u106 106)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4929 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1391,(R (R Z5668 u100 100) u106 106),Z1391,Z1391⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z6853 u31 31),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3651⟩,⟨⟨Z667,(R Z5067 u84 84),Z667,Z667⟩,⟨(R u65 Z1689 65),Z6036,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2825,(R Z7259 u31 31),Z2825,Z2825⟩,Z3878⟩,⟨⟨Z943,(R Z5225 u106 106),Z943,Z943⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6408,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z3092 u64 64),(R Z7525 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4182 u84 84)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),Z5497,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2319 u61 61),(R Z6754 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3427,Z7714,Z3427,Z3427⟩,(R Z4480 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4496 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1135 7),Z5512,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2342,Z6761,Z2342,Z2342⟩,⟨Z3445,(R (R Z7737 u28 28) u31 31),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z316 7),(R Z4952 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u76 Z1426 76),(R Z5676 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2620,Z6859,Z2620,Z2620⟩,Z3668⟩,⟨⟨Z705,(R Z5089 u84 84),Z705,Z705⟩,⟨(R u65 Z1700 65),Z6060,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2840 63),(R Z7298 u31 31),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3883⟩,⟨⟨(R Z966 u84 84),(R Z5237 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),Z6424,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3105,Z7548,Z3105,Z3105⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4602,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1183,(R Z5547 u106 106),Z1183,Z1183⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6793,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3503,(R Z7757 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z402 1),(R Z4975 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1497 u94 94),(R Z5763 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2658,Z6911,Z2658,Z2658⟩,Z3758⟩,⟨⟨(R u71 Z751 71),(R Z5118 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1771,(R Z6200 u31 31),Z1771,Z1771⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z7360 u28 28),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,(R Z4072 u78 78)⟩,⟨⟨Z1023,(R Z5275 u106 106),Z1023,Z1023⟩,⟨(R Z2161 u10 10),(R Z6500 u31 31),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u126 Z3198 126),(R Z7593 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4332 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4680,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5593 u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6816,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3545,Z7799,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5000 u78 78) u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1602 u127 127),Z5826,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2681,(R (R Z6992 u28 28) u31 31),Z2681,Z2681⟩,Z3806⟩,⟨⟨(R u65 Z840 65),(R (R Z5152 u84 84) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,Z6284,Z1822,Z1822⟩,⟨(R u121 Z2959 121),(R Z7446 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4115 u78 78)⟩,⟨⟨Z1064,(R Z5431 u100 100),Z1064,Z1064⟩,⟨Z2230,(R Z6580 u31 31),Z2230,Z2230⟩,⟨Z3323,(R Z7633 u28 28),Z3323,Z3323⟩,Z4399⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4913 u78 78) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1372,Z5630,Z1372,Z1372⟩,⟨Z2561,(R Z6840 u28 28),Z2561,Z2561⟩,⟨Z3615,Z7851,Z3615,Z3615⟩⟩,⟨⟨Z615,(R Z5045 u78 78),Z615,Z615⟩,⟨(R Z1653 u94 94),Z5984,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2743 u61 61),(R Z7217 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3861⟩,⟨⟨(R u90 Z899 90),(R Z5188 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u102 Z1903 102),Z6356,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7499,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4154 u84 84)⟩,⟨⟨Z1092,(R Z5467 u106 106),Z1092,Z1092⟩,⟨(R u48 Z2253 48),Z6704,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3376,(R (R Z7688 u28 28) u31 31),Z3376,Z3376⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4554 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1148 7),Z5517,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2347,(R Z6770 u31 31),Z2347,Z2347⟩,⟨Z3452,(R Z7741 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z327 71),(R Z4957 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 Z1433 90),(R Z5683 u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2637,Z6863,Z2637,Z2637⟩,Z3710⟩,⟨⟨(R u7 Z716 7),(R Z5096 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,Z6076,Z1706,Z1706⟩,⟨(R u120 Z2855 120),(R Z7322 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z3903 u84 84)⟩,⟨⟨Z971,Z5242,Z971,Z971⟩,⟨Z2083,Z6448,Z2083,Z2083⟩,⟨(R Z3119 u122 122),Z7571,(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4616,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1199,Z5555,Z1199,Z1199⟩,⟨(R u63 Z2417 63),Z6800,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3512,(R Z7766 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z515 u12 12),(R Z4982 u78 78),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 Z1509 62),(R Z5779 u106 106),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2662,(R Z6949 u28 28),Z2662,Z2662⟩,Z3763⟩,⟨⟨(R u48 Z762 48),(R Z5123 u84 84),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1779,Z6224,Z1779,Z1779⟩,⟨(R u57 Z2939 57),Z7379,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4083 u78 78) u106 106)⟩,⟨⟨Z1041,Z5287,Z1041,Z1041⟩,⟨Z2196,Z6520,Z2196,Z2196⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7598 u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,Z4345⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4696,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z5609 u106 106),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u57 Z2512 57),(R Z6820 u31 31),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z7815,Z3550,Z3550⟩⟩,⟨⟨(R u76 (R u74 Z586 74) 76),(R (R Z5016 u78 78) u106 106),(R u76 (R u74 Z586 74) 76),(R u76 (R u74 Z586 74) 76)⟩,⟨Z1606,Z5853,Z1606,Z1606⟩,⟨Z2694,(R Z6997 u28 28),Z2694,Z2694⟩,Z3824⟩,⟨⟨(R u65 Z849 65),(R Z5159 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,Z6300,Z1832,Z1832⟩,⟨(R u121 Z2963 121),(R Z7457 u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4124 u84 84)⟩,⟨⟨Z1073,Z5437,Z1073,Z1073⟩,⟨Z2237,(R Z6600 u31 31),Z2237,Z2237⟩,⟨Z3328,(R (R Z7643 u28 28) u31 31),Z3328,Z3328⟩,Z4408⟩⟩,⟨⟨⟨Z268,(R (R Z4919 u78 78) u84 84),Z268,Z268⟩,⟨Z1384,Z5643,Z1384,Z1384⟩,⟨Z2581,(R Z6845 u28 28),Z2581,Z2581⟩,Z3620⟩,⟨⟨Z625,(R Z5058 u84 84),Z625,Z625⟩,⟨(R Z1658 u94 94),Z6000,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2767 u118 118),Z7242,(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z3866⟩,⟨⟨Z919,Z5214,Z919,Z919⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6372,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u121 Z3047 121),Z7508,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4165 u84 84)⟩,⟨⟨Z1101,Z5473,Z1101,Z1101⟩,⟨(R u76 Z2278 76),Z6720,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3385,(R Z7693 u28 28),Z3385,Z3385⟩,Z4456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4568 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1165 71),(R Z5524 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2358 62),Z6776,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3471,(R Z7746 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z335 7),(R Z4962 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5696 u100 100),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2644,Z6868,Z2644,Z2644⟩,Z3722⟩,⟨⟨(R u71 Z736 71),(R (R Z5103 u84 84) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1727,Z6100,Z1727,Z1727⟩,⟨(R u120 (R u104 Z2910 104) 120),Z7337,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,(R (R Z4052 u78 78) u84 84)⟩,⟨⟨Z977,(R Z5249 u100 100),Z977,Z977⟩,⟨(R u57 Z2093 57),Z6464,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7582,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4240⟩⟩,⟨⟨⟨Z88,Z4632,Z88,Z88⟩,⟨(R u120 Z1212 120),Z5562,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6807,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3522,(R Z7774 u31 31),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z529 76),(R Z4987 u78 78),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1520 62),Z5791,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2666,(R Z6961 u28 28),Z2666,Z2666⟩,Z3780⟩,⟨⟨(R u76 Z790 76),(R (R Z5130 u84 84) u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1791,Z6240,Z1791,Z1791⟩,⟨(R u57 Z2946 57),Z7405,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4091 u78 78)⟩,⟨⟨Z1048,Z5301,Z1048,Z1048⟩,⟨Z2209,(R (R Z6536 u28 28) u31 31),Z2209,Z2209⟩,⟨(R u126 Z3303 126),Z7606,(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4364⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4716,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1355,(R Z5615 u106 106),Z1355,Z1355⟩,⟨(R u121 Z2541 121),Z6826,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,Z7822,Z3579,Z3579⟩⟩,⟨⟨(R u76 Z591 76),(R Z5024 u78 78),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5886,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2719,Z7010,Z2719,Z2719⟩,Z3835⟩,⟨⟨(R u65 Z856 65),(R Z5167 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1844 u40 40),(R Z6316 u31 31),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7472,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4136 u84 84)⟩,⟨⟨Z1077,(R (R Z5444 u100 100) u106 106),Z1077,Z1077⟩,⟨Z2241,Z6632,Z2241,Z2241⟩,⟨Z3341,(R Z7650 u28 28),Z3341,Z3341⟩,(R Z4423 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R (R Z4925 u78 78) u100 100),(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨Z1388,(R (R Z5664 u100 100) u106 106),Z1388,Z1388⟩,⟨Z2590,(R Z6849 u31 31),Z2590,Z2590⟩,Z3645⟩,⟨⟨(R (R Z650 u73 73) u78 78),(R (R Z5063 u84 84) u106 106),(R (R Z650 u73 73) u78 78),(R (R Z650 u73 73) u78 78)⟩,⟨(R u1 Z1672 1),Z6020,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2781 62),(R Z7253 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3875⟩,⟨⟨Z940,Z5220,Z940,Z940⟩,⟨(R u102 Z1957 102),Z6396,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z3060 121),Z7520,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4170 u84 84)⟩,⟨⟨Z1108,Z5484,Z1108,Z1108⟩,⟨Z2310,Z6727,Z2310,Z2310⟩,⟨Z3422,(R Z7699 u31 31),Z3422,Z3422⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4582 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1172 71),(R Z5530 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6786,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3491,(R Z7751 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4969 u78 78) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1484,(R Z5756 u106 106),Z1484,Z1484⟩,⟨Z2649,Z6879,Z2649,Z2649⟩,Z3738⟩,⟨⟨(R u71 Z745 71),(R Z5111 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1744 102),Z6184,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7354 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R Z4064 u78 78)⟩,⟨⟨Z986,(R Z5256 u100 100),Z986,Z986⟩,⟨(R u121 Z2126 121),Z6484,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3192 62),(R (R Z7588 u28 28) u31 31),(R u62 Z3192 62),(R u62 Z3192 62)⟩,Z4319⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4644,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5588 u100 100) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2458 48),Z6811,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3528,(R Z7781 u31 31),Z3528,Z3528⟩⟩,⟨⟨(R u76 (R u74 Z574 74) 76),(R (R Z4994 u78 78) u100 100),(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,⟨Z1590,Z5807,Z1590,Z1590⟩,⟨Z2674,Z6976,Z2674,Z2674⟩,Z3789⟩,⟨⟨(R u1 Z817 1),(R (R Z5136 u84 84) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z6256 u28 28),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u121 Z2955 121),Z7428,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4103 u78 78)⟩,⟨⟨Z1054,(R Z5419 u100 100),Z1054,Z1054⟩,⟨Z2217,(R Z6564 u28 28),Z2217,Z2217⟩,⟨Z3319,Z7620,Z3319,Z3319⟩,(R Z4383 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4908 u78 78) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5623,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u121 Z2548 121),Z6833,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,Z7832,Z3595,Z3595⟩⟩,⟨⟨Z602,(R Z5032 u78 78),Z602,Z602⟩,⟨Z1640,Z5968,Z1640,Z1640⟩,⟨Z2729,(R Z7178 u28 28),Z2729,Z2729⟩,Z3854⟩,⟨⟨(R Z885 u26 26),(R Z5179 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1894 u38 38),Z6340,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3021 57),(R Z7491 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z1083,(R Z5449 u100 100),Z1083,Z1083⟩,⟨Z2245,Z6664,Z2245,Z2245⟩,⟨Z3357,Z7667,Z3357,Z3357⟩,Z4434⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4931 u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1392,(R (R Z5670 u100 100) u106 106),Z1392,Z1392⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6854 u31 31),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3658⟩,⟨⟨(R Z675 u10 10),(R Z5068 u84 84),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u65 Z1692 65),Z6048,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2836 63),Z7266,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3879⟩,⟨⟨Z954,Z5227,Z954,Z954⟩,⟨(R u102 Z1968 102),(R Z6409 u28 28),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7529 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4184 u84 84)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z5501,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2320 u61 61),(R Z6755 u31 31),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3428,Z7728,Z3428,Z3428⟩,(R Z4484 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4500 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1139 7),Z5513,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2344,Z6766,Z2344,Z2344⟩,⟨Z3446,(R (R Z7738 u28 28) u31 31),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z317 7),(R Z4953 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1427,(R Z5678 u100 100),Z1427,Z1427⟩,⟨Z2623,Z6860,Z2623,Z2623⟩,Z3670⟩,⟨⟨(R u7 Z707 7),(R (R Z5090 u84 84) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R Z6064 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2842 63),Z7301,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3884⟩,⟨⟨(R Z967 u84 84),Z5238,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z6428,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3114,Z7555,Z3114,Z3114⟩,Z4203⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4603,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1187,(R Z5549 u106 106),Z1187,Z1187⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6794,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3505,(R Z7763 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z405 1),(R Z4977 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1498 u94 94),(R Z5766 u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2659,(R Z6922 u28 28),Z2659,Z2659⟩,Z3759⟩,⟨⟨Z754,(R Z5119 u84 84),Z754,Z754⟩,⟨Z1773,Z6204,Z1773,Z1773⟩,⟨(R u120 (R Z2926 u118 118) 120),(R Z7364 u31 31),(R u120 (R Z2926 u118 118) 120),(R u120 (R Z2926 u118 118) 120)⟩,(R (R Z4074 u78 78) u100 100)⟩,⟨⟨Z1032,Z5279,Z1032,Z1032⟩,⟨(R Z2162 u10 10),Z6504,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u126 Z3202 126),(R Z7594 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4334⟩⟩,⟨⟨⟨Z141,Z4686,Z141,Z141⟩,⟨(R u121 Z1274 121),(R Z5594 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u48 (R Z2480 u40 40) 48) u64 64),Z6817,(R (R u48 (R Z2480 u40 40) 48) u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64)⟩,⟨Z3546,Z7801,Z3546,Z3546⟩⟩,⟨⟨(R u76 (R u74 Z583 74) 76),(R (R Z5012 u78 78) u106 106),(R u76 (R u74 Z583 74) 76),(R u76 (R u74 Z583 74) 76)⟩,⟨(R Z1603 u127 127),Z5828,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2682,(R Z6993 u28 28),Z2682,Z2682⟩,Z3811⟩,⟨⟨(R u65 Z843 65),(R (R Z5153 u84 84) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1826,Z6288,Z1826,Z1826⟩,⟨(R u121 Z2960 121),(R Z7447 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4116 u78 78)⟩,⟨⟨Z1067,(R Z5433 u106 106),Z1067,Z1067⟩,⟨Z2232,(R Z6588 u31 31),Z2232,Z2232⟩,⟨Z3324,(R Z7634 u31 31),Z3324,Z3324⟩,Z4400⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4915 u78 78) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1373,Z5638,Z1373,Z1373⟩,⟨Z2563,(R Z6841 u28 28),Z2563,Z2563⟩,Z3616⟩,⟨⟨Z618,(R Z5047 u78 78),Z618,Z618⟩,⟨(R Z1654 u94 94),Z5988,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2744 u61 61),Z7221,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3862⟩,⟨⟨(R u90 Z908 90),Z5209,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1905 102),Z6360,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z3033 57),Z7501,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4156 u84 84)⟩,⟨⟨Z1097,(R Z5468 u106 106),Z1097,Z1097⟩,⟨(R u48 Z2254 48),Z6708,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3378,(R Z7689 u28 28),Z3378,Z3378⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4556 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1158 71),Z5519,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2348,Z6771,Z2348,Z2348⟩,⟨Z3456,(R Z7742 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z328 71),(R Z4958 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5685 u100 100),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2640,Z6865,Z2640,Z2640⟩,Z3713⟩,⟨⟨(R u7 Z720 7),(R Z5097 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z6080,Z1712,Z1712⟩,⟨(R u120 Z2858 120),Z7326,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3967⟩,⟨⟨Z973,Z5243,Z973,Z973⟩,⟨(R u57 Z2086 57),Z6452,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3120 u122 122),Z7572,(R Z3120 u122 122),(R Z3120 u122 122)⟩,Z4223⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4627,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1203,Z5557,Z1203,Z1203⟩,⟨Z2440,Z6802,Z2440,Z2440⟩,⟨Z3517,(R Z7767 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z518 u12 12),(R Z4983 u78 78),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 Z1510 62),(R Z5781 u106 106),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2663,Z6953,Z2663,Z2663⟩,Z3775⟩,⟨⟨Z772,(R Z5125 u84 84),Z772,Z772⟩,⟨Z1787,Z6228,Z1787,Z1787⟩,⟨(R u57 Z2940 57),Z7385,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4084 u78 78) u106 106)⟩,⟨⟨Z1044,Z5288,Z1044,Z1044⟩,⟨Z2198,Z6524,Z2198,Z2198⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7599 u31 31),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,Z4348⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4702,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5611 u106 106),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u57 Z2518 57),Z6821,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,Z7817,Z3572,Z3572⟩⟩,⟨⟨(R u76 (R u74 Z587 74) 76),(R (R Z5017 u78 78) u106 106),(R u76 (R u74 Z587 74) 76),(R u76 (R u74 Z587 74) 76)⟩,⟨(R (R Z1627 u28 28) u31 31),Z5855,(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨(R u120 Z2697 120),(R Z6999 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3825⟩,⟨⟨(R u65 Z851 65),(R Z5160 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,Z6304,Z1833,Z1833⟩,⟨(R (R u121 Z2964 121) u122 122),Z7462,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4131 u84 84)⟩,⟨⟨Z1074,Z5438,Z1074,Z1074⟩,⟨Z2238,Z6604,Z2238,Z2238⟩,⟨Z3333,(R Z7645 u28 28),Z3333,Z3333⟩,Z4415⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4922 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1385,Z5645,Z1385,Z1385⟩,⟨Z2582,(R Z6846 u28 28),Z2582,Z2582⟩,Z3633⟩,⟨⟨Z641,(R Z5059 u84 84),Z641,Z641⟩,⟨Z1659,Z6004,Z1659,Z1659⟩,⟨(R Z2769 u118 118),(R Z7249 u28 28),(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z3868⟩,⟨⟨Z922,Z5216,Z922,Z922⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6376,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u121 Z3048 121),(R Z7512 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4166 u84 84)⟩,⟨⟨Z1102,Z5476,Z1102,Z1102⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z6721 u28 28),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3386,(R Z7694 u28 28),Z3386,Z3386⟩,Z4461⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4570 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1167 71),(R Z5526 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6777,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3472,(R Z7747 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z336 7),(R Z4964 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5698 u100 100),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2645,Z6870,Z2645,Z2645⟩,Z3733⟩,⟨⟨(R u71 Z739 71),(R (R Z5105 u84 84) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1732,Z6172,Z1732,Z1732⟩,⟨(R u120 Z2911 120),Z7340,(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R Z4055 u78 78)⟩,⟨⟨Z980,(R Z5252 u100 100),Z980,Z980⟩,⟨(R u57 Z2095 57),Z6468,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7584,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4635,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1217 120),Z5575,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),(R Z6808 u28 28),(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3524,(R Z7776 u31 31),Z3524,Z3524⟩⟩,⟨⟨Z538,(R Z4989 u78 78),Z538,Z538⟩,⟨Z1580,Z5792,Z1580,Z1580⟩,⟨Z2668,(R Z6962 u31 31),Z2668,Z2668⟩,Z3782⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u112 112),(R (R Z5132 u84 84) u100 100),(R (R (R Z808 u72 72) u78 78) u112 112),(R (R (R Z808 u72 72) u78 78) u112 112)⟩,⟨Z1805,Z6244,Z1805,Z1805⟩,⟨(R u57 Z2947 57),(R Z7413 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4092 u78 78)⟩,⟨⟨Z1049,Z5305,Z1049,Z1049⟩,⟨Z2210,(R Z6544 u28 28),Z2210,Z2210⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7612,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩,Z4371⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u72 72) u84 84) u100 100),(R (R Z4904 u78 78) u84 84),(R (R (R (R Z190 u66 66) u72 72) u84 84) u100 100),(R (R (R (R Z190 u66 66) u72 72) u84 84) u100 100)⟩,⟨Z1361,Z5617,Z1361,Z1361⟩,⟨(R u121 Z2542 121),Z6827,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,Z7827,Z3589,Z3589⟩⟩,⟨⟨(R u76 Z592 76),(R Z5025 u78 78),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5918 u31 31),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2723,Z7016,Z2723,Z2723⟩,Z3837⟩,⟨⟨Z859,(R Z5168 u84 84),Z859,Z859⟩,⟨Z1871,Z6320,Z1871,Z1871⟩,⟨Z3018,Z7477,Z3018,Z3018⟩,(R Z4138 u84 84)⟩,⟨⟨Z1079,(R Z5445 u100 100),Z1079,Z1079⟩,⟨Z2242,Z6644,Z2242,Z2242⟩,⟨Z3351,(R Z7651 u28 28),Z3351,Z3351⟩,(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z4927 u78 78) u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1389,(R (R Z5666 u100 100) u106 106),Z1389,Z1389⟩,⟨Z2596,(R Z6850 u31 31),Z2596,Z2596⟩,Z3647⟩,⟨⟨(R Z651 u73 73),(R Z5064 u84 84),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨(R u1 Z1677 1),Z6024,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2790 62),(R Z7254 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3876⟩,⟨⟨Z941,Z5222,Z941,Z941⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6400,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z3069 u127 127),(R (R Z7522 u28 28) u31 31),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4172 u84 84)⟩,⟨⟨Z1114,Z5486,Z1114,Z1114⟩,⟨(R Z2316 u61 61),Z6748,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3424,Z7706,Z3424,Z3424⟩,(R (R Z4474 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4584 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1174 71),(R Z5542 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2401,Z6787,Z2401,Z2401⟩,⟨Z3498,(R Z7752 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z342 7),(R Z4970 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1487,(R Z5757 u106 106),Z1487,Z1487⟩,⟨Z2651,Z6881,Z2651,Z2651⟩,Z3739⟩,⟨⟨(R u71 Z746 71),(R Z5113 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),Z6188,(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨(R u120 (R u104 Z2921 104) 120),(R Z7355 u28 28),(R u120 (R u104 Z2921 104) 120),(R u120 (R u104 Z2921 104) 120)⟩,(R Z4067 u78 78)⟩,⟨⟨Z989,(R Z5268 u106 106),Z989,Z989⟩,⟨(R (R Z2131 u73 73) u106 106),Z6488,(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨(R u62 Z3193 62),(R Z7589 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩,Z4320⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4674,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1251 57),(R Z5589 u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u48 Z2461 48),Z6812,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3530,(R Z7785 u31 31),Z3530,Z3530⟩⟩,⟨⟨(R u76 (R u74 Z575 74) 76),(R (R Z4996 u78 78) u100 100),(R u76 (R u74 Z575 74) 76),(R u76 (R u74 Z575 74) 76)⟩,⟨Z1591,Z5809,Z1591,Z1591⟩,⟨Z2675,Z6978,Z2675,Z2675⟩,Z3801⟩,⟨⟨(R u1 Z823 1),(R (R Z5148 u84 84) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u103 103),(R Z6260 u31 31),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2956 121),Z7438,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4107 u78 78)⟩,⟨⟨Z1056,(R Z5421 u106 106),Z1056,Z1056⟩,⟨Z2220,(R Z6568 u28 28),Z2220,Z2220⟩,⟨Z3320,Z7621,Z3320,Z3320⟩,(R Z4384 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4909 u78 78) u84 84) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1365 u28 28),Z5626,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2550 121),Z6835,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3596,Z7838,Z3596,Z3596⟩⟩,⟨⟨Z605,(R Z5034 u78 78),Z605,Z605⟩,⟨Z1641,Z5972,Z1641,Z1641⟩,⟨Z2735,Z7196,Z2735,Z2735⟩,Z3858⟩,⟨⟨Z887,(R Z5181 u84 84),Z887,Z887⟩,⟨(R Z1895 u38 38),Z6344,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z3022 57),Z7494,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨Z1084,(R Z5450 u100 100),Z1084,Z1084⟩,⟨(R u48 Z2247 48),Z6668,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3372,Z7671,Z3372,Z3372⟩,Z4437⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4932 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u90 Z1421 90),(R Z5672 u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6855 u31 31),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3661⟩,⟨⟨Z676,(R Z5069 u84 84),Z676,Z676⟩,⟨(R u65 Z1694 65),Z6049,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2837,Z7268,Z2837,Z2837⟩,Z3880⟩,⟨⟨Z958,Z5231,Z958,Z958⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6412 u28 28),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7533 u31 31),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4196⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z5504,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2325,Z6756,Z2325,Z2325⟩,⟨Z3430,(R (R Z7733 u28 28) u31 31),Z3430,Z3430⟩,(R Z4492 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4506 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1141 7),Z5515,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2345,Z6767,Z2345,Z2345⟩,⟨Z3447,(R (R Z7739 u28 28) u31 31),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4954 u78 78) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u76 Z1430 76),(R Z5681 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2632,Z6861,Z2632,Z2632⟩,Z3707⟩,⟨⟨(R u7 Z710 7),(R (R Z5092 u84 84) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z6068 u31 31),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2848 u56 56),(R Z7310 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3885⟩,⟨⟨(R Z968 u84 84),Z5239,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),Z6440,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3117,Z7567,Z3117,Z3117⟩,(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4604,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1193,Z5553,Z1193,Z1193⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6795,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3506,(R Z7764 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z493,(R (R Z4979 u78 78) u100 100),Z493,Z493⟩,⟨Z1499,(R Z5775 u106 106),Z1499,Z1499⟩,⟨Z2660,Z6926,Z2660,Z2660⟩,Z3760⟩,⟨⟨Z758,(R Z5121 u84 84),Z758,Z758⟩,⟨Z1776,Z6208,Z1776,Z1776⟩,⟨(R u57 Z2933 57),(R Z7366 u31 31),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4076 u78 78) u100 100)⟩,⟨⟨Z1034,Z5280,Z1034,Z1034⟩,⟨Z2189,Z6508,Z2189,Z2189⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R Z7595 u28 28),(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126)⟩,Z4336⟩⟩,⟨⟨⟨Z157,Z4688,Z157,Z157⟩,⟨(R u121 Z1276 121),(R Z5596 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2507,Z6818,Z2507,Z2507⟩,⟨Z3547,Z7806,Z3547,Z3547⟩⟩,⟨⟨(R u76 (R u74 Z584 74) 76),(R (R Z5013 u78 78) u106 106),(R u76 (R u74 Z584 74) 76),(R u76 (R u74 Z584 74) 76)⟩,⟨(R Z1604 u127 127),Z5830,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2686,(R Z6994 u28 28),Z2686,Z2686⟩,Z3821⟩,⟨⟨(R u65 Z845 65),(R (R Z5155 u84 84) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,Z6292,Z1827,Z1827⟩,⟨(R u121 Z2961 121),(R Z7449 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4121 u84 84)⟩,⟨⟨Z1070,Z5434,Z1070,Z1070⟩,⟨Z2233,(R Z6592 u31 31),Z2233,Z2233⟩,⟨Z3325,Z7637,Z3325,Z3325⟩,Z4404⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4916 u78 78) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1375,Z5639,Z1375,Z1375⟩,⟨Z2566,(R Z6842 u28 28),Z2566,Z2566⟩,Z3618⟩,⟨⟨Z620,(R Z5049 u78 78),Z620,Z620⟩,⟨(R Z1655 u94 94),(R Z5992 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2745 u61 61),(R Z7228 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3863⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R Z5210 u100 100),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1914,(R Z6364 u28 28),Z1914,Z1914⟩,⟨(R u57 Z3034 57),(R Z7502 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4159 u84 84)⟩,⟨⟨Z1098,(R Z5469 u106 106),Z1098,Z1098⟩,⟨Z2256,Z6717,Z2256,Z2256⟩,⟨Z3382,(R Z7690 u28 28),Z3382,Z3382⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4559 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1161 71),(R (R Z5522 u100 100) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6772,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3458,(R Z7744 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z330 71),(R Z4960 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1447,(R Z5693 u100 100),Z1447,Z1447⟩,⟨Z2642,Z6866,Z2642,Z2642⟩,Z3715⟩,⟨⟨(R u7 Z723 7),(R Z5098 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,Z6092,Z1720,Z1720⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z7333 u28 28),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,(R (R Z4050 u78 78) u84 84)⟩,⟨⟨Z974,Z5245,Z974,Z974⟩,⟨(R u57 Z2089 57),(R Z6456 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3121 u122 122),Z7577,(R Z3121 u122 122),(R Z3121 u122 122)⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4630,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1205 u56 56),Z5560,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),Z6804,(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3519,(R Z7768 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z519,(R Z4985 u78 78),Z519,Z519⟩,⟨(R u62 Z1515 62),(R Z5784 u106 106),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2664,Z6955,Z2664,Z2664⟩,Z3776⟩,⟨⟨(R u48 Z774 48),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1788,Z6232,Z1788,Z1788⟩,⟨(R u57 Z2941 57),Z7386,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4086 u78 78)⟩,⟨⟨Z1046,Z5290,Z1046,Z1046⟩,⟨Z2202,Z6528,Z2202,Z2202⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7601 u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,Z4352⟩⟩,⟨⟨⟨Z164,Z4703,Z164,Z164⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5612 u106 106),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 Z2535 121),Z6822,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,Z7819,Z3574,Z3574⟩⟩,⟨⟨(R u76 (R u74 Z588 74) 76),(R (R Z5019 u78 78) u106 106),(R u76 (R u74 Z588 74) 76),(R u76 (R u74 Z588 74) 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5858,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u120 Z2703 120),(R Z7000 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3830⟩,⟨⟨(R u65 Z853 65),(R Z5161 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,Z6308,Z1834,Z1834⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7468,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4132 u84 84)⟩,⟨⟨Z1075,Z5439,Z1075,Z1075⟩,⟨Z2239,Z6620,Z2239,Z2239⟩,⟨Z3337,(R Z7646 u28 28),Z3337,Z3337⟩,Z4416⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4923 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1386,Z5648,Z1386,Z1386⟩,⟨Z2584,(R Z6847 u28 28),Z2584,Z2584⟩,Z3642⟩,⟨⟨(R (R Z646 u73 73) u78 78),(R Z5060 u84 84),(R (R Z646 u73 73) u78 78),(R (R Z646 u73 73) u78 78)⟩,⟨(R u1 Z1663 1),Z6008,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2770 u118 118),(R Z7250 u28 28),(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3873⟩,⟨⟨Z926,Z5217,Z926,Z926⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6380,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u121 Z3058 121),Z7516,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4167 u84 84)⟩,⟨⟨Z1103,Z5479,Z1103,Z1103⟩,⟨Z2295,(R Z6722 u31 31),Z2295,Z2295⟩,⟨Z3388,(R Z7695 u28 28),Z3388,Z3388⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4571 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1169 71),(R Z5527 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6780,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3479,(R Z7748 u28 28),Z3479,Z3479⟩⟩,⟨⟨(R u7 Z337 7),(R Z4966 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5700 u100 100),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2646,Z6871,Z2646,Z2646⟩,Z3735⟩,⟨⟨(R u71 Z740 71),(R Z5107 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1734 u38 38),Z6176,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 (R u104 Z2912 104) 120),Z7347,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,(R Z4056 u78 78)⟩,⟨⟨Z982,(R Z5253 u100 100),Z982,Z982⟩,⟨(R u121 Z2121 121),Z6472,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7586,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4315⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4636,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1223 120),Z5579,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z6809 u31 31),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3525,(R Z7778 u31 31),Z3525,Z3525⟩⟩,⟨⟨(R Z545 u73 73),(R (R (R Z4992 u78 78) u100 100) u106 106),(R Z545 u73 73),(R Z545 u73 73)⟩,⟨Z1581,Z5802,Z1581,Z1581⟩,⟨Z2669,Z6965,Z2669,Z2669⟩,Z3783⟩,⟨⟨Z811,(R (R Z5133 u84 84) u100 100),Z811,Z811⟩,⟨(R (R Z1813 u100 100) u103 103),Z6248,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7416,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4099 u78 78)⟩,⟨⟨Z1051,Z5308,Z1051,Z1051⟩,⟨Z2212,(R Z6548 u28 28),Z2212,Z2212⟩,⟨Z3317,Z7614,Z3317,Z3317⟩,Z4372⟩⟩,⟨⟨⟨Z194,(R (R Z4906 u78 78) u84 84),Z194,Z194⟩,⟨(R (R Z1362 u28 28) u31 31),Z5619,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u121 Z2544 121),(R Z6829 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3591,Z7828,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z597 76),(R Z5030 u78 78),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1637,Z5956,Z1637,Z1637⟩,⟨Z2725,Z7018,Z2725,Z2725⟩,Z3839⟩,⟨⟨Z864,(R Z5170 u84 84),Z864,Z864⟩,⟨Z1885,Z6324,Z1885,Z1885⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7489,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4139 u84 84)⟩,⟨⟨Z1080,(R Z5446 u100 100),Z1080,Z1080⟩,⟨(R u48 Z2243 48),Z6648,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3352,(R Z7654 u31 31),Z3352,Z3352⟩,(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4928 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1390,(R (R Z5667 u100 100) u106 106),Z1390,Z1390⟩,⟨Z2602,(R Z6852 u31 31),Z2602,Z2602⟩,Z3649⟩,⟨⟨Z654,(R Z5065 u84 84),Z654,Z654⟩,⟨(R u1 Z1678 1),Z6028,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z7255 u28 28),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,Z3877⟩,⟨⟨Z942,(R Z5223 u100 100),Z942,Z942⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6404,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3071,(R Z7523 u28 28),Z3071,Z3071⟩,(R Z4176 u84 84)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),Z5495,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2318 u61 61),Z6752,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3425,Z7712,Z3425,Z3425⟩,(R Z4478 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4590,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1175 71),(R Z5545 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u48 Z2402 48),Z6789,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3500,(R Z7753 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z398 1),(R Z4971 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1495 u94 94),(R Z5759 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2655,Z6883,Z2655,Z2655⟩,Z3741⟩,⟨⟨(R u71 Z748 71),(R (R Z5115 u84 84) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z6192,Z1765,Z1765⟩,⟨(R u120 Z2922 120),(R Z7356 u28 28),(R u120 Z2922 120),(R u120 Z2922 120)⟩,(R Z4068 u78 78)⟩,⟨⟨(R Z992 u28 28),(R Z5271 u106 106),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2157,Z6492,Z2157,Z2157⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7590 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4675,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5590 u100 100),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u48 Z2467 48),Z6814,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3531,(R Z7796 u31 31),Z3531,Z3531⟩⟩,⟨⟨(R u76 (R u74 Z576 74) 76),(R (R Z4997 u78 78) u100 100),(R u76 (R u74 Z576 74) 76),(R u76 (R u74 Z576 74) 76)⟩,⟨Z1600,Z5812,Z1600,Z1600⟩,⟨Z2676,Z6986,Z2676,Z2676⟩,Z3803⟩,⟨⟨(R u1 Z828 1),(R (R Z5149 u84 84) u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1820,Z6268,Z1820,Z1820⟩,⟨(R u121 Z2957 121),(R (R Z7444 u28 28) u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4108 u78 78)⟩,⟨⟨Z1058,Z5423,Z1058,Z1058⟩,⟨Z2221,(R Z6572 u31 31),Z2221,Z2221⟩,⟨Z3321,Z7622,Z3321,Z3321⟩,Z4388⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4911 u78 78) u84 84) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5627,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u121 Z2551 121),Z6837,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3613,Z7842,Z3613,Z3613⟩⟩,⟨⟨Z606,(R Z5042 u78 78),Z606,Z606⟩,⟨Z1649,Z5976,Z1649,Z1649⟩,⟨(R Z2740 u61 61),(R Z7205 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3859⟩,⟨⟨(R u90 Z895 90),(R Z5183 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1897,Z6348,Z1897,Z1897⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7495,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨Z1086,(R Z5452 u100 100),Z1086,Z1086⟩,⟨(R u48 Z2248 48),Z6672,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3373,Z7672,Z3373,Z3373⟩,Z4439⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z4933 u78 78),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5674 u100 100),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2613,Z6856,Z2613,Z2613⟩,Z3663⟩,⟨⟨(R Z677 u10 10),(R Z5071 u84 84),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u65 Z1695 65),Z6052,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2838,Z7274,Z2838,Z2838⟩,Z3881⟩,⟨⟨Z961,Z5233,Z961,Z961⟩,⟨(R u7 Z1990 7),(R Z6416 u31 31),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7535 u31 31),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4197⟩,⟨⟨Z1129,(R Z5509 u100 100),Z1129,Z1129⟩,⟨Z2334,Z6758,Z2334,Z2334⟩,⟨Z3441,(R (R Z7734 u28 28) u31 31),Z3441,Z3441⟩,(R Z4494 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28361 ok28361)
