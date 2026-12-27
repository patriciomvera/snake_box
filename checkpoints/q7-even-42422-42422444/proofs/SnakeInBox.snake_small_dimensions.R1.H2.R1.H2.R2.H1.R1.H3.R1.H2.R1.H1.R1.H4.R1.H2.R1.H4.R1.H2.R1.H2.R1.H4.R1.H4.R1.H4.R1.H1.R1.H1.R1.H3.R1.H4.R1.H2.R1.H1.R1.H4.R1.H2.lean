import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s24285 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 126456722931776) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 16711688345) (lf 1117018066544164964) (lf 16711688345) (lf 16711688345)) (node (lf 55531981545509) (lf 8781541973183208931348) (lf 55531981545509) (lf 55531981545509)) (lf 3359063)) (node (node (lf 1812127763) (lf 8633941012189639344172) (lf 1812127763) (lf 1812127763)) (node (lf 14161584323) (lf 137999447015456) (lf 14161584323) (lf 14161584323)) (node (lf 7584211047) (lf 972886377069330470) (lf 7584211047) (lf 7584211047)) (lf 12080734260)) (node (node (lf 837756402512576650) (lf 9371810780636921724982) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13624713357) (lf 720657306387382280) (lf 13624713357) (lf 13624713357)) (lf 17114800375) (lf 102264782405656)) (node (node (lf 129754989961386) (lf 9150485886046581620800) (lf 129754989961386) (lf 129754989961386)) (node (lf 1108004270019068102) (lf 114355518177288) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3293449) (lf 9371972893730832941080))) (node (node (node (lf 872488965) (lf 125358687682646) (lf 872488965) (lf 872488965)) (node (lf 9224218816401005428890) (lf 9371999957110039068772) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16040911047) (lf 936831191234166806) (lf 16040911047) (lf 16040911047)) (lf 3391851)) (node (node (lf 98966248267922) (lf 9371972904725949218860) (lf 98966248267922) (lf 98966248267922)) (node (lf 1026930679425286276) (lf 138001460477990) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1144046262788374734) (lf 972885277557686320) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 16107233392)) (node (node (lf 123705863954585) (lf 1117012566570106934) (lf 123705863954585) (lf 123705863954585)) (node (lf 1071971074416656582) (lf 936831191234035720) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2089211) (lf 981879286967664664)) (node (node (lf 7583834161) (lf 8634112159970596012096) (lf 7583834161) (lf 7583834161)) (node (lf 123709622509769) (lf 972854491231862796) (lf 123709622509769) (lf 123709622509769)) (lf 3244321) (lf 14631141420))) (node (node (node (lf 145137145552900) (lf 16107962480) (lf 145137145552900) (lf 145137145552900)) (node (lf 69823216705591) (lf 16844718088) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876169) (lf 891800691847495712) (lf 1876169) (lf 1876169)) (lf 3375481)) (node (node (lf 6715326495144419672198) (lf 1008911881727377460) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 44535120453701) (lf 134702925594672) (lf 44535120453701) (lf 44535120453701)) (node (lf 811059) (lf 972881979425620030) (lf 811059) (lf 811059)) (lf 1080963975456096310)) (node (node (lf 15235113123) (lf 7379562422871689527354) (lf 15235113123) (lf 15235113123)) (node (lf 712787) (lf 104457765699592) (lf 712787) (lf 712787)) (lf 1720444884563640382) (lf 7896044216647034552344)) (node (node (lf 12282388627) (lf 1035947774485250120) (lf 12282388627) (lf 12282388627)) (node (lf 137453651968154) (lf 7231844334202947633172) (lf 137453651968154) (lf 137453651968154)) (lf 3506485) (lf 126455917625396))) (node (node (node (lf 1187975) (lf 139654083887216) (lf 1187975) (lf 1187975)) (node (lf 1144019321196298398) (lf 137998641790996) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9224444022773874507946) (lf 130849265991716) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 10201653272)) (node (node (lf 10330573015638421454868) (lf 7379535399074901999670) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14564270277) (lf 1103490773108179006) (lf 14564270277) (lf 14564270277)) (lf 1728691) (lf 1026938371845161046)) (node (node (lf 837764100167843978) (lf 1144034164602814522) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5973254165) (lf 6308626440) (lf 5973254165) (lf 5973254165)) (lf 17248821441) (lf 8634040080386325397528)) (node (node (lf 11437512784544503578662) (lf 9372026963314640552008) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6778806307) (lf 765693303735009300) (lf 6778806307) (lf 6778806307)) (lf 3522881) (lf 139650191573046)))) (node (node (node (node (lf 1335429) (lf 139650862661696) (lf 1335429) (lf 1335429)) (node (lf 34638576050203) (lf 1144040763820064870) (lf 34638576050203) (lf 34638576050203)) (node (lf 195719848296484) (lf 936830092662407188) (lf 195719848296484) (lf 195719848296484)) (lf 3514795)) (node (node (lf 14161191059) (lf 7896107278036934131756) (lf 14161191059) (lf 14161191059)) (node (lf 15235342531) (lf 16441983012) (lf 15235342531) (lf 15235342531)) (node (lf 8523735147) (lf 972891874627551270) (lf 8523735147) (lf 8523735147)) (lf 12886040640)) (node (node (lf 8043618172539877081226) (lf 9150485880549023481910) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15906414733) (lf 81367081844744) (lf 15906414733) (lf 15906414733)) (lf 17114783927) (lf 14630977560)) (node (node (lf 129754989961356) (lf 8855401031261475225664) (lf 129754989961356) (lf 129754989961356)) (node (lf 1108003719927611542) (lf 666609713886167052) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3244301) (lf 8855491081263790243864))) (node (node (node (lf 1409392645) (lf 136353804124246) (lf 1409392645) (lf 1409392645)) (node (lf 12685107373) (lf 9150639029324633423974) (lf 12685107373) (lf 12685107373)) (node (lf 1108016365720846534) (lf 891795194289455126) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3285391)) (node (node (lf 1237015) (lf 7379517383576880857140) (lf 1237015) (lf 1237015)) (node (lf 56630687883331) (lf 134703730999334) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856716849) (lf 108857959956528) (lf 62129856716849) (lf 62129856716849)) (lf 17046757502)) (node (node (lf 123708011454609) (lf 8486529194683838267446) (lf 123708011454609) (lf 123708011454609)) (node (lf 15101206735) (lf 87964151709704) (lf 15101206735) (lf 15101206735)) (lf 2105595) (lf 9371720692151699734552)) (node (node (lf 3691421747) (lf 8855491103254022799424) (lf 3691421747) (lf 3691421747)) (node (lf 136903762043033) (lf 76972122570764) (lf 136903762043033) (lf 136903762043033)) (lf 3195173) (lf 128654404042796))) (node (node (node (lf 1269899) (lf 128658162139236) (lf 1269899) (lf 1269899)) (node (lf 106115691405471) (lf 134703462531080) (lf 106115691405471) (lf 106115691405471)) (node (lf 1117024664420122824) (lf 891800691847512096) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3473785)) (node (node (lf 7896026205551422750854) (lf 9371810779537410097204) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 44535120453641) (lf 138001997414448) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007267) (lf 7969930296323065118788) (lf 2007267) (lf 2007267)) (lf 1080969472745799744)) (node (node (lf 55528894275589) (lf 8855301948771138011194) (lf 55528894275589) (lf 55528894275589)) (node (lf 14698602707) (lf 114354578309128) (lf 14698602707) (lf 14698602707)) (lf 1153061709118619838) (lf 8412580072309605793816)) (node (node (lf 29140480991253) (lf 1117015866312949832) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622460577) (lf 81366410887188) (lf 123709622460577) (lf 123709622460577)) (lf 3424567) (lf 139650057355316))) (node (node (node (lf 1695883) (lf 7084369473998944649260) (lf 1695883) (lf 1695883)) (node (lf 175926223028256) (lf 134700241125398) (lf 175926223028256) (lf 175926223028256)) (node (lf 15906726061) (lf 1071965570347876388) (lf 15906726061) (lf 15906726061)) (lf 900803497418096664)) (node (node (lf 119307817394327) (lf 8633913996089433210934) (lf 119307817394327) (lf 119307817394327)) (node (lf 22146539586) (lf 1103500669115629636) (lf 22146539586) (lf 22146539586)) (lf 2007221) (lf 1144031962157006934)) (node (node (lf 1053944578863022218) (lf 9371972912422530613306) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 52232775721031) (lf 972881979022753800) (lf 52232775721031) (lf 52232775721031)) (lf 3227907) (lf 1026940572009267224)) (node (node (lf 1107989974220161174) (lf 1117015867252473942) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7181459491) (lf 936830091722620948) (lf 7181459491) (lf 7181459491)) (lf 3211591) (lf 15033909306)))) (node (node (node (node (lf 1597575) (lf 125357748158536) (lf 1597575) (lf 1597575)) (node (lf 105016045559963) (lf 1144046261378203760) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892455) (lf 720658406972850198) (lf 1892455) (lf 1892455)) (lf 3457381)) (node (node (lf 12013756563) (lf 9371846803936382615596) (lf 12013756563) (lf 12013756563)) (node (lf 6778593349) (lf 16844718116) (lf 6778593349) (lf 6778593349)) (node (lf 132507192090831) (lf 8781505956480817807402) (lf 132507192090831) (lf 132507192090831)) (lf 1785991)) (node (node (lf 10671579287) (lf 8412679167994082541622) (lf 10671579287) (lf 10671579287)) (node (lf 129755929673868) (lf 972858889278226440) (lf 129755929673868) (lf 129755929673868)) (lf 9372063017957162926262) (lf 128653061865496)) (node (node (lf 909361) (lf 1026940574693621824) (lf 909361) (lf 909361)) (node (lf 5973401625) (lf 7305586270103599759372) (lf 5973401625) (lf 5973401625)) (lf 3326231) (lf 9372026936926361485336))) (node (node (node (lf 4630683653) (lf 15436824678) (lf 4630683653) (lf 4630683653)) (node (lf 864795044787683500) (lf 9372063010803357253738) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 16712081639) (lf 7305793441184017317910) (lf 16712081639) (lf 16712081639)) (lf 3457393)) (node (node (lf 1252047977019793426) (lf 8486322028001467220020) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 127008023060679) (lf 134704670638118) (lf 127008023060679) (lf 127008023060679)) (node (lf 17248952559) (lf 7305793463174249873470) (lf 17248952559) (lf 17248952559)) (lf 119858311290924)) (node (node (lf 1008911880453079184) (lf 9371972910223507357750) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 16174948553) (lf 972865486348091400) (lf 16174948553) (lf 16174948553)) (lf 2105581) (lf 7084369463003828371480)) (node (node (lf 3959873587) (lf 9372026958916594040896) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454570696) (lf 675621310516346900) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3391789) (lf 100067638165556))) (node (node (node (lf 147337511018500) (lf 128658296356966) (lf 147337511018500) (lf 147337511018500)) (node (lf 105015911309471) (lf 138003205521416) (lf 105015911309471) (lf 105015911309471)) (node (lf 1630361895557480490) (lf 972865486348222496) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3219847)) (node (node (lf 48929945346069) (lf 8855401024664405458996) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933166948361) (lf 138002668585008) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023651) (lf 972888576495386698) (lf 2023651) (lf 2023651)) (lf 1026930675263766600)) (node (node (lf 6912663591) (lf 981894682412384314) (lf 6912663591) (lf 6912663591)) (node (lf 14698569875) (lf 93461709930504) (lf 14698569875) (lf 14698569875)) (lf 17249067249) (lf 9371810764144247308312)) (node (node (lf 169328347742228) (lf 8634112164368642523208) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709555343520) (lf 81370168983572) (lf 123709555343520) (lf 123709555343520)) (lf 3440955) (lf 117659958689846))) (node (node (node (lf 927828394321723526) (lf 8412535047308448284716) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12953575585) (lf 1103490770423824406) (lf 12953575585) (lf 12953575585)) (node (lf 1941733) (lf 972881979022753830) (lf 1941733) (lf 1941733)) (lf 1026904286984699928)) (node (node (lf 14563942553) (lf 7896071254737473241142) (lf 14563942553) (lf 14563942553)) (node (lf 15772246211) (lf 1103512765085892696) (lf 15772246211) (lf 15772246211)) (lf 8121147479) (lf 1080989263955099748)) (node (node (lf 24741897609229) (lf 9371999934020294885434) (lf 24741897609229) (lf 24741897609229)) (node (lf 65426780905495) (lf 936856480001851400) (lf 65426780905495) (lf 65426780905495)) (lf 3482023) (lf 1026943870544150552)) (node (node (lf 16711688375) (lf 9371999949413457674326) (lf 16711688375) (lf 16711688375)) (node (lf 15369789603) (lf 7305793440084505690132) (lf 15369789603) (lf 15369789603)) (lf 3195211) (lf 131953878499386)))) (node (node (node (node (lf 1597587) (lf 136352864600136) (lf 1597587) (lf 1597587)) (node (lf 105015911211163) (lf 8855473108646722584676) (lf 105015911211163) (lf 105015911211163)) (node (lf 13208400238163494748198) (lf 82466593603606) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408231)) (node (node (lf 3556941843) (lf 1035947772606201900) (lf 3556941843) (lf 3556941843)) (node (lf 15369543875) (lf 138000118136870) (lf 15369543875) (lf 15369543875)) (node (lf 140203773485263) (lf 972881979022753840) (lf 140203773485263) (lf 140203773485263)) (lf 15301927012)) (node (node (lf 1318945) (lf 9371909859828724056118) (lf 1318945) (lf 1318945)) (node (lf 16040730831) (lf 82465922400264) (lf 16040730831) (lf 16040730831)) (lf 206716307161176) (lf 6715389545532692463640)) (node (node (lf 516135) (lf 1144037463540351040) (lf 516135) (lf 516135)) (node (lf 8120901705) (lf 720652912501719052) (lf 8120901705) (lf 8120901705)) (lf 3244315) (lf 102266124582956))) (node (node (node (lf 13221666949) (lf 17047437438) (lf 13221666949) (lf 13221666949)) (node (lf 69823350956091) (lf 16441966600) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892553) (lf 8781623039076013375510) (lf 1892553) (lf 1892553)) (lf 3391859)) (node (node (lf 118207768879251) (lf 1008908583192444980) (lf 118207768879251) (lf 118207768879251)) (node (lf 8486466154191170060422) (lf 138004682096678) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153054011731837136) (lf 7674737351848366751806) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 963870384875814966)) (node (node (lf 2617548835) (lf 9371999931821271629878) (lf 2617548835) (lf 2617548835)) (node (lf 123709085524113) (lf 107756703219720) (lf 123709085524113) (lf 123709085524113)) (lf 1941693) (lf 8855256894083166552088)) (node (node (lf 12148170915) (lf 8855401035659521736776) (lf 12148170915) (lf 12148170915)) (node (lf 1117015867454455960) (lf 675621314274443284) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3375413) (lf 117659824472116))) (node (node (node (lf 11611021453) (lf 131957099724906) (lf 11611021453) (lf 11611021453)) (node (lf 864796144299327646) (lf 134699570036748) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9224444023324234498250) (lf 7674737335355692335136) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3408255)) (node (node (lf 18143619751945) (lf 1117015864970772532) (lf 18143619751945) (lf 18143619751945)) (node (lf 114912455614661) (lf 16845094960) (lf 114912455614661) (lf 114912455614661)) (lf 2056403) (lf 1080973871060746312)) (node (node (lf 102815948431523) (lf 9371846811632964010042) (lf 102815948431523) (lf 102815948431523)) (node (lf 680005) (lf 108856349163528) (lf 680005) (lf 680005)) (lf 17249018081) (lf 9150485864056349065240)) (node (node (lf 1098981675319574676) (lf 8855491107652069310536) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1859683) (lf 891794094777745428) (lf 1859683) (lf 1859683)) (lf 3375425) (lf 126456051843126))) (node (node (node (lf 114359947894924) (lf 7379535393577343860780) (lf 114359947894924) (lf 114359947894924)) (node (lf 5033730115) (lf 134700509560858) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929895) (lf 972885277557686310) (lf 62129856929895) (lf 62129856929895)) (lf 1116976279532273688)) (node (node (lf 155035032051730) (lf 8486367065097252634678) (lf 155035032051730) (lf 155035032051730)) (node (lf 14027415749) (lf 891789696731021320) (lf 14027415749) (lf 14027415749)) (lf 8523800631) (lf 1117019160485757030)) (node (node (lf 1351106279510458380) (lf 981894682815037504) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 135804250415303) (lf 972886377069330440) (lf 135804250415303) (lf 135804250415303)) (lf 3178761) (lf 1144037460855996440)) (node (node (lf 1482905) (lf 128657894621290) (lf 1482905) (lf 1482905)) (node (lf 15772442819) (lf 8781532965983954173972) (lf 15772442819) (lf 15772442819)) (lf 3391829) (lf 117660629778496))))) (node (node (node (node (node (lf 1106053) (lf 128655746220096) (lf 1106053) (lf 1106053)) (node (lf 2039961) (lf 1144039664308437092) (lf 2039961) (lf 2039961)) (node (lf 195719848542276) (lf 7969903248337021779988) (lf 195719848542276) (lf 195719848542276)) (lf 3424599)) (node (node (lf 10134659219) (lf 8855301941074556616748) (lf 10134659219) (lf 10134659219)) (node (lf 15235326147) (lf 134700912214048) (lf 15235326147) (lf 15235326147)) (node (lf 8523751535) (lf 108857959956518) (lf 8523751535) (lf 8523751535)) (lf 12214919222)) (node (node (lf 981871590588432522) (lf 7896107283534492270646) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15906513093) (lf 81366276538376) (lf 15906513093) (lf 15906513093)) (lf 16712130775) (lf 105563317338136)) (node (node (lf 129753983303820) (lf 9371846814931498893376) (lf 129753983303820) (lf 129753983303820)) (node (lf 972895731106496662) (lf 118753564753928) (lf 972895731106496662) (lf 972895731106496662)) (lf 3326217) (lf 8634112137980363456536))) (node (node (node (lf 1409359877) (lf 126458199326806) (lf 1409359877) (lf 1409359877)) (node (lf 9224227823600260169882) (lf 9150666049822886068324) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781959) (lf 972859988790001686) (lf 16577781959) (lf 16577781959)) (lf 3441003)) (node (node (lf 810731505810817156) (lf 9371999926323713490988) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1630279) (lf 134703328296998) (lf 1630279) (lf 1630279)) (node (lf 1144046262788341966) (lf 107758448312368) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 16107266160)) (node (node (lf 123708011454623) (lf 1144034164334379062) (lf 123708011454623) (lf 123708011454623)) (node (lf 1712209) (lf 972859988789870600) (lf 1712209) (lf 1712209)) (lf 2056427) (lf 8486276976612030644248)) (node (node (lf 62126769446957) (lf 8855473088855513284672) (lf 62126769446957) (lf 62126769446957)) (node (lf 136904298930391) (lf 76972122488844) (lf 136904298930391) (lf 136904298930391)) (lf 3277089) (lf 15033794604))) (node (node (node (lf 145140366778372) (lf 16644833400) (lf 145140366778372) (lf 145140366778372)) (node (lf 8523341883) (lf 134702925594632) (lf 8523341883) (lf 8523341883)) (node (lf 2040049) (lf 936836688792289312) (lf 2040049) (lf 2040049)) (lf 3408249)) (node (node (lf 7895918115861830975622) (lf 8412580087702768582708) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 48933166964805) (lf 138001460478000) (lf 48933166964805) (lf 48933166964805)) (node (lf 679987) (lf 7674737355146901635140) (lf 679987) (lf 679987)) (lf 900822189115768890)) (node (node (lf 124256760709283) (lf 981890284365807674) (lf 124256760709283) (lf 124256760709283)) (node (lf 679955) (lf 107756703236104) (lf 679955) (lf 679955)) (lf 140204310388927) (lf 9371783742546483036184)) (node (node (lf 12550824099) (lf 1117012567778066504) (lf 12550824099) (lf 12550824099)) (node (lf 1126020317460381850) (lf 7305631310497920057364) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3522869) (lf 128654940913716))) (node (node (node (lf 1302673) (lf 139654620758136) (lf 1302673) (lf 1302673)) (node (lf 1581121) (lf 1130507970007253012) (lf 1581121) (lf 1581121)) (node (lf 16175177963) (lf 1071961172301299748) (lf 16175177963) (lf 16175177963)) (lf 774702707851493400)) (node (node (lf 10330573011789929414664) (lf 981886985562439734) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 14564335817) (lf 1103496270666399806) (lf 14564335817) (lf 14564335817)) (lf 9224480056518695862450) (lf 1035945571099918422)) (node (node (lf 1053936882281627786) (lf 1117015865373425722) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 565269) (lf 882809985133166600) (lf 565269) (lf 565269)) (lf 9482770504547611443392) (lf 8855401009271242670104)) (node (node (lf 11437512784544503578646) (lf 9372062992111659581512) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181492323) (lf 882786895388868628) (lf 7181492323) (lf 7181492323)) (lf 3547567) (lf 105565599039546)))) (node (node (node (node (lf 1597573) (lf 117661166649416) (lf 1597573) (lf 1597573)) (node (lf 1414164371814629418) (lf 1080992568060018794) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789637) (lf 972858889681436692) (lf 15369789637) (lf 15369789637)) (lf 3375461)) (node (node (lf 10403111059) (lf 981894681472860204) (lf 10403111059) (lf 10403111059)) (node (lf 15235375299) (lf 16844636196) (lf 15235375299) (lf 15235375299)) (node (lf 8523735143) (lf 114355518177318) (lf 8523735143) (lf 8523735143)) (lf 13422878792)) (node (node (lf 10805829787) (lf 9371846809433940754486) (lf 10805829787) (lf 10805829787)) (node (lf 129756332376260) (lf 882786895388639240) (lf 129756332376260) (lf 129756332376260)) (lf 16577781975) (lf 15033630744)) (node (node (lf 401451) (lf 9150548936441364922432) (lf 401451) (lf 401451)) (node (lf 1777753) (lf 675616912335618060) (lf 1777753) (lf 1777753)) (lf 3162391) (lf 9150638986443679940632))) (node (node (node (lf 2483134469) (lf 139652339056726) (lf 2483134469) (lf 2483134469)) (node (lf 12953559221) (lf 9150666050922397696102) (lf 12953559221) (lf 12953559221)) (node (lf 16175128805) (lf 936831191234248726) (lf 16175128805) (lf 16175128805)) (lf 3375473)) (node (node (lf 47830433718291) (lf 7896026217641687826484) (lf 47830433718291) (lf 47830433718291)) (node (lf 1468220762355195970) (lf 138002265882662) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 202317723713616) (lf 972891874627551280) (lf 202317723713616) (lf 202317723713616)) (lf 17046790270)) (node (node (lf 864779649745617040) (lf 8634103147273783115830) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 16174948559) (lf 882793492458504200) (lf 16174948559) (lf 16174948559)) (lf 2056429) (lf 7896017195049270280216)) (node (node (lf 3959857203) (lf 9150639008433912496192) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930377) (lf 8781505939988143390732) (lf 136904298930377) (lf 136904298930377)) (lf 3227941) (lf 131952938975276))) (node (node (node (lf 1400971) (lf 131956697071716) (lf 1400971) (lf 1400971)) (node (lf 140200686117051) (lf 138001997414408) (lf 140200686117051) (lf 140200686117051)) (node (lf 1925227) (lf 936836688792305696) (lf 1925227) (lf 1925227)) (lf 3506553)) (node (node (lf 1253401) (lf 7896107282434980642868) (lf 1253401) (lf 1253401)) (node (lf 48933166964745) (lf 134703730999344) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007251) (lf 7969930297422576746566) (lf 2007251) (lf 2007251)) (lf 1080969473014235200)) (node (node (lf 10773132750418740527108) (lf 9150449853951027707962) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14430134467) (lf 118753161691144) (lf 14430134467) (lf 14430134467)) (lf 1153061709118554302) (lf 8633941001194523066392)) (node (node (lf 169328347856932) (lf 1144037464077221960) (lf 169328347856932) (lf 169328347856932)) (node (lf 141302345441441) (lf 765693303332306964) (lf 141302345441441) (lf 141302345441441)) (lf 3522871) (lf 102266795671606))) (node (node (node (lf 1302663) (lf 7379517379178834346028) (lf 1302663) (lf 1302663)) (node (lf 175926222913568) (lf 137998776008726) (lf 175926222913568) (lf 175926222913568)) (node (lf 16175177957) (lf 118753564753956) (lf 16175177957) (lf 16175177957)) (lf 963853892201398296)) (node (node (lf 14563877015) (lf 8855274924974350483510) (lf 14563877015) (lf 14563877015)) (node (lf 14698537163) (lf 1103496271203270726) (lf 14698537163) (lf 14698537163)) (lf 2023543) (lf 15034171531)) (node (node (lf 1417261) (lf 8634112156672061128762) (lf 1417261) (lf 1417261)) (node (lf 52232775720983) (lf 104459913379848) (lf 52232775720983) (lf 52232775720983)) (lf 3260675) (lf 1035947771264024600)) (node (node (lf 1499317) (lf 8634112172065223917654) (lf 1499317) (lf 1499317)) (node (lf 15504023779) (lf 972858889278455828) (lf 15504023779) (lf 15504023779)) (lf 3293511) (lf 125356808634426)))) (node (node (node (node (lf 1204363) (lf 126457259802696) (lf 1204363) (lf 1204363)) (node (lf 103916399583387) (lf 1144050659424714872) (lf 103916399583387) (lf 103916399583387)) (node (lf 61029808136231) (lf 7305631311597431685142) (lf 61029808136231) (lf 61029808136231)) (lf 3506533)) (node (node (lf 14161240211) (lf 1008923975818592300) (lf 14161240211) (lf 14161240211)) (node (lf 6778560517) (lf 134702925594660) (lf 6778560517) (lf 6778560517)) (node (lf 140203907735783) (lf 7969876238833885413418) (lf 140203907735783) (lf 140203907735783)) (lf 1785995)) (node (node (lf 12819095707) (lf 8486466144289054965814) (lf 12819095707) (lf 12819095707)) (node (lf 129756332327052) (lf 81370168852488) (lf 129756332327052) (lf 129756332327052)) (lf 2039929) (lf 131951596797976)) (node (node (lf 352295) (lf 1080983770222166080) (lf 352295) (lf 352295)) (node (lf 66526426882121) (lf 7969669056758351577100) (lf 66526426882121) (lf 66526426882121)) (lf 3490073) (lf 9372062965723380514840))) (node (node (node (lf 4630814725) (lf 15705260138) (lf 4630814725) (lf 4630814725)) (node (lf 1564735) (lf 9372063014101892137072) (lf 1564735) (lf 1564735)) (node (lf 16175128777) (lf 7674737329858134196246) (lf 16175128777) (lf 16175128777)) (lf 3482023)) (node (node (lf 1252047979033067543) (lf 8855256909476329340980) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 127008023044291) (lf 16442441766) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175194321) (lf 7674728344649111994430) (lf 16175194321) (lf 16175194321)) (lf 1026915282100977708)) (node (node (lf 8265006124671624741008) (lf 8855473083357955145782) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 16175079633) (lf 87967238717448) (lf 16175079633) (lf 16175079633)) (lf 2105533) (lf 7896026202248525037592)) (node (node (lf 3691405347) (lf 9372062987713613070400) (lf 3691405347) (lf 3691405347)) (node (lf 1008925627905540248) (lf 675621311187435540) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3457325) (lf 102266661453876))) (node (node (node (lf 17985282052) (lf 131956831289446) (lf 17985282052) (lf 17985282052)) (node (lf 140200551866551) (lf 137998104821772) (lf 140200551866551) (lf 140200551866551)) (node (lf 131407411962059) (lf 7305793446681575456800) (lf 131407411962059) (lf 131407411962059)) (lf 3416479)) (node (node (lf 18143619768329) (lf 123159933517876) (lf 18143619768329) (lf 18143619768329)) (node (lf 48933703852041) (lf 134704670638128) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023635) (lf 8781623067663315697738) (lf 2023635) (lf 2023635)) (lf 1035937874518523976)) (node (node (lf 1400875) (lf 8486403096093294919738) (lf 1400875) (lf 1400875)) (node (lf 981902380672499858) (lf 972870983906312200) (lf 981902380672499858) (lf 981902380672499858)) (lf 17249067233) (lf 7896107267041817853976)) (node (node (lf 12685058227) (lf 8855473093253559795784) (lf 12685058227) (lf 12685058227)) (node (lf 140752589619360) (lf 1071938082556903444) (lf 140752589619360) (lf 140752589619360)) (lf 3473723) (lf 14631223350))) (node (node (node (lf 10805715085) (lf 8633895976193365557292) (lf 10805715085) (lf 10805715085)) (node (lf 12953559201) (lf 1103496267982045206) (lf 12953559201) (lf 12953559201)) (node (lf 15906676909) (lf 1071961172301299750) (lf 15906676909) (lf 15906676909)) (lf 1035911486239457304)) (node (node (lf 972865490711134356) (lf 981890284097372214) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15772377291) (lf 76968364179464) (lf 15772377291) (lf 15772377291)) (lf 8121147447) (lf 1144039658738401380)) (node (node (lf 26941055082509) (lf 9372026955618059157562) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511405016791359471638) (lf 972885277557686280) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3514795) (lf 1053965468308422680)) (node (node (lf 1499289) (lf 9372062999808240975958) (lf 1499289) (lf 1499289)) (node (lf 15772475619) (lf 7674728321559367811092) (lf 15772475619) (lf 15772475619)) (lf 3244363) (lf 136351925076026)))) (node (node (node (node (lf 1597603) (lf 139651399532616) (lf 1597603) (lf 1597603)) (node (lf 9224227824150620029098) (lf 9150621013826612281444) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911075) (lf 891795194289356822) (lf 16040911075) (lf 16040911075)) (lf 3424615)) (node (node (lf 3556974613) (lf 1080983768879988780) (lf 3556974613) (lf 3556974613)) (node (lf 15369576645) (lf 16442064934) (lf 15369576645) (lf 15369576645)) (node (lf 140203773452495) (lf 1071961172301299760) (lf 140203773452495) (lf 140203773452495)) (lf 15436144742)) (node (node (lf 158333969637400) (lf 123159933534262) (lf 158333969637400) (lf 158333969637400)) (node (lf 13893198023) (lf 82466593488904) (lf 13893198023) (lf 13893198023)) (lf 25233924184) (lf 7084324427007554584600)) (node (node (lf 909351) (lf 8634103152771341254720) (lf 909351) (lf 909351)) (node (lf 5973286937) (lf 972854491231846412) (lf 5973286937) (lf 5973286937)) (lf 3277083) (lf 105564659515436))) (node (node (node (lf 107762072780933) (lf 15302656100) (lf 107762072780933) (lf 107762072780933)) (node (lf 4362592311) (lf 16441982984) (lf 4362592311) (lf 4362592311)) (node (lf 16175112393) (lf 972862187813339162) (lf 16175112393) (lf 16175112393)) (lf 3424627)) (node (node (lf 118209782161559) (lf 9371783757939645825076) (lf 118209782161559) (lf 118209782161559)) (node (lf 8486466157489772093574) (lf 134701583302698) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 974947) (lf 7969885257028256448574) (lf 974947) (lf 974947)) (lf 119858982346806)) (node (node (lf 2885984291) (lf 9150666024534118629430) (lf 2885984291) (lf 2885984291)) (node (lf 132506252353681) (lf 118753161674760) (lf 132506252353681) (lf 132506252353681)) (lf 1153058959936815292) (lf 9150404799263056248856)) (node (node (lf 12148170899) (lf 9150548940839411433544) (lf 12148170899) (lf 12148170899)) (node (lf 120410684874907) (lf 7969687075554907602964) (lf 120410684874907) (lf 120410684874907)) (lf 3391797) (lf 14631206964))) (node (node (node (lf 11610988677) (lf 136355146301546) (lf 11610988677) (lf 11610988677)) (node (lf 1144019871287689398) (lf 1103490769752735756) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 9224444023324234498218) (lf 7969885240535582031904) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3441023)) (node (node (lf 48930482233365) (lf 1144037462735044660) (lf 48930482233365) (lf 48930482233365)) (node (lf 13490512069) (lf 134706147213360) (lf 13490512069) (lf 13490512069)) (lf 2056371) (lf 1117002667811340360)) (node (node (lf 129204227498147) (lf 1026940574290968634) (lf 129204227498147) (lf 129204227498147)) (node (lf 679957) (lf 111055640854536) (lf 679957) (lf 679957)) (lf 17249018049) (lf 9371846792941266337816)) (node (node (lf 1499191) (lf 9150639012831959007304) (lf 1499191) (lf 1499191)) (node (lf 6913040483) (lf 936830091722539028) (lf 6913040483) (lf 6913040483)) (lf 3408193) (lf 128655075131446))) (node (node (node (lf 1204243) (lf 981886984891351084) (lf 1204243) (lf 1204243)) (node (lf 5033746499) (lf 137999044444186) (lf 5033746499) (lf 5033746499)) (node (lf 69826572574827) (lf 107758448312358) (lf 69826572574827) (lf 69826572574827)) (lf 11543830572)) (node (node (lf 120407194820755) (lf 8633941017687197483062) (lf 120407194820755) (lf 120407194820755)) (node (lf 15906513099) (lf 972854491231649800) (lf 15906513099) (lf 15906513099)) (lf 7986798679) (lf 94568200896536)) (node (node (lf 1351106279510409228) (lf 8486403099391829803072) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119311441649815) (lf 108857959956488) (lf 119311441649815) (lf 119311441649815)) (lf 3211529) (lf 8486529178191163850776)) (node (node (lf 2039989) (lf 131956429504624) (lf 2039989) (lf 2039989)) (node (lf 15772442787) (lf 7674737328758622568468) (lf 15772442787) (lf 15772442787)) (lf 3473749) (lf 14631305280))))) (node (node (node (node (node (lf 1138821) (lf 131954281152576) (lf 1138821) (lf 1138821)) (node (lf 1116998272919437464) (lf 1053968771272491110) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 195719848542244) (lf 909808494898135060) (lf 195719848542244) (lf 195719848542244)) (lf 3318163)) (node (node (lf 10403094675) (lf 9150449846254446313516) (lf 10403094675) (lf 10403094675)) (node (lf 13624729795) (lf 137999447097376) (lf 13624729795) (lf 13624729795)) (node (lf 69826438324327) (lf 1071965570347876390) (lf 69826438324327) (lf 69826438324327)) (lf 12483354682)) (node (node (lf 981886983952621706) (lf 8486403093894271664182) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 14027366541) (lf 81366410756104) (lf 14027366541) (lf 14027366541)) (lf 17114783975) (lf 109961363914776)) (node (node (lf 1062952877763674252) (lf 981902379396546624) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1108004270019068054) (lf 1071975465952673800) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3178765) (lf 8855473066865280729112))) (node (node (node (lf 2483101701) (lf 128657222615126) (lf 2483101701) (lf 2483101701)) (node (lf 12953559227) (lf 9372026978707803340900) (lf 12953559227) (lf 12953559227)) (node (lf 131407143526599) (lf 1071939182068547606) (lf 131407143526599) (lf 131407143526599)) (lf 3457387)) (node (node (lf 98966046916740) (lf 6863008549512073887796) (lf 98966046916740) (lf 98966046916740)) (node (lf 47833655337027) (lf 134703462531110) (lf 47833655337027) (lf 47833655337027)) (node (lf 1144045712696983758) (lf 936857579513495600) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 16644104312)) (node (node (lf 123705863905425) (lf 1026943872557416502) (lf 123705863905425) (lf 123705863905425)) (node (lf 22549495889) (lf 82469680496648) (lf 22549495889) (lf 22549495889)) (lf 2056411) (lf 8855211858086892765208)) (node (node (lf 1369155863667154988) (lf 9150620994035402981440) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 123709622509721) (lf 891789696731316236) (lf 123709622509721) (lf 123709622509721)) (lf 3326241) (lf 125355869110316))) (node (node (node (lf 145140366901257) (lf 17047486590) (lf 145140366901257) (lf 145140366901257)) (node (lf 8523341879) (lf 134703328296968) (lf 8523341879) (lf 8523341879)) (node (lf 1974473) (lf 972865486348124192) (lf 1974473) (lf 1974473)) (lf 3424633)) (node (node (lf 7896026202252887867526) (lf 8486367063997741006900) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 40136939708425) (lf 134703328297008) (lf 40136939708425) (lf 40136939708425)) (node (lf 1666396739890462770) (lf 7969885260326791331908) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1035930177937129530)) (node (node (lf 55528894275619) (lf 8412580091001303466042) (lf 55528894275619) (lf 55528894275619)) (node (lf 5839151171) (lf 108856349081608) (lf 5839151171) (lf 5839151171)) (lf 1153061709118619886) (lf 7896071238244798824472)) (node (node (lf 12550824083) (lf 1144034165542338632) (lf 12550824083) (lf 12550824083)) (node (lf 23488880726) (lf 7969714097152671875092) (lf 23488880726) (lf 23488880726)) (lf 3359031) (lf 131953475846196))) (node (node (node (lf 1695889) (lf 981883686356418604) (lf 1695889) (lf 1695889)) (node (lf 35738356162593) (lf 134700241043478) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906726117) (lf 936857579513495588) (lf 15906726117) (lf 15906726117)) (lf 774702708119928856)) (node (node (lf 119307280507029) (lf 8412553067204515938358) (lf 119307280507029) (lf 119307280507029)) (node (lf 972891882211819716) (lf 1103490773510832196) (lf 972891882211819716) (lf 972891882211819716)) (lf 2040053) (lf 1080981567373705302)) (node (node (lf 1053944578930204810) (lf 1144037463137697850) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1531272257321074708) (lf 891817184522125320) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 3162371) (lf 9150548914451132366872)) (node (node (lf 12819292311) (lf 123159933796438) (lf 12819292311) (lf 12819292311)) (node (lf 6913024067) (lf 891794094777827348) (lf 6913024067) (lf 6913024067)) (lf 3195205) (lf 109963645616186)))) (node (node (node (node (lf 1204359) (lf 14631370824) (lf 1204359) (lf 1204359)) (node (lf 1414164371814629402) (lf 1117021365079048298) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15906676933) (lf 8781623037976501747732) (lf 15906676933) (lf 15906676933)) (lf 3391845)) (node (node (lf 12013723795) (lf 8633977040986658373676) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 138000118136868) (lf 1613893) (lf 1613893)) (node (lf 132507192090855) (lf 118753564753958) (lf 132507192090855) (lf 132507192090855)) (lf 13422911560)) (node (node (lf 10805829783) (lf 981902378725457974) (lf 10805829783) (lf 10805829783)) (node (lf 114362766885004) (lf 891794094777597960) (lf 114362766885004) (lf 114362766885004)) (lf 16577781943) (lf 125354526933016)) (node (node (lf 401447) (lf 9371909865326282195008) (lf 401447) (lf 401447)) (node (lf 5973401673) (lf 6272568601973985820684) (lf 5973401673) (lf 5973401673)) (lf 3211543) (lf 9371999915328597213208))) (node (node (node (lf 4630618117) (lf 1835226) (lf 4630618117) (lf 4630618117)) (node (lf 12953559213) (lf 9372063008604333998182) (lf 12953559213) (lf 12953559213)) (node (lf 15504023753) (lf 972859988790083606) (lf 15504023753) (lf 15504023753)) (lf 3408241)) (node (node (lf 47832447000599) (lf 981884786404933684) (lf 47832447000599) (lf 47832447000599)) (node (lf 1468229558448218178) (lf 134704133701670) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 202317723713584) (lf 118753564753968) (lf 202317723713584) (lf 202317723713584)) (lf 900814492534374444)) (node (node (lf 1008894837821472912) (lf 8855464076158700388406) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 123709085573321) (lf 891800691847462920) (lf 123709085573321) (lf 123709085573321)) (lf 2056381) (lf 8486313005409049673752)) (node (node (lf 3557187619) (lf 9371999937318829768768) (lf 3557187619) (lf 3557187619)) (node (lf 123709622395033) (lf 7969885229540465754124) (lf 123709622395033) (lf 123709622395033)) (lf 3309861) (lf 136350985551916))) (node (node (node (lf 1663115) (lf 136354743648356) (lf 1663115) (lf 1663115)) (node (lf 140200686117047) (lf 134704133701640) (lf 140200686117047) (lf 140200686117047)) (node (lf 1630363545429098570) (lf 882793492458635296) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539321)) (node (node (lf 18143619768341) (lf 9371846808334429126708) (lf 18143619768341) (lf 18143619768341)) (node (lf 48933703852101) (lf 138002265882672) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007219) (lf 972886377472131142) (lf 2007219) (lf 2007219)) (lf 963880280480464968)) (node (node (lf 10773348923200854310916) (lf 9371810782835944980538) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430134419) (lf 6308544520) (lf 14430134419) (lf 14430134419)) (lf 1148555360443678910) (lf 8855301930079440338968)) (node (node (lf 169328347856916) (lf 9150611991234194735176) (lf 169328347856916) (lf 169328347856916)) (node (lf 141302345375905) (lf 81367081975828) (lf 141302345375905) (lf 141302345375905)) (lf 3359035) (lf 105565330604086))) (node (node (node (lf 1695879) (lf 7896026213243641315372) (lf 1695879) (lf 1695879)) (node (lf 12953575613) (lf 1130507970141470742) (lf 12953575613) (lf 12953575613)) (node (lf 1974509) (lf 1071975465952673828) (lf 1974509) (lf 1974509)) (lf 119856969080856)) (node (node (lf 10805780629) (lf 9150422830154240180278) (lf 10805780629) (lf 10805780629)) (node (lf 15772278987) (lf 1103500669249847366) (lf 15772278987) (lf 15772278987)) (lf 8523817079) (lf 136354475335800)) (node (node (lf 26941055131685) (lf 8855473085556978401338) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106488855) (lf 1071961172301299720) (lf 48934106488855) (lf 48934106488855)) (lf 3326211) (lf 1117012564556840984)) (node (node (lf 1581239) (lf 9371981935014948159574) (lf 1581239) (lf 1581239)) (node (lf 15772459235) (lf 1071938082557001748) (lf 15772459235) (lf 15772459235)) (lf 3457353) (lf 126456320278586)))) (node (node (node (node (lf 1597579) (lf 128656283091016) (lf 1597579) (lf 1597579)) (node (lf 105015911276715) (lf 1144040764222718054) (lf 105015911276715) (lf 105015911276715)) (node (lf 13208400242012121219142) (lf 7969714098252183502870) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539301)) (node (node (lf 7748434236364146507923) (lf 123159933452332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11953940559313576148996) (lf 134703462531108) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140203907735759) (lf 7969885246033140170794) (lf 140203907735759) (lf 140203907735759)) (lf 1835143)) (node (node (lf 12819095703) (lf 8855401025763917086774) (lf 12819095703) (lf 12819095703)) (node (lf 14027448523) (lf 1071938082556772360) (lf 14027448523) (lf 14027448523)) (lf 206716307161176) (lf 136349643374616)) (node (node (lf 516139) (lf 1117012567241195584) (lf 516139) (lf 516139)) (node (lf 48934106505241) (lf 7305631306099873546252) (lf 48934106505241) (lf 48934106505241)) (lf 3162395) (lf 98967589650476))) (node (node (node (lf 10000375941) (lf 16107913328) (lf 10000375941) (lf 10000375941)) (node (lf 35738356244535) (lf 134700240912392) (lf 35738356244535) (lf 35738356244535)) (node (lf 1974503) (lf 7969885235038023893014) (lf 1974503) (lf 1974503)) (lf 3539313)) (node (node (lf 1252047979033059346) (lf 9371765743541136310324) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 7896134315035445444742) (lf 16845094950) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175177937) (lf 7969876249829001691198) (lf 16175177937) (lf 16175177937)) (lf 1035922481355735084)) (node (node (lf 1008911880453030032) (lf 9150620988537844842550) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15101206673) (lf 93461307228168) (lf 15101206673) (lf 15101206673)) (lf 2007277) (lf 1008906382290108440)) (node (node (lf 3691405331) (lf 1008923977697640520) (lf 3691405331) (lf 3691405331)) (node (lf 1117015867454570648) (lf 7231799298206673846292) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3522861) (lf 105565196386356))) (node (node (node (lf 147337511018500) (lf 136354877866086) (lf 147337511018500) (lf 147337511018500)) (node (lf 140200551866527) (lf 134699569954828) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407411962027) (lf 7674728328156437577760) (lf 131407411962027) (lf 131407411962027)) (lf 3359103)) (node (node (lf 48930482233367) (lf 1035947773143072820) (lf 48930482233367) (lf 48930482233367)) (node (lf 12101460473106039095304) (lf 138003205521456) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2023603) (lf 972891875030270032) (lf 2023603) (lf 2023603)) (lf 1053952273028038728)) (node (node (lf 7181017131) (lf 8633977048683239768122) (lf 7181017131) (lf 7181017131)) (node (lf 5973368901) (lf 104457765781512) (lf 5973368901) (lf 5973368901)) (lf 17249067201) (lf 1008916277894905880)) (node (node (lf 12148170901) (lf 9150620998433449492552) (lf 12148170901) (lf 12148170901)) (node (lf 140752589553824) (lf 81367081992212) (lf 140752589553824) (lf 140752589553824)) (lf 3522875) (lf 15033876534))) (node (node (node (lf 14026940557) (lf 9371765739143089799212) (lf 14026940557) (lf 14026940557)) (node (lf 1153027620231151776) (lf 134700509478938) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1941677) (lf 891820483057057830) (lf 1941677) (lf 1941677)) (lf 1053925884748972056)) (node (node (lf 1269787) (lf 1008911881861595190) (lf 1269787) (lf 1269787)) (node (lf 129207314768067) (lf 76969035268104) (lf 129207314768067) (lf 129207314768067)) (lf 8523800679) (lf 1053968765702455398)) (node (node (lf 11068262641749675245580) (lf 9372062984415078187066) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 119311441748167) (lf 107758448312328) (lf 119311441748167) (lf 119311441748167)) (lf 3547567) (lf 1080987066072694808)) (node (node (lf 2039991) (lf 125359359737956) (lf 2039991) (lf 2039991)) (node (lf 15504007363) (lf 7969876226739257507860) (lf 15504007363) (lf 15504007363)) (lf 3342667) (lf 139650460008506)))) (node (node (node (node (lf 7158066364012550996100) (lf 14631485526) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9224227824150620029082) (lf 8855491123045232099428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007367) (lf 972859988789985302) (lf 15504007367) (lf 15504007367)) (lf 3457383)) (node (node (lf 810731505810817156) (lf 1117012565899018284) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 13490495621) (lf 16844718118) (lf 13490495621) (lf 13490495621)) (node (lf 1144046262788374758) (lf 891820483057057840) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 15704580202)) (node (node (lf 19327623192) (lf 1026940574022533174) (lf 19327623192) (lf 19327623192)) (node (lf 16040714443) (lf 882787994900283400) (lf 16040714443) (lf 16040714443)) (lf 2105593) (lf 7379472332187444281368)) (node (node (lf 909375) (lf 9150611986836148224064) (lf 909375) (lf 909375)) (node (lf 8120901657) (lf 891789696731234316) (lf 8120901657) (lf 8120901657)) (lf 3178785) (lf 109962706092076))) (node (node (node (lf 1237127) (lf 15436873830) (lf 1237127) (lf 1237127)) (node (lf 69823350956087) (lf 16844636168) (lf 69823350956087) (lf 69823350956087)) (node (lf 1974501) (lf 7969849208440028119066) (lf 1974501) (lf 1974501)) (lf 3473779)) (node (node (lf 100615985488019) (lf 7379562419573154644020) (lf 100615985488019) (lf 100615985488019)) (node (lf 8486466157489704943750) (lf 138000118186026) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 974899) (lf 7969930293024530235454) (lf 974899) (lf 974899)) (lf 119858982379574)) (node (node (lf 2886000675) (lf 9372026953419035902006) (lf 2886000675) (lf 2886000675)) (node (lf 8855446076609906933904) (lf 93461307244552) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2089087) (lf 9371765728147973521432)) (node (node (lf 12550856883) (lf 9371909869724328706120) (lf 12550856883) (lf 12550856883)) (node (lf 137453652033738) (lf 720657306790133780) (lf 137453652033738) (lf 137453652033738)) (lf 3424565) (lf 15033860148))) (node (node (node (lf 774698310208405636) (lf 139653681234026) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1144019871287689374) (lf 134700106825748) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 9224444023324234301610) (lf 8781623044573571514400) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473791)) (node (node (lf 48929945329673) (lf 8855473082258443518004) (lf 48929945329673) (lf 48929945329673)) (node (lf 14027399367) (lf 138004682096688) (lf 14027399367) (lf 14027399367)) (lf 1859795) (lf 1144024265575612488)) (node (node (lf 129205167038635) (lf 1080983769819512890) (lf 129205167038635) (lf 129205167038635)) (node (lf 729157) (lf 114354578391048) (lf 729157) (lf 729157)) (lf 17248952545) (lf 1008923974476415000)) (node (node (lf 30239992635415) (lf 9371999941716876279880) (lf 30239992635415) (lf 30239992635415)) (node (lf 7181475939) (lf 972858889278373908) (lf 7181475939) (lf 7181475939)) (lf 3440961) (lf 131953610063926))) (node (node (node (lf 1543675923) (lf 9371783753541599313964) (lf 1543675923) (lf 1543675923)) (node (lf 13356277955) (lf 1130507970409906202) (lf 13356277955) (lf 13356277955)) (node (lf 7584211051) (lf 1071964470836232230) (lf 7584211051) (lf 7584211051)) (lf 11543863340)) (node (node (lf 120409073901723) (lf 8855301946572114755638) (lf 120409073901723) (lf 120409073901723)) (node (lf 14027415693) (lf 76972122275848) (lf 14027415693) (lf 14027415693)) (lf 7986798647) (lf 98966247473176)) (node (node (lf 103915460059277) (lf 8633977051981774651456) (lf 103915460059277) (lf 103915460059277)) (node (lf 135804250415255) (lf 1071965570347876360) (lf 135804250415255) (lf 135804250415255)) (lf 3227913) (lf 8634103130781108699160)) (node (node (lf 1581209) (lf 136354476015736) (lf 1581209) (lf 1581209)) (node (lf 8634112179769926238370) (lf 7969885233938512265236) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490133) (lf 15033958464))))) (node (node (node (node (node (lf 1204357) (lf 136352327729216) (lf 1204357) (lf 1204357)) (node (lf 1531963) (lf 1080990369036763238) (lf 1531963) (lf 1531963)) (node (lf 1603336999258325028) (lf 7969930269934786052116) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342687)) (node (node (lf 12013707411) (lf 9371810775139363586092) (lf 12013707411) (lf 12013707411)) (node (lf 14161600707) (lf 1130507970812559392) (lf 14161600707) (lf 14161600707)) (node (lf 7449960551) (lf 1071967769371164710) (lf 7449960551) (lf 7449960551)) (lf 12886007872)) (node (node (lf 981886983751221386) (lf 8855337975369133785142) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15906513037) (lf 765693303332175880) (lf 15906513037) (lf 15906513037)) (lf 17114783959) (lf 117657945423896)) (node (node (lf 1062952877763674252) (lf 8634040102376557953088) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1108004270018969750) (lf 666609713215078412) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3195149) (lf 9371981900930087698456))) (node (node (node (lf 4630585349) (lf 131955757547606) (lf 4630585349) (lf 4630585349)) (node (lf 12685107381) (lf 9372063007504822370404) (lf 12685107381) (lf 12685107381)) (node (lf 135805726941383) (lf 765694403246637078) (lf 135805726941383) (lf 135805726941383)) (lf 3539307)) (node (node (lf 98966248267908) (lf 7084369478396991160372) (lf 98966248267908) (lf 98966248267908)) (node (lf 56630687899719) (lf 138001997414438) (lf 56630687899719) (lf 56630687899719)) (node (lf 1974385) (lf 972886377069330480) (lf 1974385) (lf 1974385)) (lf 16644137080)) (node (node (lf 123708011454617) (lf 1144037462869262390) (lf 123708011454617) (lf 123708011454617)) (node (lf 184725470322760) (lf 87963480621064) (lf 184725470322760) (lf 184725470322760)) (lf 2056379) (lf 9150359763266782461976)) (node (node (lf 1466419) (lf 9371981922920320254016) (lf 1466419) (lf 1466419)) (node (lf 119311441666201) (lf 972854491231944716) (lf 119311441666201) (lf 119311441666201)) (lf 3178789) (lf 126455380754476))) (node (node (node (lf 1155211) (lf 126459138850916) (lf 1155211) (lf 1155211)) (node (lf 106115691405495) (lf 138001863180296) (lf 106115691405495) (lf 106115691405495)) (node (lf 2040009) (lf 882793492458553376) (lf 2040009) (lf 2040009)) (lf 3449251)) (node (node (lf 7896026205551489900678) (lf 8855301945472603127860) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 48933703852103) (lf 134703462531120) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023669) (lf 891820484667686980) (lf 2023669) (lf 2023669)) (lf 963875882433953856)) (node (node (lf 55528894341157) (lf 8486367067296275890234) (lf 55528894341157) (lf 55528894341157)) (node (lf 5839151123) (lf 111055640772616) (lf 5839151123) (lf 5839151123)) (lf 9445881521099734106302) (lf 1008911879848329240)) (node (node (lf 1482805) (lf 1080987069293920328) (lf 1482805) (lf 1482805)) (node (lf 141302345441489) (lf 720657310548230164) (lf 141302345441489) (lf 141302345441489)) (lf 3408183) (lf 136351522422836))) (node (node (node (lf 1302667) (lf 6863008545114027376684) (lf 1302667) (lf 1302667)) (node (lf 175926223028272) (lf 137998775926806) (lf 175926223028272) (lf 175926223028272)) (node (lf 1941739) (lf 972886377069330468) (lf 1941739) (lf 1941739)) (lf 864774700399067160)) (node (node (lf 10805780631) (lf 8486340043499488362550) (lf 10805780631) (lf 10805780631)) (node (lf 1663051) (lf 1103496271069052996) (lf 1663051) (lf 1663051)) (lf 2007269) (lf 1117010364392734806)) (node (node (lf 8633913990596238000266) (lf 8634103149472806371386) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1761367) (lf 936853181466918920) (lf 1761367) (lf 1761367)) (lf 3195139) (lf 9371909843336049639448)) (node (node (lf 16577388695) (lf 1053965472469172310) (lf 16577388695) (lf 16577388695)) (node (lf 7181459523) (lf 909808493555744788) (lf 7181459523) (lf 7181459523)) (lf 3162439) (lf 14631256122)))) (node (node (node (node (lf 1335431) (lf 15034024008) (lf 1335431) (lf 1335431)) (node (lf 1414162721943142426) (lf 1117024663613931632) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1099008066820260036) (lf 720658406301761558) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424613)) (node (node (lf 14161207443) (lf 8855337969871575646252) (lf 14161207443) (lf 14161207443)) (node (lf 4899512387) (lf 16442064932) (lf 4899512387) (lf 4899512387)) (node (lf 140203907735787) (lf 1071975465952673830) (lf 140203907735787) (lf 140203907735787)) (lf 14362402902)) (node (node (lf 12819112095) (lf 1008923976489680950) (lf 12819112095) (lf 12819112095)) (node (lf 129756332376204) (lf 936830091722391560) (lf 129756332376204) (lf 129756332376204)) (lf 16577650871) (lf 126454038577176)) (node (node (lf 516145) (lf 123159933616192) (lf 516145) (lf 516145)) (node (lf 8120901719) (lf 675616913140924428) (lf 8120901719) (lf 8120901719)) (lf 3227927) (lf 9150666008041444212760))) (node (node (node (lf 2483200005) (lf 15302606948) (lf 2483200005) (lf 2483200005)) (node (lf 12685058221) (lf 9150666053121420951658) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 7969849206241004863510) (lf 1892581) (lf 1892581)) (lf 3441009)) (node (node (lf 1252030384833749010) (lf 1008906384169156660) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1468229559387742274) (lf 138002668584998) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 202317723467824) (lf 1071975465952673840) (lf 202317723467824) (lf 202317723467824)) (lf 963864887317676076)) (node (node (lf 1008911880453079192) (lf 9150611981338590085174) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15101206729) (lf 936836688792256520) (lf 15101206729) (lf 15101206729)) (lf 2105589) (lf 6863008534118911098904)) (node (node (lf 3557187603) (lf 9150666030031676768320) (lf 3557187603) (lf 3557187603)) (node (lf 136904298930329) (lf 5903633724897170210836) (lf 136904298930329) (lf 136904298930329)) (lf 3375405) (lf 139649520484396))) (node (node (node (lf 1155085) (lf 139653278580836) (lf 1155085) (lf 1155085)) (node (lf 140200686117023) (lf 134704670638088) (lf 140200686117023) (lf 140200686117023)) (node (lf 1630363545429098538) (lf 936836688792387616) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3187075)) (node (node (lf 13745439023113) (lf 8412679166894570913844) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535120437257) (lf 134704133701680) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056439) (lf 8781623065464292442182) (lf 2056439) (lf 2056439)) (lf 123158725189704)) (node (node (lf 3691307043) (lf 7896107285733515526202) (lf 3691307043) (lf 3691307043)) (node (lf 14698569923) (lf 130849265991688) (lf 14698569923) (lf 14698569923)) (lf 17249067257) (lf 9150449835259330035736)) (node (node (lf 1387137825643986964) (lf 9371972920119112007752) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 140752589619408) (lf 972858889278357524) (lf 140752589619408) (lf 140752589619408)) (lf 3391803) (lf 109963377180726))) (node (node (node (lf 1695903) (lf 981884785868062764) (lf 1695903) (lf 1695903)) (node (lf 106115691421857) (lf 1103489670912180246) (lf 106115691421857) (lf 106115691421857)) (node (lf 16175177901) (lf 118753161773094) (lf 16175177901) (lf 16175177901)) (lf 123155503964184)) (node (node (lf 14563877013) (lf 7379562420672666271798) (lf 14563877013) (lf 14563877013)) (node (lf 14698504387) (lf 1103500669920936016) (lf 14698504387) (lf 14698504387)) (lf 8121147495) (lf 1035953267681312868)) (node (node (lf 26941055131661) (lf 9371981919621785370682) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641372183) (lf 891820483057057800) (lf 52232641372183) (lf 52232641372183)) (lf 3449251) (lf 1144034162321113112)) (node (node (lf 12953510041) (lf 8855491115348650704982) (lf 12953510041) (lf 12953510041)) (node (lf 15369789635) (lf 7969849205141493235732) (lf 15369789635) (lf 15369789635)) (lf 3490121) (lf 128655343566906)))) (node (node (node (node (lf 1335443) (lf 131954818023496) (lf 1335443) (lf 1335443)) (node (lf 105015911276699) (lf 1144050659827368056) (lf 105015911276699) (lf 105015911276699)) (node (lf 13208400242012121219110) (lf 765694402843934742) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359079)) (node (node (lf 1220629) (lf 1026940573351444524) (lf 1220629) (lf 1220629)) (node (lf 13490495683) (lf 134704670638116) (lf 13490495683) (lf 13490495683)) (node (lf 140203773485287) (lf 891817184522125360) (lf 140203773485287) (lf 140203773485287)) (lf 1835147)) (node (node (lf 855771900802187414) (lf 9150548930943806783542) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14027448519) (lf 720658405899026440) (lf 14027448519) (lf 14027448519)) (lf 25233924214) (lf 139648178307096)) (node (node (lf 909355) (lf 1144034165005467712) (lf 909355) (lf 909355)) (node (lf 66526426882073) (lf 7969714092754625363980) (lf 66526426882073) (lf 66526426882073)) (lf 3195163) (lf 100067101294636))) (node (node (node (lf 13221601413) (lf 16644784248) (lf 13221601413) (lf 13221601413)) (node (lf 4362592315) (lf 137999446966280) (lf 4362592315) (lf 4362592315)) (node (lf 2040039) (lf 8781541974282720559126) (lf 2040039) (lf 2040039)) (lf 3359091)) (node (node (lf 100615582834835) (lf 7084387492795500675124) (lf 100615582834835) (lf 100615582834835)) (node (lf 8486430125394151096454) (lf 134706147213350) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17248952529) (lf 8781532989073698357310) (lf 17248952529) (lf 17248952529)) (lf 900819990092513334)) (node (node (lf 1335331) (lf 9371981917422762115126) (lf 1335331) (lf 1335331)) (node (lf 16174948497) (lf 3221520392) (lf 16174948497) (lf 16174948497)) (lf 2007229) (lf 8412535036313332006936)) (node (node (lf 12550840499) (lf 8634040106774604464200) (lf 12550840499) (lf 12550840499)) (node (lf 1117012018962432152) (lf 7969669061156398088212) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3244337) (lf 109963242962996))) (node (node (node (lf 9731940485) (lf 139653412798566) (lf 9731940485) (lf 9731940485)) (node (lf 140200551833759) (lf 1130496974353940492) (lf 140200551833759) (lf 140200551833759)) (node (lf 131407411765419) (lf 882793494203629600) (lf 131407411765419) (lf 131407411765419)) (lf 3383707)) (node (node (lf 48929945346057) (lf 1117012566435889204) (lf 48929945346057) (lf 48929945346057)) (node (lf 12101460473106039078920) (lf 16442441776) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2056419) (lf 8781623070961850581072) (lf 2056419) (lf 2056419)) (lf 1080973870792310856)) (node (node (lf 58827831877675) (lf 9150485882748046737466) (lf 58827831877675) (lf 58827831877675)) (node (lf 5973368853) (lf 107756703318024) (lf 5973368853) (lf 5973368853)) (lf 17249018097) (lf 8633977029991542095896)) (node (node (lf 12685058197) (lf 9371981927318366765128) (lf 12685058197) (lf 12685058197)) (node (lf 1153045214162190496) (lf 882786895388786708) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3350935) (lf 125356540198966))) (node (node (node (lf 14027071633) (lf 7084387488397454164012) (lf 14027071633) (lf 14027071633)) (node (lf 4765294659) (lf 137999044362266) (lf 4765294659) (lf 4765294659)) (node (lf 1957999) (lf 936856480001851430) (lf 1957999) (lf 1957999)) (lf 1080947482513244184)) (node (node (lf 18924920850) (lf 8412580088802280210486) (lf 18924920850) (lf 18924920850)) (node (lf 8634058124478159274122) (lf 882782497342062600) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8523800663) (lf 1080990363466727526)) (node (node (lf 1351106279510458404) (lf 7896107289032050409536) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311441748119) (lf 936857579513495560) (lf 119311441748119) (lf 119311441748119)) (lf 3383707) (lf 1117015863091724312)) (node (node (lf 1581237) (lf 126458871365734) (lf 1581237) (lf 1581237)) (node (lf 15504007331) (lf 882786897133862932) (lf 15504007331) (lf 15504007331)) (lf 3342673) (lf 109964048269376)))) (node (node (node (node (lf 1089541) (lf 15034138710) (lf 1089541) (lf 1089541)) (node (lf 9224227824150619963546) (lf 9150639028225121796196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577847527) (lf 891795194289373206) (lf 16577847527) (lf 16577847527)) (lf 3359083)) (node (node (lf 83572884127876) (lf 8634103141776224976940) (lf 83572884127876) (lf 83572884127876)) (node (lf 15369543813) (lf 134702925594662) (lf 15369543813) (lf 15369543813)) (node (lf 1080995317913796814) (lf 936856480001851440) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 15704612970)) (node (node (lf 158333969637400) (lf 1080983769551077430) (lf 158333969637400) (lf 158333969637400)) (node (lf 16040714439) (lf 891795194289242120) (lf 16040714439) (lf 16040714439)) (lf 2040025) (lf 7895981166252251250712)) (node (node (lf 4362477613) (lf 9371972915721065496640) (lf 4362477613) (lf 4362477613)) (node (lf 66526426767385) (lf 909804095509151756) (lf 66526426767385) (lf 66526426767385)) (lf 3211553) (lf 117659287601196))) (node (node (node (lf 1630343) (lf 15705309290) (lf 1630343) (lf 1630343)) (node (lf 8523358271) (lf 16442064904) (lf 8523358271) (lf 8523358271)) (node (lf 2040037) (lf 7969885237237047148570) (lf 2040037) (lf 2040037)) (lf 3252619)) (node (node (lf 118209782210711) (lf 981890283963154484) (lf 118209782210711) (lf 118209782210711)) (node (lf 1646665) (lf 1130507971483648042) (lf 1646665) (lf 1646665)) (node (lf 811091) (lf 8781587032269226901566) (lf 811091) (lf 811091)) (lf 1080963975187660854)) (node (node (lf 12013887651) (lf 9372062982216054931510) (lf 12013887651) (lf 12013887651)) (node (lf 1728595) (lf 3221536776) (lf 1728595) (lf 1728595)) (lf 1720444884563640414) (lf 7084387477402337886232)) (node (node (lf 12282388643) (lf 123159933681736) (lf 12282388643) (lf 12282388643)) (node (lf 137453652033690) (lf 720657307461222420) (lf 137453652033690) (lf 137453652033690)) (lf 3473717) (lf 125356405981236))) (node (node (node (lf 1187979) (lf 136355548954736) (lf 1187979) (lf 1187979)) (node (lf 1144019871287656606) (lf 134700106907668) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 9224435015574619766954) (lf 108856349081636) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3539327)) (node (node (lf 48930482233353) (lf 9372026952319524274228) (lf 48930482233353) (lf 48930482233353)) (node (lf 14564270279) (lf 1103489673596534846) (lf 14564270279) (lf 14564270279)) (lf 1859763) (lf 123159664713814)) (node (node (lf 129205167022243) (lf 1117012566838542394) (lf 129205167022243) (lf 129205167022243)) (node (lf 729109) (lf 118753161773064) (lf 729109) (lf 729109)) (lf 17248952513) (lf 8412679151501408124952)) (node (node (lf 34638307581975) (lf 9150666034429723279432) (lf 34638307581975) (lf 34638307581975)) (node (lf 6778806339) (lf 1071938082556919828) (lf 6778806339) (lf 6778806339)) (lf 3473729) (lf 136351656640566))) (node (node (node (lf 1812111379) (lf 7379562415175108132908) (lf 1812111379) (lf 1812111379)) (node (lf 13624713411) (lf 134700912132128) (lf 13624713411) (lf 13624713411)) (node (lf 69826572574823) (lf 936857579513495590) (lf 69826572574823) (lf 69826572574823)) (lf 12080701492)) (node (node (lf 120409073868947) (lf 9150449851752004452406) (lf 120409073868947) (lf 120409073868947)) (node (lf 15906463941) (lf 675621309442588680) (lf 15906463941) (lf 15906463941)) (lf 7986667575) (lf 100065759117336)) (node (node (lf 103365704237196) (lf 8855337980866691924032) (lf 103365704237196) (lf 103365704237196)) (node (lf 118211661586583) (lf 972891874627551240) (lf 118211661586583) (lf 118211661586583)) (lf 3260681) (lf 9150611964845915668504)) (node (node (lf 2040001) (lf 1035953273251348580) (lf 2040001) (lf 2040001)) (node (lf 1876069) (lf 891794096388620308) (lf 1876069) (lf 1876069)) (lf 3539285) (lf 125357211287616))))))
set_option maxRecDepth 524288 in
private def p24285 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a061428cf694a303945284a4b81ca292a523c0e5148d28f60728a3c946f039451b4a7b860e14ea536c5530a7515f62be863f0b420472535c4710a75046e08d804094c30fe400e45b38b7e18cc2d94a4184ca047a508c22f140f11d40c04a058ac208b467445f588ea0c2a15ec03f057917a624785510a95179e2eb85f48b2b193c2ca45d986320c3a2dbc07d019a02ba2cbc27d0541162e0728a4089b30eb41eb41098f9608f43f140e5821234bc07285d889af34f42bc41a58b2e17a20b2c12b07a503966a0816501ca35840c68aae82cb35040728d6115a103966a080e502ca06940c6858b154d069618f818d154d0596564831f0b150396191852509ae133c29085290a56148c15180e509722ae421481a502ca2a742098d4914090696254816481cb039416485250a42148c23b8943046612842528433086227142e589c281cb03946a041658a4a14842918a111416121450340e581ca2ad40c68ad881cb03940a98d5903262a72072c527021214844a1825d04c60c7403482c90a4629b40b48165002e04dc0b580e5031a2aac5458025008615e42be864f0c7e179c2db84d9034a10446b440e580da04245668a9104f6009402185790c9e179c2b282ab00020d9c1b7836900fe29ac56a8a6101ca030a536cd331579250e4a18a8c94cf011c026830e8be319442f849978a4a148c17bc04d05ed250e0c781991539162e29085231ab90156010805489b711e442b44d984f60ab616482ac80eb148c293804b02d2003c296852b0a46149c025816500e201d40c441098212045426c819914d9136608481150b150426084819594ce0634535410989b6133c0548943132e065411981e9046602a4084811703be149426c81231235265e4cb8195928606545364a77879233d231cc6530c721312536c18d158506564a181951a7606345424997928602a426d84cf0466077c0f48d7a928706545408d3b0b172a840c78a9c89b31494290852711e6265c1208942832b06542c5806f0a42148c6a084a509422ad408c80a9099e14a426c8d61084210cc55783d5154e0e241b782c91369162e2c5818d1521162e069811b14c50656290852704c606540ed825b023202a40848116832b034c084819514ee35dc2c5864f0af22a2c531c0250081065606981951aee162c327857901a601040c6802515210656084818d14f5042603385250a46149c08481951aae2a620cac1090226065455041098212044c5368199157e044c08580670a4a149c5318a8701a601042bc864f0b1635e26bdc5250a42149c491823911c535e6057807b020d2afe55f8113021229b60cc8a6c957f044c03385250a46149c0ef8193157e355e0b48017020d16662c785988237355c08d4d77810202ba6bac23904cd173e32985ce9ae719142ee4d718f8635be04d87108ae715cc2fe46458c8e19122fcc6530bf135b60d581cc951b2b0c0c68aa094fb026c0e645d9951a29ec0c78a7c8b9b099c2ec85cc9ad70ccc25c4d69894e12726b3c1ab039535962768516821304440844a6380921494293802314c602140834d63836209041064d618a42148c18c84b30941357e2e686570c82145a6aec4210949356e18c80709ab3062c699c18d153118c603180670c610986290852704c12a365468d4084c309840f7825c951b14842918d3300de129421a84a094af00f408a81e50181294e5468a5314ad2a360b9816f1519355e2d08d558c7e15f26a0cab9032235026a9c6570b99354613f83129a9f05cc02a4d259a4a145a529c16d14a5353601180409a4f349c28b45878ca2161a69bc4c51a6e182a6a5c04700ea01726a4c47b1411351e3d387c1028e211a6a2c47b10ad350e138812a855f09ec1b782ae9a832ae40cd8a9c9a67149c2908d3304b9042602481089a7f0c54038458f8c7e163a56ec64f0b15166e314859a95732b740c68ab88b2f19442cb4d3d8c9e179a69dc5270a42043c138825c8b3b167408e4d398b16193c2bc4ce799ce190469bc6570c6d34d602581649a6707b41304d318cb2188632986208213149c29281089a5f149c292810580920412084c08b021118c601a805c8ae315c4318457789da15dc2a04d1d86460c2a672c0490211172e2768ce48aeb15d42e546559a3a17322b9c5730c9515de2bb86549a5b13bc28a4d139a261732695c1ab1a531464693c1cd1a4b190c2ddc6530b7515be322856f0bba099a2bbc5770c821462691c4ed0a3117662bb85d89a4309a40f185d90b8b195c2e24d1f8caa347632b85b89a3706a40e64d19815a078a31dc63b0989345e19b84b89a2b148428085468b2715cc2c94d138cae1902300c6570c0116f632385bc9a23005c00c83fc9a1f05040b14d0d88ce0bcc1854d0b8caa195c3154d0989f208f40f04d0784960872682c04d06360a1417b42218a4e08a41104d038a4e0882680c5210aaa33fe116853a99fb0194037812c99f700fc18d8cf9856e107421184e28707142c1c1803f06360ada67bc03f06360ad267ac51f01e20ee21a9c08906a533ce26884dd070904d6030806b026104be09a8063025d0e1e1c384d3070533c61e6853a99df145c2028ced8c861836329860c99d713642658ce988ea14ea673c3dd0989339628b85410c82338e32b865499c313c41cb851899bf024c0814cdd89e6146266dc1a3095d33660d882350415) (q (ReplayFast.packedGroup 6 0xefc1de80f505ce0834708844c8d7f1afc48a8e0f13111afe66f863b0d92383c12789330d821afc24d89a980e21b2e094833507a91b2666f863b08ee1b244d186cb11fa126c24b825704a601c44d48949089a113c173815711060cd402c8475061d39763df809b0e19396e2ae833307ad396604d867e9caf190c30684029cab149c112853a9ca7124c728c5050a8917fe28784e28bf7158467f41cf8522073c1b284bf0986101c71381cc839f17ec2ff86110b86073a727c2911c9b0f742014e0f8a1209347074e4b86920ef46da83889bbb043c6ee4e4985e60c42723c47907c6113255cc04d00962ae2722c5e30c5d390e1ee84051b5f36bc30a4e418466151a71fc4b3067938f625a833c9c77338c2a04e2b809a012c5578047002a00142338e2a9c73387c3494e3788ee152a566c463159938d6235853a9c67117c2308463094538c623b85409c5f190c2dd8d6c9c5b0e7404d8d289c4311b47104e2b86220c3c19782a09c531014713c6110b7d389632185169c2b08b4023804b1c29388e12085ca9c4301340238333061d387e02680490781346627f8d189c3b170c2ff441b8836138a70dc22f030d38661168e17808e012c0c24e1588de0612709c157041e113c708c61d0ba52b36026804b159903261ee84048027019c00980c91c0e1a4a706c4f31c19383e2aa85489c17382c0f14e0d83c61464705c5750c9908ae274822a9c130cf41874e07809a01247034d2189e606c411a8d209c0f0d241e14e059a7202ba701c13f0282138a700c1390ac937fe09c814a9bfb13d42a04dfb821e01c217fc2ff0a7537e618f82ba9bef10246facced0a2d379e01e8de69be70f742034df19bba01c40248d029bdf35f42274ded895a37ae2b886489bd3362c66e45e7819e037461640018bce00026f3c03f070d379618f85449bc706340c88bde85130a242a28425056d378604080f89bbf18fc0584ddd809601c26edc46708b537662b3857a9baf176c1344dd5808201562bd858700a9374e2a985449ba314342714dcf845a11d46e6c0590309372e238840e9b93044404580c89b6b0c6c6da4dc78226086412c4dc5889e370e1198dc182a6086a2eec5bd0bb932460ab847b192136fe1ed84049b7b18143054dbb8ab614ea053c349077d02860538007014136e623d85408aaf13942ab8abe9b6f118c29d4db5850a0ada6d9c5570a75073e0e78db18982101a6d7c5c3039536b614884029b570bcc6a44da9836e340a6d3c28d1a19369628783889b47157429d4da1835208f40f1422b845614ea2d7c6070b5d367e1978d0c9b3b0bcc1e14d9b82ba08826ccc3ed08b1365e17983bc9b2b139c5354d938abe14ea6c8c3f107de00726c7c4d307793636114853a9b1735cc1344d8982320f526c3c2110a75361611982689b07057422d4d8182ba086a6bfc1ab041d35f632286229af7191428c445187ba11426bcc31d093d3546023807300e116de29c830a8b0b354417b4051805201442db8add0b0935a61f98458993b358465382d11939358616282cb19413576088808b0201356e23a83109ab302440db81008237099408d4d5783be02ba6a4c349077934ce0858100955f119455740938202041404983bc9a5f15e40214d0f804a010a530c3fb14c1109e212842709c5341e2848544850f0a2414384e299f70c5c15b4cf986d602c267bc4950a8933a601e811500e1337e2838ad98aa61522193c5f7064d2b56233845e8b3b2b742ce4ad188c62b36247845c959300840204ac38a3e0ee2124c24900e12afe236853a957b128c2508ab987e6117a155c277055512462488070956b045401e8d5a8b3f047402985870b3d0a0614082a0955f0fb422f4aab88c6117a553c1ab04152a8618b82b4953b072c2dd85db04cd2a6625b84b50a752a4628f83b695170c7c13e82b68caf043c6a1465389d213941024183822a020c060417f830614e40bf465184fa0b6c150464f88ce14ea323cd55008118fe69c804085071784134428185060a04271463d82d6017231dc5530c6f141c2a246338b0e353a314c58700a5189601f8cf887070e0c1c2461f850a33ea30dc5271a0d17a629085e88c1f191c31d46098c8e186a301c6470c05172632385c88bc7191c30745b18ca616c22b4c63f0ad116ae31f85aa8acb193c2b245e18bc617822eac5e30ba9170e2f185c28b6b178c2da45fd8c1217f22f7c6090bdd187631986248c2f18cc30e45ed8c6617b2308c6330c2115b632b856c8c0f195c30f46058cae185a2ebc5d70c0d17de2eb85f68b5b18142d645a38c52168a2b3c6510acd179632885e48b5319442d444c58c7a13122b6c637098900062b680008ad715ac00045698ad200022b3c567000115962b28000950f012c68741d989d2076222dc52308b505a6025816882c3012c0b041638096058a0b3c04b02cd1536290854c8a9714842a545478a42151a10ec5270439151629085448a9314842a443bf8a4a0efa22fc52308bd0f0629283c0877b14941de42b7807e0ada060c03d0181031e01e80c6819300f4064405d808e0172062c03d0189030e01e80c2881f139c207445d8a461172230c52308c1116629184588447149c111421f8a4e087a10dc52704352a160248cde82070124081410180920402083c049020d0f0e29283c2857300fc15c42bb807e0aea15ac03f0569) (ReplayFast.packedGroup 6 0x1b9601e8c051769028e077838b001a000c05183b703aa17cc2858365067e138a319c51f057e372c22440b380ea3014742807503e209943728af90166135c1828af689af2e1c0c68b8881672c7c1b78af705f20f243198bd5177e2f3426b80d314c60544059463380422cd4069818d00822f24319857a966b06345de44d7977e2f9c5e680d3055e135c5314b1f807a2ecc01e818d17612be637282bf1cf22bde5f4818d17b51b9613282c91d091b1e60280748d5f055c66c466f88fe10522b9c5730a3517ce01f803d09ba13441c4439588fe08f46fe426580ea301401f8bd9031a2f9203ac1f100ea2fec132839516be14760c68b4a872b14746f383690729147601f8de7007a2de458f836b072b1b7c1e783d10a3a03b4373839f0cd509966f3803f007a09941ca82d31866035c1b5866b01da0f4436f4395807e2f1c0c68ca684cb0b2c164866e80eb07c415f803d04ca03941ca86c7058a0b2c3578075013b0634616407583e21b1c15f826501ca0e5416282cb0d5e01d40c68bea80eb0dbc15f82cb058a17cc0728de7013a2a6437280750dd306346b046af8be6379c01e8bdd184631e404e836f0d5d1b1e0f88265072a03946f382bf007e00f43638c8117b2307c55282d106d6027463a86af95321aba363c03f007a1b1c0c68c288d8f07c4132839501ca379c15f803f031a2f9464e8ca7158e0274181836b0a7612dc357c0750dc912ce0b78c94872b0afc69c8de7072a32bc0c68191191d0e5615f83950dbe0e4c10186ec84cb07c46f3826509661abc1b486de8d5f00fc01e8c8289670afc5a58d3903362e12132ce8503e2379c01f803d001e02742598b5f16f22c8c1b7826508ea119c18386af02c62cd457d42659bce293c5288b4b0a7632a4678851d0aa61b1c59886e70dd209940cd8576896707c42598e84948f34ec4a144b3813a291c2ae84b307a603b462a8d411531291e04e8de7007e00f40078a47149629245ac8b1f06d62bdc29d847508ce0c1c3578163166a2be257bc06b007e14742b08553079a1b9c3638b2d073e0994655866a948f0afc04e8de706d20b0c372807518ce2d5c523851d14a70e643734a47948e379c007853b08ea119c18386af02c62cd457b4075864601b4035820106060c140c486af1cfe14ec03a8a530b1539fe28e85610aa61b9c36386e919b637ac6b2409d8a6602741e94dd59bce01b4030803d19520cf41ca8a9904e603ca654c5610a7609cc1e94bfb807e32a46ea8bfd05a62fea6eac2cb1aab0b246034ca9807e39fc5864c83963e0dac36f4c5f95da0b445724c0b95d60b3c57245f384022ba20f8cc0b0be607c25cec03f18be2e7401281731ba917ce01f85f319520b2c65645f38be60b2c0c68c8c8be700fc0c68c8283e3302c34a81f10be532ae5b281f304bd0276076800d0006027263fc2c316b1319e01f8a4f14920b0c5224b3d831a062c59e4c6589e62e066928d1a96c3075c5b04b3582de05cc59a4b7b8dca1b1c0d186ae96c3003400180a48403004400184e7054107c601f8b8316f6379c10082c705862e045ba81f10a6214cc2b0855d0d8e1b945b083050346062435741f1970608046f38b4d00d601841e980ed0cd60e7c37381f1025502760eb809c98ab003400184e90145302e60285f29813314c1648c54980b003400180ef013d2ffe00680030196027a5fbc64317a316ec68d4bc7807e32046558c7e9627319c1698c648be700fc5ff8b1305920afc2f98e79181117ce58982c505960b242f94bb9885e0a822f9c03d181630245dc8bf707922f1c17c8c0504f60ba42f98d5514c62f42742cb05031a2c22741c5151d0315b43204e7f96220b1c5874de39a72378c58445ef8a360b5c2f7864a995f31bc0cd8cae9cfb157c72a4e7b8b760742738c06b00c239c273ccd391cf2378c5ea4e79833606345f64bc3807e00f460980cf178539de276853e9ceb0bcc22c4e73831a2d5a738c0f1026538be13d82e8999b0f6c2014bf19c5e146a5b5c147081109c628f827096170b3c61846cf807e1b3c16482cf17e11b3e01f8b0d05822c2a206c01100061034150427184e22dac367803f17060b2466646cf888e1b3a138c203088e09c254ec1a9153932ae01f82c705a62d125b5c20316d532266d78dbe96d7147c0368061088e110c19e82710cdf32240c68caa84e309c43374b33983a2cec0698c448d7300f435c8b1901ba2ec235cc0d701a22c121cac66f0dbe0e54367427187361b3a100c03f007a2e0c592836d16f507c601e8b25040207c433586b901aa2dac1388b329cdf0034001809e9c7b01b40308e3c9cdb01ac030812c978f033c0698bc696d700f459281df16d539ae1338e698bc2197a733c5bb03993996113853a9cb339643304e1d9c3a35b271fc6730cd20a9c3354d3980da018471f40b39a7202ca731c4dd09c2050a730c22904390c7e18f82b699ef154467b4e5f8a12151a05ac08101693626039805c99d30d2c14584e293530bac6a446c99b16146a35fc6bf0fe21b2466f84f304a61f724c4c9a904b11afe3648cdf0466154c27784f109e612f425d8835014e03d410685d30b9e18742ed86bf1312362413449898d9213ac70f8349014e18ec6a4831d19be044c6748389007e2622674c6c90c760c7466f833519d1262619a80708d830d2436046c989e2209a360c4bd0976))) (q (ReplayFast.packedGroup 6 0xa4057c59d016100a61b78b4c801f053c09a80f1147a039403a807d029e0e2c0658135001e00a405783a5075e047c1b8818d0336077c2d2811c83bf17dc19286a51bda145208fc6e7023e02c2057c075029e04d407880cb071601f40578367075228f405886ed023f163c0cc85a1031a047c059c56f0a3502be0a782bf016500c60ef8266805302bc07880cb005200c42cf8b26806300a403e803100a502be057830506d902be5ae818d169100c62c4858f01620a94057400f826a032c03a80e505d2003c2b382fd006209dc2c6836f15fa02bc5a6458d80fa02c42c6858700a60db6579818d15e909861c483b0801f039409a80cb00ea003c130827b06da159e7398b4286db00c403e836d16aa2cfc6ab858d0ace04e459b436d831a063c5a04261968e06345ad400f80d6003c136826106da0184001822900b9098629c8310801f09840a7813505d20afc2d4800f1c7a0c42007c261078e179c29d800f1ab6119c0b185908be328f459345918d9e16422f3c535062116a62d485950dc916a615f806d00c20cf454c85959476063451f426180d609844a144b5878e14ea174c13501ca2bdc0c682e886db07cc12c42e995f22d0a09ac14f01e2032c0728075058a0db417484b5060a01f46a6857915ba04d462b44b585d2053c072807501e2032c03e8d4d0af22b7409a84b517310ba61b680e5058a01d4174818d0046032c03e85950b3e18fc09a8ba88b1701f42ce858a8b2b0c1431f858b826a328a174c36d01ca0b1403a8023019601f4174863f026a0c1463d42e980ea01f407282e918f6167409a42e980ea01f407282f90b3e2e7c5d1827b026a16342f882e886db039403a836d029d15f6164802300fa312c62181390afa298c1528dd88afb298c2bc8add01610db616480f106da008c2be8c4e86db032c03e8023008215e456e813505920634645414f80ea01f4072814f05960b24067836d1a9a15e456e813519a90db61b6814f01ca0b1416586e918f10db603a80e5029e033c03e82f906da15a61b784b7878a04d21b6c0e500ea008c1658c8d19a209ec6a685791c0231aa0a7c075029e0344072836d096e379c1018a52896f00fc01e866a829f053c07243b38aa214ea0a7cde717060dbc34740af805201f402985890b1e15a40a780ae826b0dbc05840e58b1601d401f803d026a0ecc07285e7194e0b4c652803f060a2e9425ac023096a15ec02044b5804618a2072c3b3057e04d403a858b004600fc03080110006039406784b5060a2f1c6a6857b0b522c4c09c82a107fe18f40a644b581ca033c0c68b9c81cb008c01f803d186a0b4c06e8c33008215ec2c3830501c90ece03a858b007e00f41d980cf185200f401f80cf031a307a1d9c3b301e21982183c06b00c2350a09ac3b30b1601d415f803f026a29ec67a858b007e01d41d9813514f6302c52583cb060e12ce29d82730c8d0c1e2c5803f00ea0ecc09a8a7b01e216541d9858b007e01d409a8a7b0a3e03c418380cf0cf20e2c08c866708da19dc28d86430c9a18342f084b30cc609ae0d1826a896711cc23486711c9e19d2183c03f007a2c2c6194135807e003c53b8c9d096e379c09a8307096a11c423a846702c618cc5bd84b30d660a441c68cc4896700fc1c684b3175918ce093859583ee396209ac4b7007e292c3198a77195204d225bc03f0c660afc03680611c7a0cf409a84b704e6165253bc0f1079239b2319c2bf14ee317a2cac03f149614ea09ac03f149601ac01e8a9118be2c3461a8c81019e01f46a6857915ba16546ab8cbb026a33c43198c3f1aee076c12c820701f12c3601f803d01ba0b44618807d1a9a15e456e803f007a30c467c8cc695230f247384a7b94f60b4c1688cc294f733141678cca8c8f01ac03080f102550ece03a86470b1600fc01e8c1300fa025c5e18c491a9a15e42bd85a90b0e008c1d98c5914f6314c1478e01188129ee01f830500a62e521d9c03f18920afc030801100060c8c1678c09054231041ff813900a6053431e8b94868703640118342816702cc1d946478b1601d406c802314f6191c2d04a7b8b1601d406c811c8d8f132c1de466b870e19aa319c06b001a0844080458b807e29ec5a2427184e604aa132c2bf152102ce10183b081470e4c13886ec80eb01d4051858b01660afc1328de2816702cc05186c70c652c1601f8b2b165e0b045964af985822d2257bcb5705822d7253dc18d16b128f60c68b288b17028c03a803f0b16301458646e5878e29ea367c18d0dc918ce3678b0e8baf37ac255458b8166028c2eb8e7300ea028c2eb82c10c66003c0c68a3f0b162d741e3853b08ea119c0b186e583262d42319c18d16c22c222ebc0a300ea30145824591947628f4007853b08ea119c59f8163167909960778ac28147028c132457d81a60d0e2be804081cb306c6a78b908147028c06582c9058a02cc072834301460b140598075007a0f242c88bb501a62f022c8cbff01450d0e05180cb00ea07c615f8ac2814701d405982c5014603bc5eb818d17c5028e15f807501660b1416480a315860ccc072ce6f17e5028e0f882bf00ea02cc16282c90dca0dbc036806106860cf45f980b3058a0afc0f880750dca0dbc33585f301ca028c31943438cd60e2c1d186790a36190c2fc8365068602c41e2c3c50bae1642051cc550716147c05185730cf1) (q (ReplayFast.packedGroup 6 0x2d8642287a309da051c28c86430c1a16ec6f9836303a12d6e3e187bd066615741e7838b0f7e2d6c7278b5d888a1eda5adc6110c92348c3e44b598a1e02ec1c24b5186660f525a0c333079d2cf628582b107012cde280854494ef08945a046e589de145a359c1470cef06a40e5466f844a19ba333c14703a117c61f184850899167e11281bd048e0872219c52704521b942198551167e2d0435986e7165a08cc26584c7077e151410c8b37030a0bf401f86870d2a1a943418a770d9e04646f44433966a013411485ef05d6149c37285f1167a157c33384cb098e0efc2cf803d007e1a541c484328be308a42f785270dca210c35283330be219da59ec04d04520bbc2f782eb167a0ccc2ae83cf0d9e33ac1df80fd0b3e04ac1d685a8967b05645a387bd0d2a20fc4228071003a167c2768b3d077e029c128833f09ba207c3ea8629071e06a441d8ce70a3122c669688b0931b13c44c64b4d86460f3a5a4c315063a12e25a3c35101fe0efa5a0c52704961aca25bc4d5096d2cfe12985090a912cf61df84e11cc12cde026831d165d0a0e141865e87530ea42a44b3584520602597cdcd00e12cb62938d8c9657148428384e29653142c2144b27845a06224cbc9970a312c9617b831506252c86037825e963f174458ec4ed1af52c4e116866e961f08d46f44b0d8a9e168257cc00f0db51ba600786d4842b08a40088cf70a920bdc10a825504fe37c402c86e88023004457c4b0b89ca156429d4b058696007257ec4f9047a150257cc06d05ed2b0e1298ac295ef154c7284af58666157425c4af3864612aa014c3e309de00a2561c5090a99195632a8aa6952308e46b28d13154d2a1e2828428863f13bc18f8e468c37186c32d4a7b88fe15da183c24b060d29de1c5838f07320f3c1c0832f1015294e19783ce949733a417b4a478c4228f631684aa946f11ec24289d293a3026c38b49979cf6190a4a1c01d038a0d361a684e28cf333dc2a886788ddb026c38146e9866e0c4a373c52704aa1aca33bc2290a4e1574367853b1bba19da372c4e51b651b7e19985848d9f15741ea46b38aa2152433cc4c70a7519de2668e608ceb08e42a043078aaa0c1a337c4e51b7519b62a8854a8cd70a9c20a4667845a364a138c27113b1198e19783ab079d191e67185f68c7f11ec2bb463d97ee3372319c61d0cba1502314c29f081d186e3228d648be308a42f8443386660f3c1ea8433024e0eda2fbc47f1bf917ce08580708be3167c2f7c0590311179e6be8d2c8b53003c34543078a96152428283068b4b018c0b48017020116862808548886712e421984a48b3f03f4038459d8c3a391a2c8c47f1c45163e26181cc8b1b13b427988b485130de4144458b89ea19ba17fc4f105fd039623480e48afb00ac6a74569804a37fa2b3c55307a512de112861a86e315541b84343836e0d0a259c4651b3111562a88e52881b115454343cb8a9e34521d4c4d504350e9e322851686e3093472f436d874e0e1a1a1c22704350c96003801905410c7e6be8518861312bc6f5851a82370364011811a860f0c7422b849e8607141c1a4838085ff0e3c1a0837285d31c141cc871485af13ec27884f714590a9613889d708f22772138c47f08f62742132c4091c8a12b2100c3f7003907c613e8aa083bf157c25c419588420c7a096c25d1a0e096208fc46707f20bc422c40e582ba0602057c47f0a82196c2e4860903c2130420b405d806e0172051c12d0bf604aa03ac4ef07b6395c28b40299d02145a007c029001e039403a803d01460b2c04ec09d1845028e01e8195012e0afc0358061146a2c8c16382c316422c7418180a31bce37545928369015e1b9c2ac83d3040604aa057c03d07322c8a051cde70dbe0da405140298d2a003c03a8029015e0f2401e8343181e063460840af801e047a014c03d001e00a4057414f8b1216ac0a6411f807a02be58d803d031a2c62014c0e5001e0b2401e8c21031a30aa007c0e5001e0b141648029015e31dc0c68c9e815f053c53b8075001e033c07282c5005202bc08f8c7b031a162a08fc075001e033c072807d0ad102be623818d1899003e007814f00ea047c06681f1015e0f242f840af829e003c132803f007a02bc09ac4cb098e0e22057c075029e003c014811f019a07c41328b050be6147c05782bf00da00fc09a846d08e2119c224850b085212841838cde826b0f2c259411f801e053c08f851f0cf1047e007814f057e144c1db802900ea01f4072811f05820d9c25b8b74823f053c1c5800f0052146c32485ed05ae0a4433884710be6103a014c00f029e0e2c03a828d0052147c08f80cd0cf217bc08f80750046053c28f800f019a0afc03e83b706ce377a08fc2bf0022000c5dc82bf015e053c10081350a3e003c035806107720f2c206811e826b053c28f8029051a003c1c580e500ea0afc09a86791c7e19cc27785150c9217b416b857d05f235243364135819e17c208ec3bf05ed02be5238a368053053c28f800f00ea00a4066807d057e0edc1b380ae80530afc007814f158600a407282c9057e003c0a7811d0796080409a830906d904d6523806b00c2047e138853a823b0b242f8402981ca003c0a7804f05920afc100802903e217c4008806d132e01ac03083cb04e20bfa014c323057e1034187400f81ca01d40a78135001e03c459380cb00fa) (ReplayFast.packedGroup 6 0x304216bc2d719a135ee0f384e282ef055c0bb4977871e0e644bb4d7782da099a1a6c50b06993586024804b1a052f160268bc49aaf14946ab4867847a08e44334d5b847208326abcca50bfd353e11a88b48bff0d242ff4d4d8222030a029c02d00a50306088808b01812f1613f801c96472c8c5e28b1101a62eda60ac07d01612c8e5988b2301b23052598c0cd019e2cc26a1c4f91b4125d64ba8235127d34ee11c82689a730bbc1854d1d89da382c6914ce78a1a32942714a1799ce285a68ac23911c1341e11a897099f309f40dd4cf5811e138a677c50f069906ee0dc81bb003932960df8ca486fb01bc15b437786fa0ddc2714ca58382007250bc94b048223fa3a2c7451949272e50b8399139523b657e88ed0a8133b64918cd912c133a61cc894e8e8708d43a14ce7847a23b611c88ec99ab08e43614087810e02242714cd189de27b2663c8a7048222da657c61b1ced32ae11e85768e8b0e3c1ce874498d731ac6dc4ca9871e0e743b047658eca0e6c1c889ba994b262c1c8874e994713b41aec35d04291c761cc839d0e39327e1c7839d0e3d22261cc838f111126de1cc838f136d261e17d853a8ecb1d641c687648e9723ec3a580ad130d323616280e2991713b4279893c990709f415c4c7b87ba113263bc32f05c931ae6e18c3298cf08f41334c5f88f637b46914c59851a01d2335c4790cd5315e1258cde98ab154c1e74a3d8c1a28f2132c29104c9314e19783b6989f068c5d44c4d9cd21502625c32f09b1312619a832900e12e7e1c482b107712e760a38b9e87eb2e7420242018a16138c1fa82008c1f06a427c860e988f0d2c1fa86e6972313cc5c84c43873a0e3c3ae4abf8aa22afa620ce3b0c550f2e30a860d0bc218b413383cb095929f60d48a7c987f0b9c18646338c6630ce1ee844e8b6b16d430a4c318cee30ae71380c89853051c7214c218346336c2efc5df04cd307e2ee81cc97b313c45ec45df8ae2177a1e5c47704660f2a60dc23302a60d0a609c2e71a3930461a584e2981f11ec5d24c0b85ce0a341854c0988f62bf2602c25f04392ffe0d184ac97f7054c2274bf78c92185c20b459b88ee15122b5c59b0ad52fce23d84aa97d3139c1f58dd097cf068c2b749c993921dda3aac399073a1d525f2cdef0a2d2f8e27783e31d0234b25edc4f90a8127261cd89c8815f13e405745738ae60d9202fc047009a017c0348e0897b30f8c23c84328cd3003c3344bd7977e086a4dacbd7071e0e644da4bd793920e344f44bd589da13cc277893697930c7459b4bc787c611e422748ab89e613c44554bc3843a087c0258bbe97830124025821e977f070c0e2801c977b0fc40a14bb989e613c447844b7896e11aa592cb2506212ed60d18266921f13c4279890e88d7155412585488767139c23583b2976713b46944bb189ce149c0e183f109c52eb61f184851b8a37f25d4ce6b0a8107be12381bd03d207bc0614ba59bda35925d1c1bd1b812dee0a384ed173d2cde2a78b36860f0894183855516f52a760d1814715392e7e3318d64973b12f46d74b9988de2cb25c3c1631a052d2626f821a965f0e2c28d4b1d99da1452373c50b09c51b3e24285f11a6237f233cc46d03bd179e23781de8adf15bc28b4223837a088a17bc23d153908566fa8e4c839f179c2f84011839e2e1c1998b1d08da004436782f708da15445a4401188da15440e780110a4e01341148b2d0cf21b9c2638215165d2c762368b1c972b026c4cb4b1d839e20cc221843d16390bde17b85850016362258ecb870aba073c1738b9506660f3c1c584b908ee20bc41b83dd089a2c743114b95839e20e229fc48509ea14fa5c8c1a91d052e1e0e7882c9707058c10d41cf88da073a5bdc24b075110ce1538393086529de3118609082922c607e8255077e134c2a441cf887a073a219c4330a31168630286408867192430b8414839f073c2a88b3f08aa10cc2d087c30f52212442887db0cdb051c1ed8e290ced168633684770aa229dc59f82e7116211545bd83dd089a188c2f185a10f3620043e6814709fa06a46f983590c1d16861ee844d0c4e178431185e30c8a11542a88b870f462e0c19986cf0b422e2608c8d84970f051c0644b838f4e1eb43cb84fd0a2d2dee42387d707c613f40d4844d0c4616f4307835b039922c617387bf07ba1134311864508aa15443de8333079e0e2c45884430f8d2dd61ed84ef19dd2d860d484fd0ad919b62a885270cda151426984c71b0e0efa458ccdd11612d661f184850cd5198e32185bb03961304677460788ee12e20e7c43d039d10c61f58e4a839f10cc5ac8b610aba0ccc1e7838b05ce2dd421887c30f52216c0a38663075e20546b781ce886310c422187ad10c6051c064860b0c0e17c421a8854886315743e387c90cc61edc21886230bc6393a218c5f108621f025bac44310992d8641f8b59086620ec17387bd0f46051c421884507ba10c4202883d0c16181c2f84b5b81361c125acc43316b62d6441f83330aba0f3c1c5885d0f52212427681470a32190c0e8c60d0b7607440e583631b612d665ad843305ce2d64199855d079e0e2c5b083dd0a36190c3068e4f080a051c222879c96c3213c27685190c8618842f88435108d2d6641d83dd16c20e2c1c7839d103e1c2c42287a306922d643ea84ed028e06a433b85bf0b7218442b683551be5)))) (q (q (ReplayFast.packedGroup 6 0x15c425681a3112a34fc67a46bb88723afa31ac553093613cc31a890d19be261435e86bb11e6093c62b8988930b383c3fd490d8c6a13c4279890d1c1e261231ac47709d63b2419184ab0c5e18d432285e115b22e2459785669d93154c2758ad9079e0f54119838b1d8f04643644ebf89de20c2730c4ef092e20c24fdc6bf13f5380604d87c49bf3026c3dd49e9873a0e444f44c43865e0c4a3bbcc430eed26ce0de89b29bc321dc1678b7897f70fcc1f684488d9f0f6c5fd420981ea08241e182e70d9d16ce2928dae82eb05d42d981ca9b5f13a46d74d7b88f212aa68ec473081d33d621789f4999309040d880ad072e347260ccd6301ea0efa5d7c1571cf52e3e1ee8b90971711a40ae845e8e870bcc56a473f810a040a397c72f0e8608f4120873e96ff06dc7004027804e0b3c0214b73884237e250bca050679272609c8025008616060a685ad0b01251e1f6840e85b709f416d494582d239840b141c188ce35a2047c1c1011e35ea155c2c10555239e0468cf48b330b7455040b5816a16646f0441b883e106a16dc2db0329239667b807090ef21dc5b982c9199121de16082c516fd1d563aa89c890eb251c4b78235126d21a6498899f046a25a2433c86711ee09044a24867847a08e44724379928e08f411c88e686eb0de41ba84e28ea31d4443488770482221a3a8c86710ea08d443e47438e5e1d0c3a8472f8e5e1cf24baca1712e9037e66e893081af035c06e80df175d05c61148ebe82df05bc0b8816d171d05be5c5816f18313b1608583be9d871bec04d879495db2bb45774ec18072029274ac0371d293afe110811304353af6387809b0f811cbe397873093a327443e44ebb84721fa275cc09102013ade1c8839b1015345611e8d149d6b01340258aaa9d67055c0d185cc9d6333746898cd89c37011c0258e1a8d2f388434b4eaf808e012c2988533030d2f360b8816f179938ce23a8b2c957b2af422e4c1f8356307a02fc47100be0a6c6c94da9809601240de8220855f01a4026804b1c65087e02580490452087a0d2c04b0092089c6d440f9855e069407c4ead809a011c197830e9d570d3c1de4ea9900a20242fb88009d4f2c747264ea588f613b428a8d3f0c9129b62908a6c978708a45e1815917ad2f0e00e80ff178534ee17583bc989b012c0268aae8b6b08bc0c044078472313469d417b82f616d42034ea3863a128a750c2e718f53a7e214844895db0b245764d2589e6349433b4d379a6e100a74ec147191139260938e489d37066c0c68ada9ac3133429b8d6104b13a6609083d29b1713cc6c54e978466152274ac4e70b2d3a4e04d87c69d230e743af4e8f8a1a07a2746c46907e6116a5f2c3e308f22f9225bc10b096d3a2e6e08cd89d130f0c6ae83889c83068c256826708ee3902743c14707e93a1624b837099430b3c6504cef99de0072741c5070a9106b60d681cc9d03149429d4e7f9c9e0e6458e4e7b848206c41054e7988f6113a73bc08501120efa739c333061539c62468d68928f269c4a3824111f139b62a4849c9cd70c5c15d45cd99b208d42e64e698aaa31142a446038b92180c0f18e5789860dca729c3cf00ee0f4a724c56107a512be6ea84ae829f00ac0b9814f0af92c6e58d80df01a630b258dcb1b01aa2d7a058c0810161391670181609c87044c10c80929c7f0b9c1de420d836208326a6c08b1a990af618d8285057937fe2328dfe9c13020c06240c7822a031a331c09b1ccd0fd633184bb07e9198e33185169c03089c0ec4dc389c213541c24bfb895639142014b9d8ffa370c5ce883d0ffa2fec236884108fe07b42e582450fa92e763fe8bfb086e210c27681f70f7a11c441d8b9d08ea1e8a5fdc7fd03fe210c704883b1c861ff4700864119c613b43f48e3f0a8208cc11286430c422fec207842f107a190c310864119c613b42a082330d2e1a5414c829f177e086c5d6882d107e2d1c0af801c97f70f6426f83ed04362fec41f4e439c1220ec42182430b9638fe21e884108fe382e217883c9c131ff442184ed1c12382c3d14e3d869e38a617a83bc9c131ff471488411c02192432185cf045a06040a98e3b107e03943f48e3d154e382271ec7fd048207b43ea4e3b88f634fa714ce010c861834222880f108610d441e8e290f4607dc3de822d0b9e06040a981ed0faa38ec12087e901ca393c41f4e3b8b962a9c24287e901ca20fa714c84309da382e5ce8e0983ee1ef2700cd651b8707fc4214d3f8c3a370a523c22d0abe09d2250ca47089903de085804900ee34fa03fc07f01ed050669a81610282116222bc457094137fe1f6845a9beb123c22d4df3846e099a6f7c3f31b0537ae11a8dde9bd3054420b4de388da0c1a6efc1ab0419376607a8d629bab37ac28b4dd1835615b2697c0251c0234ba6e6cdd9008537160d8823503c1370e6198dc182a606026c0c2291b01360e2348d828dbf11b436f4c15819a30521d9c521076518a623a862881cb08a40724dbb88ce39226d9c55307a936c623b84aa9b5f08bc29d4b6b83460f2c5b54d8b9b16145a6d0c49500e131161278070983f307c69d4051988a2f3c5cd80511839366603784a09b27011c02683109b1b012402683c29b0f36d467d830a99df32946774d8593e60e344f14ce592f612144be4cd1837e050a397c2390e5d26ce0e08ce492eb25d44d94c118a1e) (q (ReplayFast.packedGroup 6 0x9043e640b5807608bc05a87ba82cb394c0b240b58a6614b429b822d045208bc01d82890c3e1c2429c84311ca60f4c08c80a3021a043c1b380a1016a1fec04d8c1e816b1f8c76e8bb717de2eec11e80b48c3f1a4c34888390a0e1514212c54918aa330c2b3431b82320f4a144c03b045e1eec11783a3007608a441b87090fce124c6fc8d2a820300ec11687fa807708bc114822d084a040418d80a700760a24218838b1012201c3f187b50e0606ac04d8bb2886314dc29685330a72394c1e9810b01450a26114831b0a660e94764403b863622ec1d2838b0452029c07a822d020208bc01d82890c3e026c2184289807622ec1c5822f045208b4080828908631f243d98d23047219342bb85e1032235d2144c229045a040418d80a701ea22ec1c5803b1aba0e8429b828917e21fd2144cd2317660a2432184c3034e06a43f285f906ca1f2c148850f0bfe10c43f5461f8e2e1bf4144870080771094114831b11760e9411783a115f2029c6ae8d49045a0d2429b852d040a369401d861e81233a4c38a403b86360e9411783490452029c6ae8d491b4a0a1429980a11b1a02446528d3305fa0be401d48bb8a6608a4764831a917308f411c88a4915f353c45d4625916e358c453431b845e1ef411487e90636143c114822d084a0404285884510861ff441e87d50b223764420838b1ce60d7c6b6431b86920efc1a482291aba0e241c282df115e0d241de82291aba0e24142831b007e0e141c580f5045a04046c6822f0a6e14b431281a7194a236428d8643117223043f482890ff923061c5822d045204044b2851b0c86173c6bf815300b605fa45cc5cf11b622e46ad88c091b3109442148af845a08a408083491aba0e141c580f5084a08bc47a88d911b622bc6ec88b891eb08b4114842502020e2c4b188f512ca26644938deb1a26337247ac7e90512376447a496387160d2458f89629bbf08d41064b1f963e210c1448844983308e411a87e0963f201c60c87cc820314cc05385070a920404738443b9d761ff2212c229088e21a428184371c950a2e1a48df485132c7c66541018a1e0d2429b85330c6e029c2a48ddf04ae3aac1de831d1aba0a2c22981011b4a005c144842507fa10ec24f4dd989f2146432180a70b9e376260cc4f30a32190c40485cf18313b7604d87009beb37d41de4ec996ee35241e7832f1be93aae1a480a70a0e35741c24e73847a13e41a485370a5a14cc29c85b919c617142a08d4308ee02a41de84b91b860e1c16e861e9ce3044c5014df58692029c6ae83829bbf0d2405385070a922cac0898eb89ac321a47254d33814e34cc1ea48699aba029a433c86710d1332e11c8dde998b34cc1e8491989e613b448c4cc380ee3b225bbc2ef1d5516ce23a85b280cf019c6b04b7188da39ca22bc31d08ad2dbe2318df485af144c16b4b3188de2c9a24dc55309351d962318e70886713c421940d181a22cc22ffc5250bfd0b5e27682d68ea71d4c3b246cb8ac21b2a0f8ca8103e20c3a43bc3d70a620c2a166c2cd10ee0b2c16382c316e10b366628b6f05a20b345bb4b6f99860b4c5b74cc59996331276dc471065e0a6c1854b418aba2d0276cc1a1090212b276bc2351da13b56269846a81c302b40704ed3848229ea71ac4e71c693b460d88d189d9f0b9c197830a9bdb37b428b4ecd88fe172a765c47f09ea2e32529c3ad14a53b2618c8dfa9d7f2d44199846d0aba378609081251b4212e26c4c0371b112d462ae8b50999737846654e75854200dc1874e619cc228ac2428a2e9cc311ec23f8a289c6328b45198479146115361e083bd0226134c2a6446180e212641e083bd0126134c26e846b158615346e384609c230bcc1de8351013e375601c8db7806a36ea6d1c39d0ecd28f623d8a3d1c9931062518458845715841154b8d988212aa367c47f0d9d1d4e1cc839d071e1d4a0b7c039054100b6016816f1719347e0f981eb014133e60af81428c8f191c3054cf588fe2e9262bc1b10c71309e2778dd5095507460a381d0982f0f6425d8e3108b52e263a18aab89ba3672530ca6115552ce60078af90b961b72597c0d301aa2bea4a3c471128d2c262b085590409126e282849b0a892c1e01f8cf8805b013c0b78c1702e6309a015c021005600b459c42b5850e0ad2582c009002e027a581c03905012b462b08e54941311ec6194a058a0a1522501c2590a9127ee5838b0902da2c0a4fcc2350482260a4fbc089160927962278e11041527162ae86ea931f119c73a44cf898e133c502491b80360582486c2f315a123ce1fd8742830f11a40ae8229030d234e2368da28dd7148c6db46bd8cee347c57e46bb845e06ec0ec449389de09344fb84f3123610e44df8493073e07cc3854493849a13bc4fb842f13ea10e44df84bb0a36190c3068dac849b13c4249824d0c762072070c51b01c2164c32546358a663a62126c24d092713b42778a090976124c5018439138a0a4420186110dd5124e27684ef085e2822126c4771cc23afc24d849313f618d44fc86bb137e093448685310a6615544c786bd0dd719241cc851a849b1bac279891b0d2a12f425d8257049a01c44c789e50346225402c81eb11a605fc0a9844f0c3a23ca4f2c4f3123609344c782331313177c256498588ea36ba486cebf092627ec31a84f11d062792479c6490b7e07341af851a8d7b) (ReplayFast.packedGroup 6 0x18340368031001e19cc377836d072e100c25684ab07c20f7c28e803f007a00940218dcd0af202ac69e82ad186904ce1b484f10a2e19342f0806d006200fc23b836b05ca0a3421c8673072e04cc23b85170c86173c306806d001e00f421c86ef0d6a0db437a840308d203941ec84c107c20f7c22d86c50336054c1078b4b184602040128dcc86d713c428b864d0bc2144c0888031001e00fc33484490dd204cc54383f30d5a1b7421480e50a1a1b0c66486b686d313c403685a9007e0b94146821508721bba088c06d001e10d422286d280db01b435284470b5101b6036803106d619a2036c369006201b4220867080db11041b48bf70de2044403641338d0e00f40d18b1b04d50446018806b00c20e74088812b0acd0446018806b00c200f400680030266027c591406d882201b437984a308fe04446f386e097ef0da40078445087a1b42378c00f0dae11043784bef86b2315a5f1c2351aee33621b5c06b00c200f41ce8e6f02562c8a1b4cc590b521a5401f8c76806307cc0184111807e00f4657811106d20dac61b468b89de11e46f64031801e00c4345436d9bee1bba079c475031100c601f803d00620db434740318d2a2fdc341838f19ba19342f080f3075a1a1c01e8c6f006230b2079c1f90d062fdc2228bef00060034052806b00c200f4079811902622f8c21c869a97c71a1c33f86a10352068c6c5867b046608f411a86a90d0a337c072868f0d3a0d041c78be297ef080c3524bef875a1a525f2c55d17750eae1d58694979b0f6c15384031b7a162a5abcb5718fe2d7a5ddc46f1b5d2ede1ed8bf6950f00fc1f98497150d29ee4c7836f89ba365a088c03f007a04420f7c4a70a7a01b401e841108fe29ec25181ef06de066461241ef807e06646424111999e0dbc61c408b9aba022c6e4811103dd117e722845e9127139c2938bb1128517ce1c78892809301242f94b1f8a5e0f3a48cc4f1123127a66088cee8eef27a43bb434f86a20d3c00e4aff88ea310a57cc0e7070910962a9842495e73b042074add8a2e190c3108ded02da113a529c4ef08f225940c58dec92cb13bc5f2496397160c746c14917824a01e247ac22d045e0e3440288610fe22a443e2409581fe0d4404a42178226085c75c428980c601bc19e40b181620a243fa48ed9a5a35f45e348db86920e1239dce010e250e461c8873b071e1cca1c8c391073a245a46ccbcd09ad1a9e12d8bbf180918d614b8d388b3b39847184283850617da02ec30f00ba0c2a1c6c38d0c6a1a9c42a859d109a0e3446c83dd10b61d94179883691b3167442682910d4e21541c6801310520d0411787c704521fcc0d58d3709ee115443146a78b3a21341c6801310520d0411787c704521fcc0d584fb07b615b430584451b5a20622cec43d071b004c4148341045e14cc42f859d10320e3446d84bb09d613ec27b84ff10aa218c3ef884309361a9c46c884c8d4f1a9435382910806184c2fe8ad906ca095c0488c4900e204941ea48d9802620a446d84fb11b1236e421883710be167440c801310520d0411787c704521fcc0d5822d100e236c426829111ea34dc1ed88550a720f641ee885b05e61d0c4c7817d08ee125c187886306462e3246dc6a50d4e23b41ec896311b6216a4b1c62916ee14e430f82f30e860c3c0ad801d18920d4407d8d9c91db004c414885f0b3a20641a0822f0f8e08a43f981ab0a7215b4262862b0c2e23b442d83ed0c3e0bcc4c7830f124711dc57948ed90be19ac46c45c1864636ca2cec22d002620a41a0822f0f8e08a43f981ab0a66210c41b88ed0b82213414d842d12463b6c4a38855098a0b9c2ce885a8b8314cc116822f002620a411487f311da0cbc52983410f8e06ac0488715072235b42dc85c10ada17f41ee83651b4e216a476c32f0f8e06ac40384f709fe218c3ef8db311da04645298715124f198c6eb492385360f6468e48f5846a23b43ef43fb82b60fec0a148ed846608e443188e38a122b6246dc3dd07c6213446cc42f10a9235e17981c091830ad421448bb88ee263a31ac44510310ade15b83888c3f05f46e5830115a9159625e8e66821334544ac4105892e35a205ac10f1d0500ee2b285a70299004e009803b1059004e009835f0169040656e8c14816b187c08080b5036214cc116822900260e2c084852d020a00ec117863511ae07342dc8ce31aa6336450984f9032e23b231ac61f020202d42998013071618d218dc5db063609a231ac2350636362a30fc101045e0424114822d0076004c4718533071614b4491853307160f4c08c835f183e22b2296c5070a92159c218c10f14050416009838b045a14dc296853302090f1611a8d8a850f035457f425d808e05fa086c2691ae63592084c1f30a1e004c1c5822d0a660f4c0b280bf021e370c0f44105879e140c07383871b860412073c3d301ce04340b24105850e0b7421b8cfa816b00ec11487e6802702d41d2853300260f3a058c2890211004e05a81f3016a0e94114803b016204140098c3b045a09640c78c3c81630e9431a4013816a0e9429983d301ce004c05a83a501960d9c65680b11859004e05a8533074a3a647298229045a14dc29683c50026370c1c38cf304b2304412e863b05ba0652009c0bb00262ad431d825a878b02d429983a507a6032c1b3818f1982039c61780b1878a02c2144cc191012))) (q (ReplayFast.packedGroup 6 0x314236dc1a31bd91b6626e84e11181003e007880e86d32c140ec400f801e0da4156880c860f3b5418383bc8daf20641c7880a809315443754003800601221a7c003069d109600184248dab000c4f446d38006224a353c0030d4d1b460018cc28d9b000c75f46c58006298235dc0030d751b0e00189f68403000c100449180061242360c0031bf51ae600188e48d6f000c5e146b58006339a356c0031b211aa600189428d4b000c73446a180062f5a34ec003188903de00180f68d37000c6d0469980062f1234ac0031aad092600182488377000c0dd469180063122347c00319491a1e0018bbe8d0b000c6ee4683800637c233fc0031aa101c60018070803b000c00e4369901e0da422180030cfe0da47108ebe8cff003c1b48551101a0ccc1e78455167e08aa33dc22709d2234a2a6c553167e08121b4c7f7101e205c2a6854f09ca003c7198368838b000c28083a30389153640787f7001e153466f8255046620642a9800f167e000c34687cf18920f5408c8d8a8a9b203c0078811101619ec2a685530682203440c88170fee2054278838f07ba2cfc28a87cf0c9219345c885710bc21edc2d9879d0b8309ac66d81190b8119ee11482270f3a2064339ce870f6d153623385530a4214ec2658d971019003e0078443101a003c339880e88c3000c2368551091e2b34179854d1a2e1182339c00308da154470f833308aa2d045a886631bc20eda334c46d091e0bcc0a0890c88532a0421446638a0e3582330cd8f1ba517a62478dd3072e17a4269850916de371c1df45df8646336a007c80d001e177c4078e1f0cd1177e4078817001e20343f2850115b208cc1b683af166e11dc2a786610b661fdc38285df0f6d19863fb83698a022b641198b3708ee0da43ce45df8356177c33181190c5a19ea2efc1ab124d003e0078818878b11d4680400f878a003c40887e5101a271c0018e0f120e06c42aa86d90a421b2c2ef866b13a619841ed83291cd2311450b84d30a96223c1df8d9708ee03d470989d8878b1f94007880d1022271c1e2838b071e0db428389b8878b000c4bf86d90ce60f1448346738d7e337432185cf1bbe336407a8153077e2e2419f89d907ba315a007c80f0006204440685531c3e003c365866b0cc20ca43398e69188a18b431784d309d6141c2a586210c8a365c1de84770a2a0b9c63d89b68cc3383c2a98db30cc20f3a339c0030d96154c19183290956311471b43c58a122b64119825718923b1c6d9400f901a1f942a9800f07160e3c1b683d30a12141c08c8977078a240a007c80d0fca204400784eb09de13c46e98ad908ee08cc4098497102a1b04405400f8aa6145432485710ce61f3c00788130a0a2bdc5028a0308ee043c33dc5c1095519ce0018e1f0a122b641198257189236cc08c86c90fed19c623b8ea08cd7000c282849b1cd119a60018501161a1b2c1278e691792024e04983c08cc3049c11545df8006131c2658d3b0d96311456c45a98aa214845dd457988ea2c4a29fc04f187d0716212863a80af015c18740b982ba2d245c54095838a02e404a451d9cea343222dcd9709ba0f7a229c09716fd0f863168bfe87bf0bcc3a18e4307810eae001834f1c5200721cbc4dd09a20ef42298dd286db000c70f84251ba50dae0928db286d32ffc0d185de855b11ac26384d3044a0ef46f18a6c84570edc283820f814e030472541ef892e3942088c47106250386085812a814b3814531406b91ce030a001c5a9088e000a01fc3e30cd5003e1ed8d2d0c86183462b8359199900361cb80e0800700fc00182e30b51000e3528111007e0c8c0068003014a003c72c85a9088a10e435086610d3601ac0cd8c26801f07f4007413388ce08aa01fc03f022307dc007403f8cfe00fc00781ed0d0500fe2d486a5088200fc1c584f30a2e190c2dd800f0d32111435986a10cf608b423a84390d3606040fe81531cb223b4695869d01ca1a1201fc03f05ca0a3422084390d3201d434d406d813634aa035c6b917b9018607a8dde807b11e45ff4031893e1512007c5a900da003c1d08694801f16a4036800f07561a92007c0310cc21a3c007869b001a000c04f868700c2396401e81eb0d0602b46908b7f0d09018634780310cc233843208ce30c8617e40368513076a0d04007869b00d6018409585a907160d94348828d065e34346d984450d3a1aa435081ef0a7d00f60188661007a396406c80cd03d62c640a8868281570bec1de400f801e083c208806d0716003c3438111086a04cc1b582ad0a3619242b880ab150e0da423b8bff0872003c37486d10d5a004c23a8d3e86d3003c08882ad015618ec34a40ab801e04441568411086a0dac01f8369015611dc23d8b2907e610e436a40ab887202aa088c43900da0d9c2898031076d02ae289806d0716003c343803d06d22ce4655823304721b0c35b81bd1d1d01b6007868700da04441b583df0da6083c05583231bce0db436643df8d0e003c036811106d6111c21c86f901560c8c6f386e306db13c40d084ae86d71b5c21c86f6841f10dc21c86da8157003c03681330156083c6f382ac86d310e436e42ad88721b32107cde70dc504ce21784410da502ae34384f10a2e19242b885130222003c1b4813317fe02ac22486e90d5a2a1c0728b3919aa1b72055c133007e0b94146843909e2145c32485710c86) (q (ReplayFast.packedGroup 6 0x242c6b247338a261be445081f712321ccc28a864d0bc2227c439873311460a4448c8b4891432284399c393073e1d9c3a087330e3e1d7c3b081b10482055c23d83dd13c922860fb88a0913f348c32186210c7e11ec62f8867031630ca1c1c4390a261be415a838303ee0e643168d230c86183461386f79a4619342f084ed113e242c3d486f71005227e691864d0bc2309444f86f7133518b63f084f30a2a190c306862d109d0e0e1cc81f7070521ce47488fb10e5228e433863f12cd228645088a312721cf41488bc2914713cc28a86430c9a2efc2f088a3183e26b21c1c51b0c8618341c180a701ea243c4b48c278fb6393c3eb49698b9e358c4b487ef177f1834727490f8c1a2284316ce4f10b90e0e3e987e7111e13cc4508e7f10b90ad60f581f703f210e41c1862d121e126c0db85050aa606945e2852109d20ad400785130d220edc61382cc92470edc48a490f921e003c41d8e7f107d18b61c1850508722efc2a98c3512461f6c3e98dd308622b6450184770646044c25583c10c5a0b9c3108c7b1599248e27985150c9215c46e98923086130d61cc800e8baf19342f086490ae239021c1c1f903ee141421c85210bae0e0c6138c2f893606dc2a98bc5034a141431d852109d21a441ea867f061a292c1a4841a984f06dc2748b0316fd0e0e28983831059175e21c8bbf0aa6337c12c80b50c7611dc2a9800f07320f5428d83230bad1dde1c583d70eed309651287fe91f723ec0d18d74983f068c1338c671a0d306e11c863e983311ec6f64c1796ee20b260ac4f30a2a190c31083dd18be2fde0c58e7897af1ffc401890b10112f2663384a919551a0e0568e571a31095612a8682978b09545024b498a2e19342f086410b8a08544018bc516921fba5e2c8e50dee327a5e1ce4d0c2219241ce851a969313cc5a48eb08863154c6d9843115b12efe3ea87fd0fd22eb627985170c8619042e785c516df33645a4c1931b892cf637b885c9673274c11a879f1da21bea58dc1531cc529861d08a60944b11ec6554a1d8a6214cc0c04a19943a28645128b19890a32aa589c3a108490ac61d083390562272a566c7d710921e9441087ff0fd60e3c4e94ab58fba21643d588050d5e1fc20a1c15902852a1e1c7882094c30d2459e41278ac2049c6254763871e0e743b149158a0a0db2196c38f0fa10ac619682b10673127c31d42b186720ac466f863b07422ad41c3487589e213cc48a40f98f021cdc11e87488103020407c437986f221d2489c4ef12251e1e1ce878694430c7402e4931836e2eb2450c8a11261285e270838086d304541c341b983720da2489c4f109e6244a504c3e3139b273431e49f98b9e17845f146bf8d7e322a10bc21715b127de273847114d927a611e8db893bf028426b49db99be1b2c34e46d38a161b4a4eac23d0c6525a644787ea9143267c51088a112d2274e0ab8eb08cf7149c33d880e939f13cc0d48e2c939b0d6c5c84967911e259a4d9cd4d136607a24e5c6e907a1271e043809e937714242a349b9869e0ef24dbc1bd175925fe71f85f083cf0ca41ea40bd88e60622035c1e7017a01aa4abc6e907a90cde19b832b00e1253e6888086928714244864927871e3a42486c2570a9105060a0845c84a30944038472b871e0e7439548e5871e368a360c1250d810a5e14b830a8bbb359c2ee8d74884b154c21248cd9a9a07a2303c60715f91b9e293867a86971b0c37342018696080237cc8e5119a1be440887b716f61e72485c64119c6190c3108a09183636e2484c085013d1be640b800f119a1be43248811021215dc11280e508ea38ec40a48cd8212003c4e7890b09e6239446681a91d0e224469380e513ba0d8c10a48e583ee15de3fb81090f9e224c40b8d650c9a178411e85cb08ee11fc23d8c6703461e744098def1029042640c806180c204242bb838b101e0e7447282e88aef224c3e7810900c2348c32187e5048215dc23b890d1212203a486c5cf0f3a358c73d815701ea054c40a8b891019242619985e691cb049c72d410980c22394449880f001e04241c587f7021a046472d48e58f9e003c40d87e511ca1fda1c1c0a706920e0c6a4490385ce3522472ccdd0c8619342e785e11cf6062c6ba48c182322d421c1c3b901820e1c1c182b31b6901b61ce806c8daf054c60b428588f631ea030c00f101a01844f189cd13be24244ab84f904821b5c2ea82848daf197c2a085f71b7211dc4ea88d713b50a1612084f91ac639ec07a8153014e2e244dd89db068236e41ee8c570cb1018640688e5121a003c030838b071e240c36b828513711b5e12084ed0dae175432f85410bee36e423b88c08daf358c07a80a70dad240e1c58285120524361c5838f129e0a160538d4905163574142838680c30e2c4ac89cb073a0184724875a91cb1f94472889291cf0fcc3a148e58f9e205c120857708ee348c3208ce309da3b4c6dc88c19026235c40a4893801e206a447c241036213b466e86430c82173c2e28e7b03260782030c90b13060e3c37c89bd0c86029c2e780608df3145c6b284f312151bde0d18c6682130424477810913f22502084c109046a34544854429885235a20b3ce0302cd1bd60ab8c328a8f39b42a346f38aa622c40b24425884a1512378c4771ba51bbe2a5810f02591ba6032806f02551b8e71c869c8dc3127c2a546dd9636) (ReplayFast.packedGroup 6 0x2142219c88d12aa27645bf81a31c1230b220cc2b50e96268417f82a7088225f21dac1dd056a02344018419076a144c48985150c8620941a0864b0b26190430085c50bf202b417f844908662dfc04b891f0cf510ce08482a71145106604681dd056a244c28a88030c9215c422288511db221621dac7570f061df41488074801b02340ee82b5001a244c28a8641102a10cc41f400d811a077415a89130a2a200c3208ce3045e13a4222800d13d627bc1ca89f108ea29b44f3400d811a077415a89130a2a200c222864119c608bc274800d0f061e241ca878d08ea29b43b9400d811a077415a89130a2a200c22286410b8a338c76b83b5001a046441f832f07a10ed611784e90a260ed4428885908ea0e54536885c83bb02343ed808d0a3606d632185bb0f86038e6b78d1a811b1064071808d12160ad448985150c9215c40ee8453087a06d448985150c92185c474445383ba242c15a89130a2a192430b86430c4202340718473087a23a44828907178e0dce0a985b483bb242c15a89130a2a192430b86430c1a023428980e3076e07743e78e4f168224920eec9130df239fc22941b5920a21ac01e8906811b144c07183b70832337432481b512160ad404686fb03ba209c472882283bb337432585930c8218042e286490c2e190c2fc84f3018e0774512837310ae20c441e86f30fd90dce66e86410b8a274c76b872283bb0d043c28ed7015a25b41b98b7f012e247a063c34109e60772046c90b018e0ad40da851301c60edc37d8cdd045e11cc3248617030202340a98707104e25944114707815a1c4c01f870e8df723c440940c792160ad40da851301c61122062c64119c6190c310800f00c2206c4988812813b2d6c3db408d88e616d404e80c51b92031c0468017128906d621e8419036a242c15a8cdd0c82171427980e3167219ec37d8acd0dce20ea37dc513076e3a9c1468b4108da13a43f4882d0a4e089c54c82cd1a720ae233dc67b00c106d6485841919ba190c2e7851301c60edc117846f1d160624528805b09d208bc46987e9105a1d8c5bf40e38832038c48582b5122614543248571088a06d42f5c7d90f2e00f43ee41b5888a242c15a89130a2a1924071822f08ea11043ec87dd0b5a1f5a071c0e30e0e038c20c81b5088a110415a8cdd0c9215c42f58823104e00f43cf45eb845e11d44138823104216b623c8d3e8527052c2d685ea836b038c66e86430b7629f43dc40e388321cb415a80e3088a337432485710e261c3c01e89650df6054c50840e38e5a0ad415f844111e2211c1a08cdd0c8613cc1ee8ea7052618e41b181b50366038a396c34111f210e4220890f0e5a2e3c3bd490f87c62e4437e48f98872337432185bb14fa1f04478ccdd0c92185c279848688332ee428a86430c1a243c20c88ef1c9e23dc21788ef11e22ee428a86490c2e23e401f843d11f910662898911056a08120eec3e300520a9c20c81dd05fd24464888800923f32341b24911977214543248617090d243e21c84451002294c402490b8a26081247dc3e316c1121e1f184871bd10036388800d0fdd038e28a864b0b26190430080ad06e6038c13b8dcc90db2444743886c914727ac3c18ed712d51a0e42587ab03a21f12219c6010b8a200c3888851104a02b415383730d0612fc119823d0866217423b88a28ce319c425c48e98fba1f4401f87d891cb15c430b8479007e2ffc3cf48a38aa6152a450c25b1519114e4968929125600fc488400d88a6003244fc5531309226e2838b128df3144c37c40618a26018243ac507084921ce292864e842f135410b41338a4604ca05cc22901711ade2838de48d53154c4a146038a4e1aa227fc4ff0c05087e10f86b68d432f04350403f89f600fa3b3c5530bad1d863da87c5144a1f223a0c55d17311b661c7839d0e810d2e26986d8856b07e421a82b50ec218b41a545ef88ea17ba316c22f08ea13a45368b7f105a1d9c3b1434b856a08bc0dc876116fe07dc0f5842f0a260d2c3164871973e33ca1a5c50b08ea06dc0d28527045e13a44c2856310e20d2c00583a180b600e4592434b8a16149c04f834b003202140418c0500de292c67983a1096a05bc185487188ea149c1a480a70ec6138c060805b007233cc37bc4b5062518b648c85170c82338c37b8b7f045e18b45eb87670ec61f4c4198a2510711d9e23a875e8ec739dc04f4761856a08bc50881b902d11d7e02d81888e67082c3f3421789c2085c1df46f79232144c3b188e5072232a44f48744856b10bc21a81f903d60ad235fc439076d18b63b1880510b21f74430848919550e4e1ee821507070d642b642b587060ad46458513109610e437c8e7f10b10e0e0fb82b5070621041c981a50936154c5e28071066a1d8c43a85150c9a17842898a0504662014134843902320edc1eb43938ec6141428983930863245462984308727282c4c9891f12ba274c44d4383856a144c21c86f90732210415a86bf0a2a190c2e78393070606dc55a43938b9e089c55a4383856a173c282852109d207645818c2f15690ad60f582b486870e641c789bc856b07e41c184390a261be415a873307260d0c0fb89190a2a1bdc3ed86490ae211ec48588f717fe21c229fcbc919b61ea21a1c5130df20e4c316417999b6068c191826704660d0c0a984510a7e05e21c9c91907260e7c3b3875f0ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec3cd87ff0d661ed214dc09905d20a6c3fe801313ee13cc28b86490c82185c6718805060620241f587fb1b7218a46a4823301620bbc10f42ff87d618a214dc09905d213cc3ff82151cfe1be41ae83630c7a10620e7c3a51681026600681f90131065e27985170c86173c74587e8818f31ec0cb84508133073c04c829b018e0ac61cc838f1195031e21680c68537026427985170c8616ec0eec35f1a3502660e78099085e031e27985170c821804324861708821ee43db80c70f8102660e7835503ba003417f829b085e13cc28b86430b76346c692809906ae0dca14dc3ad085a0a6c76d832f0561026604c802f07fe0d821b9c4f30a2e190430086490c2e209c40b80c710a50d5e27981e38a2e19242b881e286ab1ef40e784f30a2e190c2dd8d1b0c8210bc41e83e306b62d8217fc43d039f0bfc0e78355071e233a1aac4f306b9073e0e78a8685ff0774006835506ae1efc27985170c8619241ee8ea7051a0dcc1ac87610f8a315c2a982ff0f6611d41148b2d1a7e131c2cd43738c421574199846d0ce22dc21abc4db09e6145c32185bb1a3634940d4837306ae212c512835b109e1e9401485530bae14146a3435789e6145c3208ce30d2e1574199846d06ad0dce27984db0a2e190c2dd8d1b1a4a00bc0b5809906c30d6c5c883e707d200ea1abc6070d9a213a1aac7bd09b620ea17fc4f30a2e19242b8879503c711f45ff41dd83c6110421784f30a2e190430086490c2e0772174c43d03c7078c15ac1f900190ac615e82e483c713cc28b86430ffe08541b181e2852713cc28b84530c81078e5e887b483bb1fdc3fc80c71001003600681dd0e21003600681dd0dfd0036006838b09e6078c0ee82930a2e190c32085cf19c60ac415a86af0e161c0438486f316821c5c4f48712856b110438e42b189e60d7438641e3801a144c0ee81e308820ba20f1c1dd03c608bc274800d0e1613cc28b86430c921c341ee821506aa315c23a8a6d0e021d0438b8e3b0e250a4e0ee870283c700340ee86fd09e6145c32185bb0352346c0e78e5d0a260ba4216835700521c3a0e7c4f30a2e190c2dd81cf1a3507761ce800c839f0d8410a40d589e6145c32085c5036208d40f180d51b1506d62928be481c7109c1c4408d89a62b62006c08d0fb606d4217808d01c600340e741b5811a038c00681b5056a073e0e7851b0c9215c42f541cf811a1f320dac51b0c861ec43eb81d10f2d038e21e808d0a361114321860d0fae393c3e7400d811a077448582b5001a004c07184730fb21f746e088ec81c702340ee890b056a038c00681c702d60d9c28d86430c92183430b8571036a1f643eb87d30aa613bc1f18e4d0192352414982e7039e24f20eec90b01c602342ae81b58b661f4a071c08d0fa9031604d8bf0816b317c0c7863e811b0034279808d0a2a190c2dd80b5018a06d407187c3056a07741da883e83bb13cc28a864d0bc219242b888590a7e21720dac0c5011a02d400681b5056a20fc274801309e614543208ce30c86173c42c82b108ea3a2c53681dc856313cc28a864119c62164316885d072a21420eec96b072a25c205ac08d001a06d406281dd09e614543208ce30dce157423683330c0e217466f8db3016a09620eec08d107d06d6279808d036a14520bcc94f013d0316401808d89e60034046890b056a031428a86490ae205e415881dd05fe289442b803d0f5d0c0e2798487100105e6062890b056a0234006851308e60ac40bc82ff144a215c1b988ec8563031448582b5001a201440082b10ff507760ee8303076b18ec19c83190dd236ca181c83d105a0ac6481831e83bb210431d833908e2019418c8a2082f3004c217847309ce29b42208302818b10f4046c4f3018a077428a86490ae202341da82b50ffe212c3d2803d108d023627981dd0a2a19342f086490ae2190c31085b10c1a1904062800d1c9e393437c828d011a136c1c981b108320ad421982b105fe28943d781790fe910ce41e87a3007a210220cc7610d02226c3de408d89e6077428a8643018a003404682b50c96183472785ad0df1023627985150c8616ec04687b483bb07741da82b5083216a43ff441983ba0ed415a800d107620bc22286e70cc5077627981dd1cfe111433d41dd89e61454321860d1c9e136c5ae40c583ba031421982b50b26106450c8a25109d10662c98433056a144c224859308660ad4062800d10760ac620c82b08b2710cc15a80c503ba164c2d4c8471632213a2c9c5a9086703141daccdd0c8616ec72e8d1b0f7d0aae2898448818b077466e8649001a004c2798e7f0b260ad4062844508ea0ed466e864908ea13a40098a6d08650a4e019847912ca35ec20a813b05260aaa2c9c4db19ba13cc73f864900261edc23a84450f8a34fc23c84390f81136e66e864109e6114a0eec7ff001a004c27984db056a164c325846f088a145432186490c1a34fc72781dc8c97201460a88088b27136c00684f30b260ad422285ad8d120ac43fe45939cfe003a26dc4f30a2a19043da845383520e4a181c3b9105a0c0c6da8d488867210441e84750b5910660348338876b0bfc51284db1a7d0bfe4308b1910a507766728982811b1acc3cd400d811a1f6c0468825001a07741da82b51226023428a86410c02106438889130a2a190430085c50a2602b476b82ff08820edc21e8433054e) (q (ReplayFast.packedGroup 6 0x340a5c83716ee0a2c3a9864e81c3096c08480b1151a0fcc229802b0382058420f819500120a04161402b821202c412d82f30c9e0e6441b401f8a7e07e40fd81f703ae075427481c703720bbc015825b021202c454682c3083a108c4e384e3000a007c01a80e104b604240588a8d05de0b0c20e8423138e00d404384e30016052c0d98aa104030d2441b41b3821202c412d82ef06fa331426d80a70ea5052e708883681c3003412d810905de02c416182a3151a002c708846706a606241008cf106fe0e64191814a8057075c0dc81d509d2071c0d2802b103211f429382ef001606cc191833509120b540708e3308ea0f340c4803508321d4c2cc86dd031a0062070c47d170e24240708035076a1d4c28588db106d0ed659983b50dba05cc3d642d58f161e3c3bf879305aa28f2244c2ef106e2d1c6db83aa85ab0a443bf41b38a4e0b3420e85a9040100ae00680e507e615dc29382ef08ce12241008323079a00ac01a8d4a80570034072857708fa0bbc6dd8399036600ac5cd802515f506ce0a582a3003206cc0c68c9c836706345af414b8a3619042e286490bda0b543848b33076a1b742be81730b1221bc2d584f30ad2052c0d9818f03c1080618982cd061600d41008a808ac713a40eb84888a7f07ec0fb81f90ac613a433882270a7d19c63aa83b904b602c4327cc71031a32621bec25b01620df223cc86705220de44ba872f10ce33345ea839f16390b0e32782c308f1198e7268ccd0f05193e6588b63059632d2325c00d106d18b63a984268c030e2443488368be31fec3e98eb10fcd0b0e16882c316c917ae2e787328b8311141db402d91fe1d3c442802d1315114e48d84528b67019425145b196da32dc1678cbe82c3058456a43d18b420b841e845ad869e365a2d4c531079d168619784670625166e2b184888a7f14fc4214593801a210a29fc4890019136e1868d0505491226291864e884f32f45b482c919750df62138b68856f301403782b686d31a9c1be83688207040c602447d8182060c10e447996d20b1465d43f987f2114a157c2af0da9114e1788ad488670e743bc43859c2220b216fc38505be0e22216c2f1155d109e65e82cf19690dd620e83748833142c04f86c3138e020c20e8388854b106415282c5059e32e220cccb316c60b2465843e98a460fcc100c34d040200721f3c71d07361c9a1dacb93165e2e5a016c0ad00590a965b282c116cd09c6152827087272d141618b4286e711a4593436b8072271a1b0c1290d350cb65ee80cf184500661968b4a80170064005809e865b31e41628c808043008c01084d6854b0a94196435d88f62e321abc4f716b10d5621f800e865b28dc4f0430388f2351217fc291068234da177c03902de006404f427184e2277205dc50f074a02ec46d42e98a120db2172c5a10a2d0ad62848dd283c718343108e4d181631ea0cbc4ed013311ec56e40678d52126c348836b00e100a65bb868e801b00a43ed8029001a065c0338099074a1f4c6a48e0705ce21d43f0842f09da389431085f10fb1026600681f900521f3404c82b50fba1f443cb84f103c50266014806701320cb428d8649088210bc30b88e90f9d0266014806709ce065c0068741018e10ac48c85170c821f443d887cb0fb20d0404c42b5887a019a063ce210d99019e00681f900ce00a43eb4067801a00a40cb8067074a1f4c5a08e0710ea031c3d8826b9d0e1e5a063c47500261f743f08ca31d49019e0cb8029001a031c03386430c9a18342f08e4d051a0a443e783ad065e0b942228439057a21dc08c87cd0f2e09ac34140c78052031c27887d0818f00a40cb84750a2e0854321828d0c420a443e78ecf018d065e01487d481330f8c6e840678a2e13c443688aa8053065c033802909e6145c324864d0ae2178404c82b50f520ba459e8858856b10f415a42e98b82216215ac2b500ce00a43e1884905373a1c3d441cf848217da033c2b50052019c04c8197175a1fbc27985170c82338c27382290e8227dc42c885d09062bf20cbc029107d0266014880280cf00a4401883f09e6145c32685e10c86173c42480670fde025e11a8cd90316099a033c4f30a2e1f0c0d48d270d3e19042e28ce3045217bc1b1807510662144033885d012b2bf40cd8d0880cf154c24d88b100e100a600680990536073c0148067074a13cc28b864119c6025460483570f5e19f443a40958d4621d40cb40678052073c14d884106ae1e8a014c00d03f2003404c806708ea004c0e784f30536145c3208ce30c86173c04a89f70052025c6048e8b0fe900a600680990536073c0338095002627dc27985170c82338c32185bb05d230243e486ab0352346c41c835f06b60d246a48b9100520bbc1ec88570c521b4a174c00d01320a6c0e78067012a004c4fb819789e6145c3208ce310c2122457e409588ea004c04a8196812f13cc28b86430b9e3a2c3f8409589ce13cc28b86430c4216ec28988410f7a20b402f8e331a360d242b180970a0e352404a8bb105ce0bbc723801d05fe20f2033c00d03f2073c14d8099001a0ba41d2806709e6145c3208ce30606212c604884e860713cc28b864107260d740d4876080cf11d40098a6d19be019c43a41cf887a003404c81cf001a07e4174c7bd052620ea14dc00d03f20a6c17484f30a2e192430b842f06050ba627985170c86) (ReplayFast.packedGroup 6 0x2ae0068854812f07dc041800d011307ec4034085885e007a041c1fb0106217c04181f7010a007c2178bd50a2e190c32685cf0bc202244b989b1012e24f2044c1f7003e10bc5ea85170c86173c041808504b611044a383ed08ca0384044821b0b9611dc6ff81530fe233643ee40898a2e19042e289a311fa25247118241036207842098191192d020e0fd808310c607dc0fd80850106007c220842f128e07e4044897504b60fb423280e1015608bc05e8301188201bc049883681571eb40d18c2116aa325c1648818811325d41f684650e9e269447f894b0bee06c432d85c91a32262c4ca89a905e63102041c083011207dc00f842f17aa145c32685e10c86173c04283ed08ca251c0a0822f017a02ac1808153188201bc0498cec828302c40a04083811207dc0fd801f085e0214220894703f2020c5ea85170c9a17843208ce30c9215c462683ed053e0a6435d818b17fe22ec0a5418b8ea217dc3d3414b834635d43f3408387da1194070852309d200e404f836b0162020c2888e110b9611dc6ff838702a60e2c2f8408983ee20240fb808503a61fea042c1fb0296217c0a5886103ee07e400f894707da06dc67c814b085e03943d58b7f007206dc11380850316172a042cb7f17aa145c044864d0bc200e40db822708ee12cc34c8085043a08cc0cf8266811300e46268195011202146ce87fa8297007c4a38b7f007207dc1f681b719f20394626842f03f607e40a581d9032a02240428d9d142507660fb81fb003e10bc4a380e516fe0fb40db8cf902960764100824517fe18ac6718afd0fbd09160fb81fb003e10bc4a380e516fe0fb40db8cf902961eb2100c47f10a907660fb81fb003e10bc4a380e516fe0fb40db8cf90296201a0c5c233121208720a5c039189a2f5428b864d0bc2052c404818b036e089c042821d046605020cac00b0039052e01c81b7044e31340ca8bd50296145c32685e1007206dc113847708fe12cc34c8085043a08cc13381a30f4d052e01c81b7044e31340a581958b9608cc10e808503170a6400e414b88fe200200fc14b03ee007c00681fb0b3a06545088153031628bc5158a23135e24ec51984f513a9062e0fb81fb0296007c0ca8a1102a600342ce818b146228b4513893f186613f43118609090d062e0fb81fb0296007c0ca8a1102a600342ce818b03b20804122825f847a1f7a122c4f50c66216a100c935145213e44ea41d9943e286c49783e3181234c473c418b801a26ac4d288ff03aa196432e86210ae22f1c0c584ac83ab09142fb4195801a217c006886302ce003442a885b0fbe1eb46048d0b0079059e00688068283099c0d187ae803f059c0a581f703f6007c0a0885510c625d4234822f10be13d42fb86590b9e06543f98e8b0fbd0656306899d07b607646664141803e11a41178167029607dc5ea81410a2e190c320860d0b9e06540ea87f51d161f820eac99f03aa0f6c1c18ccc832b269c4b78e8b126d05060a5816703ee05040ca847f0162172a0cac1f70296059c0a083790906172a0a0c1f903ee05040ca8201043708e411e88ea8403122c2e5419591fa2524711847714f6264a0a0c78512da0654499401f83f6059c0a5801f03ee07e40a041d991fe2fbc4a541d5929a06c44804195873a223a0a0c195106e210c23382f3065e01742d98140832b06540e9884f10ae01d4422828d1b3d074e05881bb8b9606ce23b8a7a832b2f540ca85170c86193430685cf0bc2213c3fd87d312c2215c6df8be30f5d06563fd87d30fce1c2406a888e82cf03940b341158182301408a821c82cf007c0fc81fb03ee2dfc0db822709d2166c19781671212301410e8d0300c601bc318868507a1059e01c80350b41052e21c801e822f086c12f81078436044c681401f83f6007c22440e19b6a2a2c22c40ab88d216d2015cb211705007e0fb81fb00562dfc12d801f0a7e07e427480b1151a038408384e103a6045c25a846709d202ac325411783ee07ec0fc853f003e00ac070810709be0edc08b8b29106e36ac0538d991ab1045e0fb81fb03f214fc00f802b01c2041c0e984e116fe096c0588a8d076e142c2748421022e052c328803701e6096c0b387f310be218c42d8c910f59052e08480b104b616c408fc85f10c611ec42d4117876e36ac41b410796fe096c0588a8d076e13a41ba81070402106a083c50b1652137430040e1876e142c5bf80b1001a038427081a7020e0e2c6d58389015238343e9410796fe0edc05880e108422dfc0d3800d07e602c41db8dab1bb6054c1c5851b0bd6190a070c38b001a0fcc5bf825b151a142c27481d909c60ddc1a685390a660d2455c810701c20f5408c81038d921fea070c3c9022e1a42015c01f0a7e07dc0fd81f9005502ae05584b48057075c0ea84e905de0edc015825b021202c45468375054a0f1c25a8563001a0bec6a4883680570edc58281d703aa13a429381a508fa0dd401580e1000e1062070c50b01c213741c440e18a4e142c2718b2906923664081402b83ae07540d28527076e2c1417784e907d200d423386f6803f14fc0fb81fb03f2007c5bf80e103a600ac00680b104b6052a015c4df09aa138408480b104b613a42338e2b0056062402d81bb032a047c21082c2832b13541828b07142e18b2015c46704b602c4546802b08bd03865bf825b016213a40ec822f01c2))) (q (ReplayFast.packedGroup 6 0x77c0fc8b5086c3057408b41f9824607e219cc15306710d062a9834086a7004c118434d8a12067a1a0c6a90a1203042a241638a12125c21c8162822b15742848114867311dc746431f87e61ad2186ca9104721b5a17dc15315210bd60d48c6705df063468442d59d0e1e8215bcc9f124e3a1c395414387ee050a152c3f719a102de11488f480d702dc03541c387da187a0a1c1c302850a8e70f83aa851705741d442618bce11dc69f425f871e33a212bc6991371093e0de88cd043909162878d60846b0e64138422781d20f5210dc2c91391022e0458e8e841b09cc29d420182a625920fdc12306c107e6094849083d71554125827519fa12dc33f41d985e62e2c620806f012506e63a1815b82b616b202ac055159106de0908125092106d6179898f188216cc18c805c83630b841d841a58272053a0cac0eb04c1062e2ae8e8082f30e641ce875a82cf142412b854682c70fcc21440e381821172000c27b000238ba060c49900e102166d58507069218dc24f86b7063a3a22016c341103900ae2a98db301e20f3a00fc55500de093c370400b83d600b421b81b503f2002c053801f03f2002c2748163036e0d24595802d0a0a149c06088710a0a038c31d400b8056007c0058843005a10e4491400b805627f40b181b7044e059c582802d09d2149c00f850500160d4c27183f3113e02120b3cb7f02c700b421b81eb0056007c0b1816703ee210c66f80a7022609620b3c195003e058c2a981f7005a18ec24b8455005614844c281d882c700b421b816280cf387c03341638056210c01681eb003e14140fc81f7086206d2016c1fb0059025e1508d92805b07ac01640358d220c3a016c167044e149c274801f157e007c01685070362059c0db82270a4e13a401a81f908ea2dfc04b81b9001605e41fe8b2b06920e8204bcdab02ba025a01ac1f9005606c4016801f02ce089c2748201036e089c2748b7f0372002c0d2818a805b007c0b38227005613a4016847514da210a016c02b108607e400f855303ee00ac1068167036e089c10d847d160a062c5c386f312120edc01c8035065e0c346d982e705d6046424f81630a9600b4119885504d2176c310885b1c8e217a10dcb7f02cd083601584e902ce089c00f82018092210a0d8c167044e007c4fb81b083b32654507895f124222747598a0c82cf059c0f5801e83af0c3c6c483d483a70eb422441b5805620da0d8c02b108506961a483fd1655059e0fb802b03d6059c0d2884319be09640878b5082cf00ac42181a503d600ac0fb8167011220da0d2c1f703f207ac0158843034a17045a041a58aa620dc0d2808904560cbc6d986e9093e1bba0d2c55306da159c2698ec502c9067e1d68424832b00ac4fe418b960a02120b3c33919be01bc12c402b83f213a401581f703d60034234801f045e29b470d818900b6059c60b86ba82cf0e14006414b91b22f2a0a0c31d012502ae0558eb4823b007417a86c4822b123c2a24111865e1122086c4f109de208a084cd7b18260c7a070c28d0646343206ac47f17fd034e25580cd8646078a05ec6a9056a35e404940ab89ba363204fcdab1059020e6ef808719b100ae04f81f703d6003400f8083005619a4416409f83ee07ac006801f010602362318551091e35aa041c1eb03ee0034015801f03f2020c2748553001a144c02481d7011202341c5852d0e8a0e4436c80d50e11023600680890fce1f4c3fd87091d622c3c11a81b102a6383406680d313f61e82044c3971b2e0f7c046408383ee07ac006802b0fd21ff43ea8841046a020a015c4e9003e089c015804988ce29b2015c227003e13a402481b7044e00ac119821d16fe07e44848dd5105900ae015884101071f542798be70f4500ae0fb87fc803f007c21e81f7010600ac05840838106007c0fd80ab011206d441b4089815602240fd8862811307ec05587df011207ec01580ab003e020c05e87f310b6027c3d640bd83f61fcc46084f9080e11dc53d88368157007c041855d03ee00342918bbb003e0224015843501561f843fa884f0f5e215c3728b750c8627e432640ab803e020c04488c10219022605581f7011102ae0fb880903ee1f340fb802b001a1f8c055820d01ea39ec0a98b890ff502ae2768d5e813f055c0cf85cc810f054c07a8b888107007c222802b010607e40fd81f70eaa042412d84790772193a015c01f087a007c373802b16fe089c00f846f031200d405e80e5010606dc0d2852703f207ec0fb84e90016242404f83fd043a021c288844507720da2015c08303f207dc05580e1036e089c25281b9005503860558227003e13a425886ea8157007c37381fb03ee007c0558592810b2e1c042873e8157089c27489c514f620b204bcd03020e1cfa042c163020d020e21a801f83f607dc041800d10be07dc00f825b03f6020c0068975010a12742ce81670342326a00fc1fb03ee020c0068863012e110400f409796fe06dc11381f7010607e40fd8085012e00e405540bd82b22842055c00d12120874681823302a602ac2fb86590c422f1c42d4097810607dc00681fb012e097c00f8b7f03f2002c11381b9010607dc00681fb010a167424e81b7022a038468e80bd09ba134401a8909180a087415b806f021e0edc3a9811d078631745c28c3901a61db2070c00d0b3a2e1c4848035015613d45c683230221) (q (ReplayFast.packedGroup 6 0x3ee07d8db282ab05545e3416382c6125c2988e50843b11dc0fdc3ed131d07e6007898280f3016403c41f189ae23640b98be0837f06fc1fd41eb85d6024a02ec46700ca0bb4194805c83c70c8c17385f4830f061c66641d78c8e33320c3c1870c25038e23a8dbb05e6343402c817d0512038a0c3c5fd06c9056e54081f1062104ce1798d0d1b7605840048d4a824f13b44c641078a460c7a07dc6a90d21034e19a8059122d025e02d829d15fd005623d80d2800b001400a8096819b363469d80708183012c12e40b185e20a5a046c2f308ce1472041c47b1b720d74066865880c301b439040478abe0ac200fc00b003e0034030808d0162030404184f30a2e3a1c32186490c1a15c402387ab06da119c17980fb020a0a3466687a68107023400f800d0162020c0838bad0fcd041e00f87fa810713cc28b86430b9e02243fe80830fd103ee6868323036612aa060c0c1016213cc00f80610a2e19242b8808d001a1ed43dd87c508ce0bcc05c81050f2a1f0466d80e100e9030605884f3003e00343da87b30a2e190c2e780830f75011e233822902ba061c02d805907f2011c34386a1020e095406082ed08b902c604687d3003e003404487d4811b007c0068061011a02c407d801f001a039474384f30a2e19342f086410b8a049c3cd40fb89e6145c32685e10c82338c3da87c90f8a319c57e8395034611dc3e08def0f2902c600f808d0f623a1c00680e50f2d0236030813302b6007c27985170c9a178432085c50c86173c00680b1011a075c04180fa83af0bd43fa408d89e6145c3208ce310121f8c0468ea882b701840ad8d650fc1056e32685e102b6007c05887dd0342099a0adc01f0f9904ce00f858d0a2e190c32085cf0b8a04cc0ad8b6f0f65056e00688c9116e189445f837501ea2aaa099c01f001a229c45a88a50472172c23b8a7b1159049e17a87ae811b0fcc1ba4061803e00340308461011a20b207dcb6f0fcd018607d882d003e03ec00682f30eca2f5428b864119c6190c2e780610172049c00689990faa020c3fa4127803e003409387d503662bf2093c01f0ff903ee00f800d024e2f5407d412786661574233848d097103ee00f800d0aba0ccc030809f0a2e1904671801f001a119c3fd87d30c0e20e204fce210666157423382f303f23434187803700b205f425c8b890d8a03ec248406180c2007c006809f08c220b204fc061108a01841b587a28133119c1798d0d1c7a39d2030c01f001a0db4199855d08ce0bcc0eb8d0c803f002c00f809f00c2026423a822503fa07ac5934099813e0264093813280c3027c030884482671ef404fc01f02b604cc00f815b055a0b5404f415b813e026403082930fc104ce267846a813f018404f801e818b11dc0f1409f8f920ab43dd401f8132027c149801f0fa9027e3de801f813e007c267822d08ea026403080c509e604cc28b86490de234fa099c7f503fa274438b839d1a5503163e581fd0dfe0e74062409f803e08b42b08ceb099e11d41308e190f7634ec36586a4803f026400f809f024f09ac0d48c290f45027e3de801f9c7202641ee83ff013e007c7438127139a1e5a00fc09f0ac238e404c83dd08960ffc099821d0a361eec32186210d9619ac00f809305ce0bac226869d1c6d04ce71c809f066604cc1be409f80c207ec3e440998132027c0ad81df8fb613cc0ef8b8082b708b40ad855504960a6c0ad882d0aaa0ac611681f88537056c04487e70fa613cc0fe828b80da1c220adc22d08ea018441c8e1f06e6060402d815a813f027c3e1424b84960a2a04fc09f0f79098603087c8813f0184130409980c2026414d82b11d0e1ebc04f8e87060e225204fc06105620a6c74387af0f523a1c1b1809f0be50d8e2338e870f4236ac179810512261fa441e8d2b056f0d8c03a42b18f7a0a6e030829b1d0e1ebc3d080890f51049e1c58875056e049c444429b80c21f0c130c7c901121eea10ec38b10ea0adc09382b083f73a1c3d7409980c202643de829b105a1184422409987fe018471c836d06662ddc1be809910ba04ce0fd8db281330ccc23682f31a1a111473a4061801635940998099045a192423a8e3b00c208741308840843b149c11684751c2a2cc469f805908ee179c1958a99049213345238003043901861308099045a35943248475026638ec321860d108208b423a83ff1a7e11dc2f383311c9e0182130c133013208b46b2864908ea38ec32185bb04c207f41b44261845a11d419982608267002c09987c31aca190c2dd87db1a36077e0fe8d6e813304cc0ef800b1aca190c31080990f521eac1ee8bf7181d02666b286430c1a13b45bd87c30f8a0f7404c80c883bf002c1bb846d06660dfc23b81de86ff0ccc23681331aca190c0f1829b0f850df6199867881730bcc22d80b886f305746c089631b9e0922099c13306ef098c5ce436b96f61ef20fcc8730996365a099c1f90ac208b46758d97026607f43e987bb139e1c221b4c7c50fba1cec68d41f983f204cc1b483f306f20dac1ba837686f304cc2338ad10996365c1b643778f322dec3d943759aca190c2e78e231cf611dc0a98dda86d30da409984670a7a2b4426481b506db0b543dd436982660dac1ff836d1a4a3a1c6a383690b221e621b6c7c10f6616443e2436b8f2e2dec3d841f988ce38840fc436988ce1eac33e81f98666) (ReplayFast.packedGroup 6 0x20ec23a81f31c2e281c0c4815300b600c441e8965107e06fc2d6403188ea07d44218841002e20b421c87550a36190c324860d0c4200c441f8ea51c9a34fc2288845051a11dc17385f505122b0c049403188ea20b405c803080531ff40fa88431082005c4168525001607cc3de80a5107601d4743883d0f46143421c84750312030440787550772016c1848b5f15a600a41408ca0814b07d442184410eaa0ee4059819918dd028e02f81f51086210400b882d03461e8c0dc842f140e20fc100883c802f005c028c00b0f79005e00b883d00a21e8c009881f09f608a43f481ab0a66000441d80a3088e210c15b8d26814701443d18533000220ec11487e90356005c41e83db0026207c27d82ff101d01d641684ef0d1612bc03a80e1107d014602881f5108501460288017107a13bc28b8e870c9220ec2b8807b013b10f4420407b905a00f45ff821d107d005e00b805183da1ff200bc0170f4608a43f485330a72004c131842f086e20ec4218435087221044da851b0c86192430686210ae200c441f83dd18363934422828d03c611dc7284031905a0bcc6b4810508ee211421d85ca802f002c21b87bd10863a1c217883a800310fc000835d09ce0e34535400188e60004009835d09ce14ea000c441002e0fb421f8001076e07f40f9800c800310bc220801707da10fc21e835d08e6139c000803119fe0b5c24e800d0a2e190467180510a8207cc3a98199191d014600580db03e6347c4e88c0c806310bc00b840b07e20fb421e8031001a26ec0b3825302d204b4503849f063a0c642db403189ce0f12000c01709a211dc2a2801707da0fc4239800102fe0624114816880030304217801707da110421e823504e20fbc15c840b00160d7423984e700b61ab403d82cd05fa14ec116817d001a0a6c0f98d1f0032098409e8bcf18062ff45fa80330001005e21f8441087a10bc1ae847302d6139c1ff86291a3a0a64060853b002608b41148c83013a005c0e1817d060201641828031001a1a3c5de801d00f6014405280a3046a002c0f98d1f04c2086a052c16700e1028e24e82d70a2e190467180a3068625dc33a825e8147335c6368ccf19a609ec5c28c8f059234ba028c53b045a003400982ba8063139c239835d0a7610fc1c64017813a347421784e708e60d7429d8229045a030421f843d00160ffc00b8051040a028c07880a503720f5417c83bd09a600c2052cd1d09ce11cc1ae853b0016014421f822d040a027400b80a301e20e2c21e83d506460be405284b308ee20dc28d86490ae212ac41a40a5845a0c82051c00b09ce11cc1ae853b045a081406980c107a604840384031814600c412d40a3801a152424e89750b3a318c64d8bab034a31ca028c44109ce11cc1ae853b002610fc15d84e708e60d7429d8013087e110421e805100d707cc3a9405183b605fc0a98d1d085e030414c8629087e002c0b584e707fe07cc68f805101a20a4c0df801d00f601ac0518ba7031a2e82051c0a51676028c60e40a5829e30b45af80cf0149034626b82ed179d014609b801d00d601445cd8139174101460288139167630745e780a3819e0152028cb4b065a015200bc4e708e60d7429d843d0146076c21f8d1d002606c422089b5045a05fc0a9842f19060304005816b07fe07cc68f812f02620a240688017026e06fc02840d1845a07cc0978d1f087e347400981b1053218a4273801d00d603443854131888226d40bf8153018210bc005816b07fe086c0988292814710fc273847306ba14ec06080a3026306e441640a3845a164a04ec4e708e60d7429d8229045a004c060843f088210f4217800b02d60ffc04e817f02a6028c0b48017026e2bcc0988321801a0e32098c131057707cc1db413183b601bc032800b057604c44da81f300a3030c149805109ae0bb60a78bea857701bc34883ce85271cec0488ebd12ca35c2051c2ed0bb212ca04ec06f00ca3474217844109ce11cc1ae853b0026320c06082990c5210fc21e800b02d60ffc0e1817d060a0c841b081f31a3e1a3c5de80a30eee0f3c00e806b05260aec10d873b1d7a027441f8bd90eb9086e5e78c0717fa2c4410d8bdc85771d6404882bb16210d86114822d001a01bc0f5883686433474182830109ce11cc1ae853b0882070c037842f0026320c114843f087a0e2c0d881eb06420f5408c822d06c208cc081883686c312741168e6d0a12192a1aec5230a4210bc21e849d1a81047607f811c865315841128d94863f397400f809085eb13f427a893e853b109c17a829c8623022423a8553099614dc26383bf0a92044c06680590b4a0612183c00b0f8507c62778bb70dc9052e0f8814a85eb0b4c1658cb882e319546b6415d87da18a42738229017205746c18b8b085a1a1c7518d9b06f205c41b08a85020d0bc60e883e0857b07cc12742bb9aaa2ff2143c49b0d5201c2020c5171aca13bc4eb4021804201020bbc15702ee16bc61941d988ce07640da40c58666157423680c5097109662b08d9483c712ac0f1844c80c7018c12c40db8686361206bc10f1619034659180d7050e034406d8b16850f035c1438b0085631de439a823d0e8d0a765b282c716cd0a6e5a98c95058a324a14bc2bb1cd6272a149ceb7164509ae1db83d284c31cec4e8847f1d79097624f8b3683730fb431481b884970af47358c830615)))) (q (q (ReplayFast.packedGroup 6 0x154c00181ef1c3e28141df81130d22126c6d9867f08ea006c03885a5071a0612032c7f3100e217c3e3885b109a1eb40d1814702ed00ae1a4801b0006245435f84cb0036002c0018553140a01bc70f852500561a4445881130782261c1c6823080c7002c050800301de245200dc4370007018c0018db3003604da031c0030aa6152c6e984d3077e044c6d98e1f0d21006e18a83190cc1004624f8dd28007154c00182e9167e0044031801b048a0eda00dc55300062cfc222801a80c7238c15a8553167e1aa470f81410d81006e04480bc802302240018553167e110c05e400380de154c03280030a02035c00d8a02800701bc03285e90016000c08780f71ba6134c1de801100c6031c09540f780060194005806f1c3e125436082048007002c03780650aa62b642a584d3092a0efc09e800280cb03dc091806502162c34088410b961a11242a983cf15b2134c03783bf02160eb4095413d824a0812091c12300cb0194092813d0112097209ec06f0253002c1024123821e03dc0378e1f0aa6048c3688543079e04ac0cf83af0891048e087806f02562cdc07b81110aa6074c1e740f780de154c29280f707820ef408584d30a92280c1088d9481ef048c6e984d3077e04a407b802a825301bc2a981230a96043c09483c902c904a60918b370aa60f3c220822a824710f418e8089093d01be70f806f027a048c0948070827b1b2c6d9856700de383c70f866b0dc62c3419781fd045504de0448b51093d01be03782ad03d504c637a8a0c825f1c3c47d86fe825b0fb40ec412183da007a08ec229136d046e12482510019041627a8ba881c713d427d89f281570fbc207405781c6006e21e8105003611b417980ab171223cc22e811d01fa124419b8056803711b408d80f5061e0c2c01b8a67088a0a84192801b04ad046e292846d025a0042082c10505e611b4090811a825b13a473241218a4a084c29d84e90021046e29283bf0022132c732410588da1b1c292853b04260f0207ac333002d038e2ae801681c308a40c48a1d00b6056400e40d3801622ca068c09113bd029610a87c2814720a41538818813b13bc1728416810f0aa41f28414810b094c127407b8472172a03ac4ef05e9017e197801680a306cc03a404782ae11ec10589e50baa12ec32f8db8806306ac11c84f5090a0f8c6fe89e50cb2173c31c8ccb067e0822014c3dd0c6612f44f24017802e00a44204017802e11dc0188845105a11fc23d883d11ae20fa00bc01700be20ec00f8843008e07fc3fe404780be20ec03d883f07ba00c442280170faa2bf432c865b00a2173c3d18085045e08a400987bd0fd2207c0d4860f1ab603d402340858062211400b87d515fa01443d184f900be20ec03d883f047a18cc03fc153140d01ee00b805f1076007c4218031108a20b43ea852508ce01d43f480b90f4619bc3fe8afd00a319642dd805f1076005c3ea86b300a101d627c82410a8219642e78e7b010e358a02fc0170faa00c442284f9105a1494273847100be01d442185790ab61e8c72a87e9048201ec2a086590b9e39ec6b18baf02a603d45c4883e80f720b4018884508ee07ec41f847b013901d62388031108a005c3ea807504821fa4416807b107e01fc6b28643081e188426e83eb12fe20f203fc82d0062211400b87d500ea09043f484e708e2017c73e884100f620fc112823305320a7c350815312ca382a03dcb47128e0fb43a1815f053e0a8a03ac09d002e1f54018884509f220b403a8db90a8206cc41f40758062186c422405f8062211400b87d5105a1ff411e843f108600340fd84770b9500fe0d182f6806300a442080170faa20b42928031007e20ec273847100be14ec2aa854f0ffa210c279800d037207ec3d184770db500fe00587bd002e007c42184e5105a1494018854f0a7611d43d1814710e620fc61887d4806300c401f4047905a0cfc25f8345068e36741e1883f05ce113431186270b7a1754023403f802e20ec00f88430a0214e400587bd105a111c21b8005007e207c101820e807f20f41ed80170faa13f40d4803f0b7e174c2628345068e011c35987a2808f005c3ea822d04521ff43f486771bbe346c0a481450ad601fa01fc3db101e00a4420882d0c22185c2028403007e051c146883f01c61e8a018c53300161ef40148841002e1f5441680010f4610bc220843f107a203c42184fd18ca145c324857100f61ff41128b77010a0ae440f83b1136a0a9c1368273194e32ec62d811b16f100a60238017003e110c4214017905a149400b80290aae210c01887a300ea21141d9883b1d0e014203ac82d0a4a005c0148557108600c43d1800b0f7a2dec023c43d107500c64168525002e00a42ab884300ea211401880b9008e10ec0dd4075802e00a434b85510a1217bc48686b8806320fc00b802908da00c43af8074806300c441d882d0a4a005c0148557108613b410a828d1aca190c31083dd014620f4242897f1636113a051c3dd08da1494152815308a2113c173847706160ef4198832b09960d241a54075905a00a434b8525002e155c4218d650c8618841a7897f107a10d40144031905a00a434b81b9107e00c4215883c806320b429280170052155c42183b3108a359432186211c6a157c1f184850b96113c1198ba3087500a60f681f51086210400b882d0ffa00a40d180a30f46) (q (ReplayFast.packedGroup 6 0x49c0fe8122824f15541ea40f79c1e03dc073c01f105d029611e81a90bc215d41778266813b13d423f83db0c2e063420b408b88fe0f6c04e818d19e901ae21c806b08b60bcc09883c080d7022c28980570a1a01ac0f98e8f076e093c29980e7002d01ae217806b0a260434321864d0bc208cc12981f31a3e0edc0528ec3026e2f72052c06b027a2ed4093814103a2029414888bc8283267c31f899a827b1f14743884a826f043432685e1026e063413341379106221c05a8880826307cc6a68e8e811714342cf82470115043628d8131026e01ac0b185170262043209bc51b1aca04c41a1851709e213bc21c89ec8263005c0f981310aa61aa40f6851b07160592098c51709de359409b8131142904de6b281370a3635940f98432826f20e428d8d65017629840bc41318a2e13bc28d8d650f0e02ec41c40858992139c74f402d8a7a110c41a8085026204f41018061052220e42a784e50016005c38486931bf20e6c0e28e33005a1f9c70e83648263002c0988865034620e4005806105220f2c666843711a904c60308291026204dc30986150bfa170c10187210736026c2c78364826f01841488ccd086e2262098c06105222dac41c408583fe1fea030c83900c2021400784451069021621e8441102d018641c8061010a11044df80c38aa60002042c83900c2021409e800f002e20bc0618553167e007a061c839049a20bc23a832f003e299c28487e7033e0a2a042c839026e20da030c839026e04c404289c3088204dc44e899500c204f450080c3124208ec54e40c384a6030c72f855313f9030e44e847705e1021609e8085101a1104047ce87105d021644580850882225a042c8390262018400f888b0d62148428481bd04a6005c2a9889b0d52397c0f481f3010a26cc0618537044610340474061826e04f40a4806108822274500895f028e06ac0a04061827a052422080611d0e26440d1814513fe1414249814b13e905164ad81451321018644b887b003e1ac400b824d069a01820a5c7670a2d0526445897912a204dc4e1800f0346051421789c0828b13bc11b856e826320e409e8137101a110441c81311402383c0a281fd0ed105164e7891c826304c400f8921035222740a38141991210e442a413186e211dc284846b05aa22744af81470356359c64485bf10aa18747428130827b002c3dd4137888e0d52097c421089104ae116835d04b1041619d846f00b20412094c12916120832091c5530a0e1404197826a80d3000c0ec404d813e005a025c04b009a01a455e40f39c4e333201bc2a1006e03ca00cc01907260b441658c7482270a445e6410f80161f12035c06b071e2072085c80d088220ba035c10b002e0e2c289875300d63924006406b8a2601aa085c38f002e000c22088211056328c41241058dbe0c3a07dcc9d16ad03de001801681c7038c07b81ff0ab2139471980fb03ea096a07bc0e3088613942ac8e3303ea07fc07b80fb0e5e1c1428f8437052e0a741618323051a0be408283bd067e13740ec86630c1604bc38841058e5e1dac765876e81f7000c38440f789ca15647198475002629b458581f503fe1cbc45040e38e0a110c39280e30e3e07fc0fa84370e361c6439180f70cca182c6718395038a1ca2071c70508861c94148872100061ca45e680e281ef0a4466680e3886e1c8a06dcb0b002d035e2218816818f09045ed40bd8c0a1052043c4fb010d02ce27780e2814f149c3374093832a0ee2037c523055d019e15f83e680831f3c408806f087e02cc020868d10320a7c14c81bd09ce10f440b880d014e1ab4217801d0d2a2ef440581530126019a053c80d037a149c07f8351014e2fa440580931035019e03389dc8083204421e88110f9e02cc05e83eb087e205c138849d008220441f580c7031a2d3a063c18d18fa318401980430af6179414a827704f232146da8c86808320441f581ed095a18bc322804113c6260411f89e31302041442a40bd9b962042059c43f00de02cc21e8c4d02ba11941f6842f036a270a059cc4d07da06f429384e70166202c2878c1119f2251c14f8602816707b4626843d02ba205c1b384f1085e145c32485710126260c44880db03462ffc0ce80b2812713c428b864119c6204c2fb8089831e33d2037c43f1036206403780011d5e10bc21e8817101a06e413885cb031e2e92037c1ed085e10f440b80410c9215c40378089130622444eb848117fd022604482430b95022640b847708fe09c46ff82fb12f501be4ac894110f2068c67a842f12a5019e4b289d680cb0f6c23f86590cb6197430686090ae233342c582c10955018e27e847f047a313a023c241008d00ae0a383dd02ae359c2df85b90c3a354c227819d154d006e666860b19c60752001c00b0aa6000c5028233122a0e2c0f7806f1c3e00ac006806701f60464364801b0dda1ed200dc00300de154c0f7802b001a019c00d891500c6029c35f4063805601bc2a9800303de003448a838b140a08cc70f80fb02321b24354849b15ee19fc1438b3f0126085c0318525077616940328311083501960a5879a8057006c005800315ee11dc2a981ef08aa01bc292802b011202f41188d9500c902f6037801b1c3e000c2a98a0509360efc08986911b661b04005854c8113006c0058e1f0006154c502849b00560efc08986911b661b04037854d0056) (ReplayFast.packedGroup 6 0x8600b8021004603c401c8b1e804700e4011800f0042005c29784d88043008401c80270046003c21c8021008212a40c6805309ce13942748e5d012207c475e40418072010401180450041014e27480a114b901160c68aad1512343c193858280872c7c00b4023804601060828020804f06345564023804e00e40118aac804f008416782c900462a8c55282db00bd008e0c6802180722b3c51f8a9b00420b3c1648ac5158e0b6c74d4021804200e427480a10a5e03bc07683d7002d008652f8039159e28fc54d800f0042003c00b835f075a2b4a010ca5f00421394274871500221cec4e88cf508723af2010c0210af6161c065802314be037406c8ad31506009c039865703322b02013ca5900a60b845624023819613a4050402189d2008402180450046032c0508a5e8043009c56284e70a6a0afc16982c915a62b1c13e8e9502de056c52f802106f6033c5344039802e0cbc2ca84e709ca010422480550842027c038806900720d7c04e4071801e010427384e508920154210809f05a2040c06d4055801e029c02a81148083010406b818d00bf064455b404180ee01c402f84e709ca13a40208093010203ac0c1831f0139020618c84a30822133429b811103fa096c10381170432115c04a8119010206345324081831a2aa40408a74812b2b1c5348a7901022b2a049c1f303ca044203bc4c70a5e151418c8595001e017c27384cd0a6e139429a84cb0892010424b809300ee2b1c54d82c5158a064c55d8335060a09540c48d3480ef132c26384e50126000c03b818d151101de008800f00ee0c14091818d058a2a8a03bc5370a6a062403b8173031a295203bc4e5113901c656b818d1565017e2ca805f05c6025402f807100ee14dc2978275098e13340f4865301960494531857f0b46063453f8a41153d049656081991535048e5638119831a2a9203bc4e500ee0f2419e83b1062e04d2088c4e5026a0eda038c05f09ca04441db837b001e01c41628ac7010b063c570407180be139408883b706f60ee41e484c7010a01c456f818f158901c623b85370a5e09d4273853509d20be41828d49031201c2088c0eb00bd0256547818f1525017e02f8439012a003c0538111022b2b4c0c68ab082230154033ca3f031e290a02ac00f0a6e139429a82d105962b9456383050312296c0b980550196019a053ca39152a0b2c54b409580be0b742108095014d036e51f82d11589025604a80d795b6066c54d409580be003c273853501b6056c159835f012a05bc06b4105831a28ea081c18d1545036e0078e9501af063455182d11475029e02f8421013f2bc40cd8ab080bf139c272805f0891027652f8095831a2972034c4e705b2165a020c4e709ca0b74097400f820a003c409401b835207342dd85c70cb20252007c069001e0d5440d400f801e0104034800b03ea22a2007c00f013e204408183db09ea205c0e7865918ae0d6400d404180d2110c04e800f048206a427a8817039e196c2e4815103c1003e020879d0fca003c03482290a4e036a04ec1150f9d023e23f8dfd1312027432e40418a7a023c081881708fe035c088800f00d20104053808f11de04560fa80688083035c047853d00d2010474e81ab03ea2382088c2f10081035e00587b6811f023c04f8811001601a433681ff1179023e034806301ad003e00587b7022201a406b847507fe003c0478891022a07e40d181d105e2176c0ce8266811f11d408a8539023221fc0a3846708da25f440b847b185203240d384bd0356178c0478940823314ac03485390232155c40b411988ea1e74178847b08ce205208ac1ff00d104462388810820b10dc0344103888601a204fc43f00d3002c3db881900d2005c04f88111126007c743810d0c9215c4321879d102a11d400a80c5102d027e40c8069013e205421e8817181e11ec0c785ca813f2064008881a80d32064034809f0df207b4082881900d2027c005800f102e2044081881b0f6e1fdc3f2808b152201ec19c88128207206403488110016040a082c06910222064005880d0172040e339879c813f01a44088819003e01a440c8103002e1e7404f880c82070434321800b102207443db4069887a005c1f6842f00d22032061c42f0945023e311865b18d500460088016806f002c01ac7a1011e1eea008c035000620bc0088037021a190c005800300f31eec0e887a080e31e843dd87fb105e0bc441a4037803e000c4178035887a000c41a80110aa6000c07b8123049a145c3fd85d70f4100460018553018603dc00880351c560d04091810d0c9a178474b8513006e0464092810304d21d1201bc33500f100d6008846901861aa40098e2b13ee226c1a0869100b20c4c01a827f006d00462a98001022204540618475000a041409180f700e2154c008819f12ad045603880c308ea001408282aa8223030c23a8005020a01c42898110800b3ab40024105893611d43548003050e1a4402c8585006901c671080c3024633dc08a86a90006041403840c3803e000c061882e8247005c001813101ee048c21e850509d60e9c317883510623b643fd4131802e000c2808836824f03dc0064123802e000c2808837002e000c28480e681ef048c07b8e39002e15542908d9513b6337c13781e6824703dc22081fd002e38e40918513076e1092091c0f70aaa14846ca8273002e))) (q (q (ReplayFast.packedGroup 6 0x3a003c007003e04343218013038e16ec00c8d6d03e635c200cc7ef0027007c0f9801507fe004c04c80268027002401084750022012c00b801f037e1a44009801905e6009a009c52308ea004c05f818900d2370c679805b013e01ba00cc5130012007c00a8021006e054c23a801106460434324857107fe0edc00c81890892070423b84ab016d00660108305002a003c1ff8513089207042108019031a03ea01bc17f05fa2fec56a4021801211d40608021002e2bd40db8b508043048400381c70012039429180150a26005c199855d01260d4c1db83ce802b00540f9801e802b00842228017065e002404b801f021a190c2dd8007039a13046b6800908ea0ffc00b80050c1a100c14683130bea016400a801110720bcc01b87f4802b002400b8475003e0434321860d0b76001c0e684c108060a3418980590bea35b41ff8005002a0394013803788ea34e410f82eb0235005600f810d0c9215c4321800908ea1f9c17987ef002a1fc2010c00908ea0ffc2228017000a025c0088007038e007c086864119c619242b886430e762744045801509da3af46b88523006e0084067833f0dda0fd40e481bf01ca15b41a7830d0fcd00de19780b0800f0044005801f021a190c00387c3001219242b88475006e1f1400a87c8806f002c00387c3003e043432180c5002d001e0048007009a009a003c00b0d02002c3e2801f001206fc01b80070b5a1eea01bc10d006e19242b88475003a016c3dd82f31b2e0c3c26e83231b62263a01bcb770f7500260908008806b06846f94009802e00dc0058231003e0434321860d07fe00440138525012600d41798073051a100c1ec8008806b00dc0058231006a01ac0a38011004e1494049879b0f5e1e643d487ab08f601ea01ac037001608c400f810d0c8618341ff80551c9a100c3e183d90a46012404080c9006a0bcc004c74303b205842868009027e10e403b405580d600dc0058231003e0434321862107fe0a3420080c90f861eec292800301260152064c03500e70dbc099406b806e002c00f810d0c8616ec30680c9080a10241ec84c1051a072c3e18133004d00de00b801100d60ffc01b406b80d6007c08686430c4218340de8d4900e60b9c1ec80571b56101406b87af0f520a143d540d7803e043432181d1021e0c1c0cb807980161f22035c07901b2002c00f81bd004e01ac06b40d980f2002c00f810d0c8607440de83ff0f8a00d403587c901161f0203cc01f021a190c373805700f1035e3d787a701161eaa067c47500cd011e0868046818f029c00b40a98882011a053c003004d00860108106814b00840c5404980420122037c02100dd027e01083e8813b0084623409580421d02049c02111a502160108ad0810300844e2407780420a02039c0210bfd01c60108b2c80d3008425a4067804217ea032c84b109e3064424405f81fa2512029c09b0aca265a023c04700a6017c01383ed0022018621781d880bf0034005805f03be1f0a02fc00b00a6011c217800f0732017c0938bd50a2a19242b8800d0606009c25583230042149400b8561008e11c4005851303fa04a41ea405f8f8a21643ee8a0910a501563e287c90f2a1ecc0ab8e7880a710f4023c01f008e008c3eb4047801e07dc02381fd003e0e6407b80530c8616ec72e8d1b0fad014e69180de808f07dc00f87be808b143415e402d83461772013c027005a20da021c23d0b760c6a016c203005a1c22020c291001d009e016870903e6009c3fd80e7087a004441c87d3106a08f4766842f106100b6020802d0215010600587bb0042010400f802d00c22dec3d0810d0c9215c43218017092601b43f384750e82039441a80151065010641b802d088e003a016c02d00161eec41b8493073e146432185f90082026c69484c306ca0a44217882e808320c401688370926002c1cf85190c9215c43dd809b1a4e130c2b9828d052220bc21e8471128e20d40848832805b009c3fd8437106210fc417802d1072110c0fa88350fa601941ca4039804238ca013c1ed004e07fc41b4027804e039c0958016804f008407380f7107213b4013800b002e1e843dd87d3035211c41d38ad10ba2196c3f380471cf6031c0a984771bfe20ca013c1ff106e039c21e88348047076c00f87ff0046076c00f8011109d008e0ed801f09e6002c28b864d014a1efa010c02101ea01040218039146a009c527837b149229340108045148a0b040114045804e01045278039146a03ac27382e1064a295c0334041808600e401380210a5e14d425c84e7008a014c02a8023057e0b241678041064a0b6c5638a5701090156577837b15d6008c27382bf058a2b9c1928a57155a06645714053804214bc29a84b90072010c022802700a603ac57740538042008c010852f0a6a12e401c8043008a009c26384cb059e010416d80eb07010106574837b0081011626384cb14e60b7c09a800f05b60b3c53740438042111401c8027004214bc29a84b909ca2dcc0218a35149e0edc11383b08087003c29784e515da0edc1d883d501d229cc1648a708073009c010852f0a6a12e42728445001e00e45b9804515da0edc29784e50085011601c8021088a009c29784e5149e0edc021c3b101e20f52020cae515ce0b2452240398a6a00842228435015204d46da852f09720b6c18540278716010a011c445001d) (ReplayFast.packedGroup 6 0x8400386fc8007000c015853d003a007c01180370c9d000e00180210df9000e007801700220074015853d003200a4069804b00060012014c011003a00a4015804700721e543e080630f6100ae00b80a70f9100a600a802b002e00fc0538029005e003c0168023002200c45a686ce805f005401580190081003611e848b015e17dc09c86590cb616ec2e486091a36350c017807d029a00ec2d380870201001646f88dd11a2122c00280ad001a37f2025c0d3047a00b2024c35b06b203cc0e6401f803e22bc0144047807e005a000c0e30001004e00982b0808b004c07c403f8ab2000201ec013100100de009825a806b004c3a4403380261d32018c013118900b600988c68057004c461402980262322013c0130e61009600988f68047147c00040218406000200fc0131172331a001c00100260e8c281855900062be200ec1f5000100662238000802b10fc000401383fe0002008c4370001003e2218000801b13fc32d4009858e003a003c39b001d0016153800e80070d240134001802e00d400a85250006033c0118021000e000400f8005001202e400c8239001a023c01b400d806a001400480150006005c05c801900a2003429280cf003e08e4009800b11ce054c0b881f30065001600380250032000c014814308ea01c400a8023004211ec00b80350a4a033c00f80050002007432c8c09005a003427b81bd0056004200ec4750c1a18847278c33001e054c1978635012e1a1c00e80ff044100b6014800308ea001c012801900e208a400a8023004211ec00b80350a4a033c00f80050a823024119800d037a0114015cb47013a0132014c003000e000400a80230042005c01a8525019e007c23a803709ea08fc0414025800600c400a8023004211ec0008017006a1494067801f047201fc0144023802e00d4001847500620292001c0130016005c01a8007000201240018b77004600842368333014a08c4222808d03fa002401980528047000c0098007000201240a38015006a008c004801900a200340f6802d003d008e003800100060124009802b0031000e00980070002012400b80350006015c010802303da007c012804b05e1009600980070002008c024803500ae008400b81ed003e068c0a38003002a36ac23382f300ba0044012800f065e3434187828d009e2af40bd8153098205d2012c265022611dc6b48036804700d402b80210026001c0008049028e005400b802308ce0034042803f003d008e00480070002004c618800c8027002c0094007887a00842178006802b005c01a80030029001e00b8035000611c41ff84a7006e001c0658441004604b4004849d07c600f4023824b0166105430c86090c4218bc5e384ad18d22df40128a6302da04ec2c0404787c6000c6a480bb05ce01d453b8e46807b00dc1f1800f006a005c01e8d49074a0b9c25082c705922e1201ec03d006d008e23b81fb0045001e22084a7002e00d400183ff00160284019800708160764011849d17a62f7c5f68139029e011c1808d49076e1d4c6064007801e11c44a38023093a2fe458a8007058a361c6004053828e30ac333404d88ea0382000c0011099012e000811e809300043d640478002034201ec001014500de0008854806b000441b403380020242018c0010719008e000859c8043000442f401f8002201a00cc0010fe500560008862802700043e34011800220a2006c0010fbd0026000885a800f11c414c80aa8003003400c8441001e00041cf80470c8617e42dd816b002a001c04d8053039a06b426181af06ca00cc147803a8003003400c8441008e190467186430c4200047578529001e10f4054842f08e6004c00a801100121c240dc83990e2e1c3c38880210062047438040198026001c3868019002e003400a8011000e13b404d839d00da348c32186490bf218842b88bb30982130c3f5836501ca0254146884900ca212c5f984a903c5004e009801e804300444048803016a201200cc011000e213a009c1f30151003600b8027002200340118018801b006405481ed00321104007842f001a359432486170c86188421e80270042004c3d387a906ae25fc1a4879e8043359432486170c861884429885906ae25fc1a4882680270084009880080433594324857101aa068c6078850801b006421e8011004200d4006810d03da19242b8842f10ba1ebc42b8861007a2022006c5270652003201ac0110032009c011c3ed087a0182010c0190152004400c843d10c207b40108011101100860088023004221f2011c10d0c9a178401a4021821a192432685710bc22ffc0ce8bb48033006400fc1f3000e1f5c0fe80228033001c00c839d0e19006600a800700163974008863d105e213c38684ed1a461e943eb8b9500da2ecc32487eb0982130c2b880570ae6212c1468197109207b468685df0ffd005600580070f7e0044005842f087a00541f681d90f7500560058015087a1f140008533085e11cc3e1818102a625943e04015801600643e180a9021a19242b886430c4200543ca843d0f8a11ec5ff8155001610bc0f688c48033004400587bb002e07ec21e805d01850056008807880270224766400980ce005a003c009000e007c0de82291b52004c23a801502b2062402d8059004e0d3c69d80cd0236017a00ac4751669001e003801f021a190c30680151c9e)) (q (ReplayFast.packedGroup 3 0xa0a009c53d003a0084020866d03ae00040094009800a0064001801f0082002200fc0070916011c0118015003a000c00b801f004a29f42df8571169a12aa00fc007002a007400187d7002e011c011804314f9001e0028019002a000c00380c7109d001e02080070013026c0c384c30091001e06380210e2d00160078019003a00840018007000a002400f8041199a18542e180c703ba1cf200fc01500421dc40538780801300640038015003a008429e84f50916002401a80450e6e313c141800d0d79002624584f500820f6c66686cf0c16002405e4005803a008400180330e721dd405387910e76006a001c0190006) (ReplayFast.packedGroup 2 0x2c00280170022007401080011d7a029c001885700361f62002c001002200f2000c0210006008c0028001013602845f5818d17b90006000800f00421c4a000c019002a00740108003000e122c004800d004e1cdc1788001002d00360048007091614f400c8015003a00840018013006a011435e8063001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24285 : (runProg 6 (evenMask 217) (s24285,get4 s24285 0) p24285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h8 h23 h28 h30 h42 h46 h64 h78 h84 h92 h102 h106 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u87 := (R u23 Z1129 23)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s24285 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4986 u14 14) u78 78),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u92 Z1439 92),(R Z5826 u45 45),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2570,Z7157,Z2570,Z2570⟩,Z3716⟩,⟨⟨(R u1 Z398 1),Z5243,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1694 65),(R Z6300 u83 83),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u23 Z2832 23),(R Z7614 u83 83),(R u23 Z2832 23),(R u23 Z2832 23)⟩,(R (R Z4060 u14 14) u78 78)⟩,⟨⟨(R Z646 u78 78),Z5442,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u102 Z1957 102),(R Z6733 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z3045 121),(R (R Z4737 u14 14) u78 78)⟩,⟨⟨(R (R Z1124 u82 82) u88 88),Z5596,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2236 u111 111),(R (R Z6875 u68 68) u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3357,Z4893⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5023 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1498,Z5859,Z1498,Z1498⟩,⟨(R u116 Z2645 116),(R Z7222 u83 83),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3803⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z5302,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R Z1762 u106 106),(R Z6416 u83 83),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2875 u87 87),(R Z7708 u88 88),(R Z2875 u87 87),(R Z2875 u87 87)⟩,(R (R Z4110 u14 14) u78 78)⟩,⟨⟨Z791,(R Z5486 u45 45),Z791,Z791⟩,⟨(R Z2024 u111 111),(R Z6759 u68 68),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4776 u45 45)⟩,⟨⟨(R u23 Z1191 23),Z5643,(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨Z2273,(R Z6967 u83 83),Z2273,Z2273⟩,Z3471,(R (R (R Z4929 u14 14) u45 45) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z5039 u14 14) u48 48) u78 78),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1566,(R (R Z5988 u68 68) u88 88),Z1566,Z1566⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7404 u82 82),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3858⟩,⟨⟨Z540,(R Z5345 u48 48),Z540,Z540⟩,⟨Z1819,(R Z6498 u88 88),Z1819,Z1819⟩,⟨(R u57 Z2946 57),(R Z7791 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4360⟩,⟨⟨(R u65 Z856 65),Z5509,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z6809 u68 68) u83 83),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R (R Z3233 u61 61) u64 64),Z4817⟩,⟨⟨(R u121 Z1277 121),(R Z5682 u45 45),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2345 u110 110) u111 111),Z7074,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3569,(R (R Z4947 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5055 u14 14) u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1605 u87 87),(R Z6128 u88 88),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2771,(R (R Z7500 u82 82) u83 83),Z2771,Z2771⟩,(R (R Z3974 u14 14) u78 78)⟩,⟨⟨(R Z569 u28 28),Z5419,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u116 Z1858 116),Z6574,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u121 Z2963 121),Z4598⟩,⟨⟨(R Z1070 u87 87),(R Z5565 u45 45),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u42 Z2151 42),(R (R (R Z6836 u68 68) u88 88) u111 111),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u126 Z3306 126),Z4872⟩,⟨⟨(R Z1363 u28 28),Z5706,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2516 57),(R Z7107 u88 88),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3619,(R (R Z4965 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4990 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1461,(R Z5831 u45 45),Z1461,Z1461⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7164 u111 111),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3763⟩,⟨⟨(R u65 Z422 65),Z5249,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1701 65),(R (R Z6350 u82 82) u83 83),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u23 Z2840 23),(R Z7623 u83 83),(R u23 Z2840 23),(R u23 Z2840 23)⟩,(R (R Z4072 u14 14) u78 78)⟩,⟨⟨Z651,Z5452,Z651,Z651⟩,⟨(R u102 Z1969 102),(R (R Z6737 u68 68) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u121 Z3057 121),(R (R (R Z4743 u14 14) u45 45) u78 78)⟩,⟨⟨(R (R Z1128 u82 82) u88 88),Z5622,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R Z2241 u111 111),(R Z6890 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3375,Z4898⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5027 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u126 Z1535 126),Z5864,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2665 u83 83),(R Z7241 u88 88),(R Z2665 u83 83),(R Z2665 u83 83)⟩,Z3823⟩,⟨⟨Z493,Z5315,Z493,Z493⟩,⟨Z1779,(R Z6426 u83 83),Z1779,Z1779⟩,⟨Z2888,(R (R Z7715 u88 88) u111 111),Z2888,Z2888⟩,(R (R Z4118 u14 14) u78 78)⟩,⟨⟨Z804,Z5494,Z804,Z804⟩,⟨(R u102 Z2058 102),(R (R Z6782 u68 68) u88 88),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u126 Z3195 126),Z4783⟩,⟨⟨(R u57 Z1239 57),Z5647,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2278,(R (R Z6989 u88 88) u111 111),Z2278,Z2278⟩,Z3489,(R (R Z4933 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5043 u14 14) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1582,(R Z6002 u68 68),Z1582,Z1582⟩,⟨(R u116 Z2713 116),(R Z7416 u83 83),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3862⟩,⟨⟨Z545,Z5351,Z545,Z545⟩,⟨Z1825,(R Z6508 u88 88),Z1825,Z1825⟩,⟨(R u121 Z2951 121),Z7808,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4458⟩,⟨⟨Z884,Z5518,Z884,Z884⟩,⟨(R u121 Z2121 121),(R (R Z6813 u68 68) u83 83),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3260 u111 111),Z4832⟩,⟨⟨Z1296,(R Z5691 u48 48),Z1296,Z1296⟩,⟨Z2498,(R (R Z7082 u82 82) u83 83),Z2498,Z2498⟩,Z3575,(R (R Z4951 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5209,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6190 u88 88),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2807 126),(R Z7551 u82 82),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4002⟩,⟨⟨Z579,Z5427,Z579,Z579⟩,⟨(R (R (R (R Z1893 u5 5) u38 38) u39 39) u45 45),Z6614,(R (R (R (R Z1893 u5 5) u38 38) u39 39) u45 45),(R (R (R (R Z1893 u5 5) u38 38) u39 39) u45 45)⟩,(R u126 (R u121 Z2998 121) 126),Z4618⟩,⟨⟨(R Z1075 u87 87),Z5576,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2194,(R Z6852 u68 68),Z2194,Z2194⟩,Z3321,(R Z4877 u45 45)⟩,⟨⟨(R Z1393 u83 83),(R Z5800 u48 48),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u57 Z2525 57),(R Z7123 u88 88),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3644,(R (R (R Z4972 u14 14) u48 48) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4996 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1476,(R Z5836 u45 45),Z1476,Z1476⟩,⟨Z2613,(R Z7191 u88 88),Z2613,Z2613⟩,Z3780⟩,⟨⟨(R u65 Z430 65),Z5257,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u42 Z1726 42),(R (R Z6360 u82 82) u88 88),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2854,Z7659,Z2854,Z2854⟩,(R (R (R Z4090 u14 14) u45 45) u78 78)⟩,⟨⟨(R u71 Z742 71),Z5475,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6744 u68 68),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z3069,(R (R Z4747 u14 14) u78 78)⟩,⟨⟨(R u23 (R u7 Z1139 7) 23),(R Z5626 u45 45),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u42 Z2246 42),Z6910,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3430,Z4902⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5031 u14 14) u45 45) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1547 u78 78),Z5871,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u116 Z2697 116),Z7265,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3829⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z5322,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1799,(R Z6434 u83 83),Z1799,Z1799⟩,⟨(R u116 Z2909 116),Z7769,(R u116 Z2909 116),(R u116 Z2909 116)⟩,(R Z4224 u45 45)⟩,⟨⟨(R Z808 u78 78),Z5498,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u102 Z2068 102),(R Z6789 u68 68),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u126 Z3201 126),Z4800⟩,⟨⟨(R u57 Z1248 57),Z5651,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2289 u106 106),(R Z7040 u83 83),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3528,(R (R Z4937 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z268 u5 5) u8 8) u14 14),(R (R Z5047 u14 14) u78 78),(R (R (R Z268 u5 5) u8 8) u14 14),(R (R (R Z268 u5 5) u8 8) u14 14)⟩,⟨Z1591,(R Z6016 u68 68),Z1591,Z1591⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7440 u88 88),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3868⟩,⟨⟨Z550,Z5387,Z550,Z550⟩,⟨Z1833,(R Z6516 u88 88),Z1833,Z1833⟩,⟨(R u121 Z2955 121),(R Z7837 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4490⟩,⟨⟨(R u23 Z935 23),(R Z5524 u45 45),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u121 Z2128 121),(R (R Z6818 u68 68) u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3292 126),Z4837⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5698,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2502 u110 110) u111 111),(R (R Z7092 u82 82) u111 111),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3593,(R (R Z4957 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u87 87),Z5216,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u92 Z1638 92),Z6206,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7601 u83 83),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z4026⟩,⟨⟨(R u92 Z591 92),Z5434,(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u102 Z1903 102),Z6698,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u57 Z3021 57),Z4682⟩,⟨⟨Z1082,Z5583,Z1082,Z1082⟩,⟨Z2209,(R Z6858 u68 68),Z2209,Z2209⟩,Z3335,(R Z4883 u48 48)⟩,⟨⟨(R u92 Z1427 92),Z5813,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u121 Z2542 121),Z7145,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663,(R (R Z4976 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5000 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1487,Z5854,Z1487,Z1487⟩,⟨(R Z2637 u52 52),(R (R Z7204 u82 82) u88 88),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3786⟩,⟨⟨(R u42 Z450 42),(R Z5287 u45 45),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u102 Z1744 102),(R Z6404 u83 83),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2865,(R Z7701 u88 88),Z2865,Z2865⟩,(R (R Z4098 u14 14) u78 78)⟩,⟨⟨Z758,Z5480,Z758,Z758⟩,⟨(R u71 Z2013 71),(R (R Z6751 u68 68) u83 83),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4769⟩,⟨⟨(R u23 (R u7 Z1146 7) 23),(R Z5637 u48 48),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u42 Z2256 42),(R Z6943 u111 111),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3445,(R (R Z4923 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5035 u14 14) u45 45) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1557,(R (R Z5974 u68 68) u82 82),Z1557,Z1557⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7289,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3835⟩,⟨⟨Z523,(R Z5333 u48 48),Z523,Z523⟩,⟨Z1815,(R Z6448 u83 83),Z1815,Z1815⟩,⟨(R Z2928 u88 88),Z7777,(R Z2928 u88 88),(R Z2928 u88 88)⟩,Z4334⟩,⟨⟨(R u1 Z814 1),Z5505,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2074,(R (R Z6798 u68 68) u82 82),Z2074,Z2074⟩,(R u126 Z3208 126),Z4810⟩,⟨⟨(R u121 Z1270 121),Z5677,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2294 u106 106),(R Z7050 u111 111),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3563,(R (R Z4943 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z5051 u14 14) u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1600 u87 87),(R Z6058 u88 88),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2766,Z7469,Z2766,Z2766⟩,Z3882⟩,⟨⟨Z557,(R Z5401 u48 48),Z557,Z557⟩,⟨Z1845,(R (R Z6524 u88 88) u111 111),Z1845,Z1845⟩,(R u121 Z2959 121),Z4504⟩,⟨⟨Z1054,Z5531,Z1054,Z1054⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z6832 u68 68) u88 88),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,(R u126 Z3302 126),Z4847⟩,⟨⟨(R Z1339 u82 82),Z5702,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2507,(R Z7100 u83 83),Z2507,Z2507⟩,Z3614,(R (R Z4961 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z386 u68 68) u88 88),Z5223,(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨(R u1 Z1666 1),(R Z6250 u88 88),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2826,(R Z7608 u83 83),Z2826,Z2826⟩,Z4042⟩,⟨⟨(R (R (R Z625 u5 5) u15 15) u45 45),Z5438,(R (R (R Z625 u5 5) u15 15) u45 45),(R (R (R Z625 u5 5) u15 15) u45 45)⟩,⟨(R u102 Z1951 102),(R Z6724 u68 68),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u57 Z3031 57),Z4702⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5590 u45 45),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2223,(R Z6865 u68 68),Z2223,Z2223⟩,Z3351,(R Z4888 u48 48)⟩,⟨⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5819 u45 45) u48 48),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u121 Z2550 121),Z7151,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3708,(R (R Z4982 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4987 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5827 u45 45),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7159,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3719⟩,⟨⟨(R u65 Z415 65),Z5244,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1695 65),(R Z6306 u88 88),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u23 Z2834 23),(R (R Z7615 u83 83) u111 111),(R u23 Z2834 23),(R u23 Z2834 23)⟩,(R (R Z4062 u14 14) u78 78)⟩,⟨⟨(R Z647 u78 78),Z5445,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u102 Z1962 102),(R (R Z6734 u68 68) u82 82),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u121 Z3047 121),(R (R Z4738 u14 14) u78 78)⟩,⟨⟨(R (R Z1125 u82 82) u88 88),Z5597,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2237 u111 111),(R (R Z6878 u68 68) u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3359,Z4894⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5024 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1499,Z5860,Z1499,Z1499⟩,⟨(R u116 Z2647 116),(R Z7223 u83 83),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3805⟩,⟨⟨(R Z490 u106 106),Z5309,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1765,(R Z6418 u83 83),Z1765,Z1765⟩,⟨(R Z2876 u87 87),(R (R Z7709 u88 88) u111 111),(R Z2876 u87 87),(R Z2876 u87 87)⟩,(R (R Z4112 u14 14) u78 78)⟩,⟨⟨Z794,(R Z5487 u45 45),Z794,Z794⟩,⟨Z2030,(R Z6760 u68 68),Z2030,Z2030⟩,(R u126 (R u121 Z3155 121) 126),Z4779⟩,⟨⟨Z1197,Z5644,Z1197,Z1197⟩,⟨Z2274,(R (R Z6968 u83 83) u111 111),Z2274,Z2274⟩,Z3472,(R (R (R Z4930 u14 14) u48 48) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z5040 u14 14) u48 48) u78 78),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u23 Z1568 23),(R Z5994 u68 68),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7406 u82 82),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3859⟩,⟨⟨Z541,Z5346,Z541,Z541⟩,⟨Z1820,(R Z6500 u88 88),Z1820,Z1820⟩,⟨(R u57 Z2947 57),Z7798,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4374⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R Z5513 u45 45),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R Z6810 u68 68) u83 83),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,Z3255,Z4825⟩,⟨⟨(R u121 Z1279 121),(R Z5685 u45 45),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2347 u111 111),Z7075,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3570,(R (R Z4948 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5056 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1606,Z6136,Z1606,Z1606⟩,⟨(R u126 Z2800 126),(R Z7538 u82 82),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3982⟩,⟨⟨(R Z570 u28 28),(R Z5423 u45 45),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u116 Z1861 116),Z6582,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u121 Z2964 121),Z4602⟩,⟨⟨(R Z1072 u87 87),(R Z5570 u48 48),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z6848 u68 68),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,Z3315,Z4873⟩,⟨⟨(R Z1364 u28 28),Z5707,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2518 57),(R Z7120 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3620,(R (R Z4966 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4993 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5832 u45 45),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u116 Z2589 116),(R Z7167 u111 111),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3775⟩,⟨⟨(R u65 Z424 65),(R Z5250 u45 45),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1704 65),(R (R Z6352 u82 82) u83 83),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u23 Z2843 23),(R (R Z7624 u83 83) u111 111),(R u23 Z2843 23),(R u23 Z2843 23)⟩,(R (R Z4074 u14 14) u78 78)⟩,⟨⟨(R u71 Z733 71),Z5453,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6740 u68 68),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u121 Z3058 121),(R (R (R Z4744 u14 14) u48 48) u78 78)⟩,⟨⟨(R u23 (R u7 Z1132 7) 23),Z5623,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2242,(R Z6903 u82 82),Z2242,Z2242⟩,Z3422,Z4899⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5028 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u126 Z1539 126),Z5866,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u116 Z2693 116),(R Z7243 u88 88),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3826⟩,⟨⟨Z497,Z5318,Z497,Z497⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z6428 u83 83),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7723 u88 88),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4120 u14 14) u78 78)⟩,⟨⟨(R Z805 u78 78),Z5495,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u102 Z2059 102),(R Z6785 u68 68),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u126 Z3197 126),Z4790⟩,⟨⟨(R u57 Z1242 57),Z5648,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2285,Z7008,Z2285,Z2285⟩,Z3491,(R (R Z4934 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5044 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1583,(R Z6004 u68 68),Z1583,Z1583⟩,⟨Z2719,(R Z7418 u83 83),Z2719,Z2719⟩,Z3863⟩,⟨⟨Z546,Z5354,Z546,Z546⟩,⟨Z1827,(R Z6510 u88 88),Z1827,Z1827⟩,⟨(R u121 Z2952 121),Z7823,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4460⟩,⟨⟨(R Z885 u20 20),Z5519,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u121 Z2123 121),(R (R Z6814 u68 68) u83 83),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3261 u111 111),Z4834⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5692 u48 48),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2499,(R Z7083 u82 82),Z2499,Z2499⟩,Z3579,(R (R Z4952 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5210,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6192 u88 88),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2809 126),(R (R Z7561 u82 82) u111 111),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4014⟩,⟨⟨(R u92 Z582 92),Z5428,(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u102 Z1899 102),Z6634,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3018,(R (R Z4624 u45 45) u48 48)⟩,⟨⟨Z1076,Z5577,Z1076,Z1076⟩,⟨Z2196,(R (R Z6853 u68 68) u111 111),Z2196,Z2196⟩,Z3323,(R Z4878 u45 45)⟩,⟨⟨(R u92 (R u84 Z1422 84) 92),Z5807,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u121 Z2535 121),(R Z7124 u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649,(R (R Z4973 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4997 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1481,(R Z5837 u45 45),Z1481,Z1481⟩,⟨Z2632,Z7195,Z2632,Z2632⟩,Z3782⟩,⟨⟨(R u65 Z431 65),(R Z5278 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u42 Z1732 42),(R Z6366 u82 82),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2856,Z7663,Z2856,Z2856⟩,(R (R (R Z4092 u14 14) u45 45) u78 78)⟩,⟨⟨(R u71 Z745 71),Z5476,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z6745 u68 68) u111 111),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,Z3071,(R (R Z4748 u14 14) u78 78)⟩,⟨⟨(R u23 (R u7 Z1141 7) 23),(R Z5629 u45 45),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2250,Z6913,Z2250,Z2250⟩,Z3437,Z4903⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5032 u14 14) u45 45) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1553,Z5872,Z1553,Z1553⟩,⟨(R u116 Z2698 116),Z7273,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3830⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z5324,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1805,(R (R Z6438 u83 83) u111 111),Z1805,Z1805⟩,⟨(R u116 Z2910 116),Z7771,(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4230⟩,⟨⟨Z809,Z5500,Z809,Z809⟩,⟨(R u102 Z2070 102),(R (R Z6790 u68 68) u111 111),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u126 Z3203 126),Z4804⟩,⟨⟨(R u57 Z1250 57),Z5652,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2290 u106 106),(R Z7042 u88 88),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3531,(R (R Z4938 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R Z5048 u14 14) u78 78),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1592,(R Z6048 u82 82),Z1592,Z1592⟩,⟨Z2757,Z7461,Z2757,Z2757⟩,Z3875⟩,⟨⟨Z551,(R (R Z5390 u45 45) u48 48),Z551,Z551⟩,⟨Z1836,(R Z6518 u88 88),Z1836,Z1836⟩,⟨(R u121 Z2956 121),Z7839,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4494⟩,⟨⟨Z1023,Z5527,Z1023,Z1023⟩,⟨(R Z2131 u106 106),(R Z6825 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u126 Z3293 126),Z4840⟩,⟨⟨(R u92 Z1315 92),Z5699,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z7094 u82 82),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3594,(R (R (R Z4958 u14 14) u45 45) u78 78)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5218,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u92 Z1644 92),Z6214,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u126 Z2816 126),(R Z7604 u83 83),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4030⟩,⟨⟨(R Z594 u68 68),(R Z5435 u45 45),(R Z594 u68 68),(R Z594 u68 68)⟩,⟨(R u102 Z1905 102),(R (R Z6718 u68 68) u83 83),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u57 Z3022 57),Z4690⟩,⟨⟨Z1088,Z5585,Z1088,Z1088⟩,⟨Z2213,(R Z6859 u68 68),Z2213,Z2213⟩,Z3337,(R Z4885 u48 48)⟩,⟨⟨(R u92 (R u84 Z1428 84) 92),Z5816,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u121 Z2544 121),Z7147,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3665,(R (R Z4977 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5001 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1495,Z5855,Z1495,Z1495⟩,⟨(R u116 Z2640 116),(R Z7208 u82 82),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3787⟩,⟨⟨(R u42 Z456 42),(R Z5289 u45 45),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u102 Z1750 102),(R (R Z6406 u83 83) u88 88),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2868,(R Z7704 u88 88),Z2868,Z2868⟩,(R (R Z4102 u14 14) u78 78)⟩,⟨⟨(R (R (R Z779 u8 8) u14 14) u15 15),(R (R Z5481 u45 45) u48 48),(R (R (R Z779 u8 8) u14 14) u15 15),(R (R (R Z779 u8 8) u14 14) u15 15)⟩,⟨(R u71 Z2016 71),(R (R Z6753 u68 68) u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4771⟩,⟨⟨(R u23 (R u7 Z1148 7) 23),Z5639,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R u42 Z2257 42),(R Z6955 u82 82),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3446,(R (R Z4924 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R (R Z5036 u14 14) u48 48) u78 78),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u23 Z1558 23),(R (R Z5978 u68 68) u83 83),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R u116 Z2704 116),(R Z7349 u88 88),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3837⟩,⟨⟨Z529,Z5339,Z529,Z529⟩,⟨Z1816,(R Z6450 u88 88),Z1816,Z1816⟩,⟨(R u57 Z2939 57),Z7778,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4338 u45 45)⟩,⟨⟨(R u1 Z817 1),Z5506,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2076,(R (R Z6802 u68 68) u82 82),Z2076,Z2076⟩,(R u126 (R Z3210 u110 110) 126),Z4811⟩,⟨⟨(R u121 Z1271 121),Z5678,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2339,Z7064,Z2339,Z2339⟩,Z3564,(R (R (R Z4944 u14 14) u45 45) u78 78)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z5052 u14 14) u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1601 u87 87),Z6074,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2767,Z7470,Z2767,Z2767⟩,Z3883⟩,⟨⟨Z559,(R Z5402 u48 48),Z559,Z559⟩,⟨(R u116 Z1847 116),(R Z6530 u88 88),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z2960 121),Z4506⟩,⟨⟨Z1056,(R Z5560 u45 45),Z1056,Z1056⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z6833 u68 68) u88 88),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,(R u126 Z3303 126),Z4848⟩,⟨⟨Z1341,Z5703,Z1341,Z1341⟩,⟨(R u57 Z2509 57),(R Z7102 u83 83),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3615,(R (R Z4962 u14 14) u78 78)⟩⟩,⟨⟨⟨Z387,(R Z5227 u45 45),Z387,Z387⟩,⟨(R u1 Z1672 1),(R Z6252 u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2827,(R (R Z7609 u83 83) u111 111),Z2827,Z2827⟩,(R (R Z4054 u14 14) u78 78)⟩,⟨⟨Z638,Z5439,Z638,Z638⟩,⟨(R u102 Z1953 102),(R Z6727 u68 68),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u57 Z3032 57),(R (R Z4734 u14 14) u78 78)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5593,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2224,(R (R Z6866 u68 68) u111 111),Z2224,Z2224⟩,Z3352,Z4889⟩,⟨⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5820 u45 45) u48 48),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u121 Z2551 121),Z7153,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3712,(R (R (R Z4983 u14 14) u45 45) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4988 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1443 92),(R Z5828 u45 45),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7160 u111 111),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3756⟩,⟨⟨(R u65 Z418 65),Z5245,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1698 65),(R Z6308 u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2836,(R Z7617 u83 83),Z2836,Z2836⟩,(R (R Z4066 u14 14) u78 78)⟩,⟨⟨(R Z649 u78 78),Z5449,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u102 Z1963 102),(R (R Z6735 u68 68) u83 83),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z3055 121),(R (R Z4739 u14 14) u78 78)⟩,⟨⟨(R Z1126 u88 88),(R Z5617 u45 45),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2238 u111 111),(R Z6880 u68 68),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3372,Z4895⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5025 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u126 Z1530 126),Z5861,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2651,(R Z7226 u83 83),Z2651,Z2651⟩,Z3806⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5313,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1767,(R Z6422 u83 83),Z1767,Z1767⟩,⟨(R Z2877 u87 87),(R Z7713 u88 88),(R Z2877 u87 87),(R Z2877 u87 87)⟩,(R (R Z4114 u14 14) u78 78)⟩,⟨⟨Z802,(R Z5488 u48 48),Z802,Z802⟩,⟨(R (R (R (R Z2054 u8 8) u38 38) u39 39) u48 48),(R (R Z6761 u68 68) u111 111),(R (R (R (R Z2054 u8 8) u38 38) u39 39) u48 48),(R (R (R (R Z2054 u8 8) u38 38) u39 39) u48 48)⟩,(R u126 (R u121 Z3156 121) 126),Z4781⟩,⟨⟨(R (R Z1208 u8 8) u20 20),Z5645,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z2275,(R Z6985 u88 88),Z2275,Z2275⟩,Z3475,(R (R Z4931 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z5041 u14 14) u48 48) u78 78),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u23 Z1571 23),(R Z5998 u68 68),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7407 u82 82),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3860⟩,⟨⟨Z543,Z5347,Z543,Z543⟩,⟨Z1822,(R Z6502 u88 88),Z1822,Z1822⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7799,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4402⟩,⟨⟨Z873,Z5515,Z873,Z873⟩,⟨(R u57 Z2097 57),(R (R Z6811 u68 68) u83 83),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3258 u111 111),Z4829⟩,⟨⟨(R u121 Z1280 121),(R Z5686 u45 45),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R (R Z2423 u15 15) u39 39) u45 45) u48 48),Z7078,(R (R (R (R Z2423 u15 15) u39 39) u45 45) u48 48),(R (R (R (R Z2423 u15 15) u39 39) u45 45) u48 48)⟩,Z3572,(R (R Z4949 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5200 u45 45),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1614,(R Z6182 u83 83),Z1614,Z1614⟩,⟨(R u126 Z2803 126),(R Z7547 u82 82),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3984⟩,⟨⟨Z576,Z5425,Z576,Z576⟩,⟨(R Z1866 u68 68),Z6602,(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u126 (R u121 Z2992 121) 126),Z4610⟩,⟨⟨(R Z1073 u87 87),(R Z5571 u48 48),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z6849 u68 68),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3317,Z4874⟩,⟨⟨(R u92 Z1373 92),(R (R Z5789 u45 45) u48 48),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u57 Z2521 57),(R Z7121 u88 88),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3633,(R (R Z4967 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4994 u14 14) u45 45) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5833 u45 45),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 Z2598 116),Z7169,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3776⟩,⟨⟨(R u65 Z427 65),Z5254,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1712,(R Z6356 u82 82),Z1712,Z1712⟩,⟨Z2852,(R (R Z7627 u83 83) u111 111),Z2852,Z2852⟩,(R (R Z4076 u14 14) u78 78)⟩,⟨⟨(R u71 Z736 71),(R Z5473 u45 45),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6741 u68 68),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u121 Z3059 121),(R (R Z4745 u14 14) u78 78)⟩,⟨⟨(R u23 (R u7 Z1135 7) 23),Z5624,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u42 Z2244 42),Z6905,(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3424,Z4900⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5029 u14 14) u45 45) u48 48) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u126 Z1541 126),Z5868,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2695 116),(R Z7244 u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3827⟩,⟨⟨Z503,(R Z5319 u45 45),Z503,Z503⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z6430 u83 83),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7727 u88 88) u111 111),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4206⟩,⟨⟨(R Z806 u78 78),Z5496,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z2061,(R Z6786 u68 68),Z2061,Z2061⟩,(R u126 Z3199 126),Z4794⟩,⟨⟨(R u57 Z1244 57),Z5649,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2286,Z7018,Z2286,Z2286⟩,Z3495,(R (R Z4935 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5045 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1586,(R Z6010 u68 68),Z1586,Z1586⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7436 u88 88),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3864⟩,⟨⟨Z547,Z5362,Z547,Z547⟩,⟨Z1829,(R Z6512 u88 88),Z1829,Z1829⟩,⟨(R u121 Z2953 121),(R Z7827 u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4478⟩,⟨⟨(R Z887 u20 20),Z5520,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u121 Z2125 121),(R (R (R Z6815 u68 68) u83 83) u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3263 u111 111),Z4835⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5696,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2500,(R (R Z7084 u82 82) u88 88),Z2500,Z2500⟩,Z3589,(R (R Z4953 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5213,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u92 Z1633 92),Z6200,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7563 u82 82),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,(R Z4018 u45 45)⟩,⟨⟨(R u92 Z584 92),Z5429,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u102 Z1900 102),Z6638,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u57 Z3019 57),(R Z4666 u48 48)⟩,⟨⟨Z1077,Z5578,Z1077,Z1077⟩,⟨Z2198,(R Z6855 u68 68),Z2198,Z2198⟩,Z3327,(R Z4881 u45 45)⟩,⟨⟨(R u92 (R u84 Z1425 84) 92),Z5810,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u121 Z2538 121),(R Z7127 u88 88),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3656,(R (R Z4974 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4998 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1484,(R Z5846 u48 48),Z1484,Z1484⟩,⟨(R Z2634 u52 52),Z7198,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3783⟩,⟨⟨Z436,(R (R Z5285 u45 45) u48 48),Z436,Z436⟩,⟨(R Z1735 u38 38),(R Z6374 u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2859,Z7669,Z2859,Z2859⟩,(R (R (R Z4094 u14 14) u48 48) u78 78)⟩,⟨⟨(R u71 Z748 71),Z5478,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2007 71),(R Z6747 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4749 u14 14) u78 78)⟩,⟨⟨(R u23 (R u7 Z1143 7) 23),(R Z5630 u45 45),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2251,Z6939,Z2251,Z2251⟩,Z3441,(R (R Z4921 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5033 u14 14) u45 45) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1554,(R Z5962 u68 68),Z1554,Z1554⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7274,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3832⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z5326,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1813,(R (R Z6440 u83 83) u111 111),Z1813,Z1813⟩,⟨(R u116 Z2916 116),Z7772,(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4234⟩,⟨⟨(R Z810 u78 78),Z5501,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u102 Z2071 102),(R (R Z6794 u68 68) u82 82),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u126 Z3204 126),(R Z4806 u48 48)⟩,⟨⟨(R u57 Z1251 57),(R Z5673 u48 48),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2291 u106 106),Z7045,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3534,(R (R Z4939 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z5049 u14 14) u78 78),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1595,(R Z6050 u83 83),Z1595,Z1595⟩,⟨Z2758,Z7463,Z2758,Z2758⟩,Z3880⟩,⟨⟨Z553,(R Z5392 u45 45),Z553,Z553⟩,⟨(R Z1843 u52 52),(R Z6520 u88 88),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u121 Z2957 121),(R Z7843 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4498⟩,⟨⟨(R u23 Z1027 23),Z5528,(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R u42 Z2138 42),(R (R Z6830 u68 68) u88 88),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u126 Z3294 126),(R Z4842 u48 48)⟩,⟨⟨(R u92 Z1317 92),Z5700,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R (R Z2504 u110 110) u111 111),(R (R Z7096 u83 83) u88 88),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3596,(R (R (R Z4959 u14 14) u48 48) u78 78)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z5221,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1656 u88 88),(R Z6242 u83 83),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7605 u83 83),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z4034⟩,⟨⟨Z599,(R Z5436 u48 48),Z599,Z599⟩,⟨Z1914,(R (R Z6720 u68 68) u88 88),Z1914,Z1914⟩,(R u57 Z3029 57),Z4694⟩,⟨⟨(R Z1097 u30 30),Z5586,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2217,(R (R Z6860 u68 68) u111 111),Z2217,Z2217⟩,Z3339,(R Z4886 u48 48)⟩,⟨⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5817 u45 45) u48 48),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u121 Z2547 121),Z7148,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3670,(R (R Z4978 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5021 u14 14) u45 45) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1496,Z5857,Z1496,Z1496⟩,⟨(R u116 Z2642 116),(R Z7211 u82 82),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3789⟩,⟨⟨(R Z487 u78 78),(R Z5290 u45 45),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u102 Z1751 102),(R (R Z6408 u83 83) u88 88),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2873 u87 87),(R Z7705 u88 88),(R Z2873 u87 87),(R Z2873 u87 87)⟩,(R (R Z4106 u14 14) u78 78)⟩,⟨⟨(R (R (R (R Z780 u8 8) u14 14) u15 15) u48 48),(R Z5482 u45 45),(R (R (R (R Z780 u8 8) u14 14) u15 15) u48 48),(R (R (R (R Z780 u8 8) u14 14) u15 15) u48 48)⟩,⟨(R u71 Z2019 71),(R Z6756 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u116 (R u92 Z3115 92) 116),Z4772⟩,⟨⟨(R u23 (R u7 Z1149 7) 23),Z5641,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R u42 Z2258 42),(R Z6964 u83 83),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3469,(R (R Z4925 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5037 u14 14) u48 48) u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1560,(R (R Z5980 u68 68) u83 83),Z1560,Z1560⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7366,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3839⟩,⟨⟨Z531,Z5340,Z531,Z531⟩,⟨Z1817,(R Z6452 u88 88),Z1817,Z1817⟩,⟨(R u57 Z2941 57),Z7787,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4340 u45 45)⟩,⟨⟨(R u1 Z823 1),Z5507,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2081,(R (R Z6806 u68 68) u83 83),Z2081,Z2081⟩,Z3211,Z4812⟩,⟨⟨(R u121 Z1274 121),Z5679,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7069 u83 83),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3566,(R (R (R Z4945 u14 14) u48 48) u78 78)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R Z5053 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1603 u87 87),(R Z6118 u83 83),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2769,Z7485,Z2769,Z2769⟩,Z3884⟩,⟨⟨Z561,Z5409,Z561,Z561⟩,⟨(R u116 Z1850 116),(R Z6532 u88 88),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u121 Z2961 121),Z4510⟩,⟨⟨Z1058,(R Z5563 u45 45),Z1058,Z1058⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z6834 u68 68) u88 88),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,(R u126 Z3304 126),(R Z4869 u48 48)⟩,⟨⟨Z1355,Z5704,Z1355,Z1355⟩,⟨(R u57 Z2512 57),(R Z7103 u83 83),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3616,(R (R Z4963 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5234,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1689 65),Z6260,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u23 Z2829 23),(R Z7611 u83 83),(R u23 Z2829 23),(R u23 Z2829 23)⟩,(R (R Z4056 u14 14) u78 78)⟩,⟨⟨Z641,Z5440,Z641,Z641⟩,⟨(R u102 Z1954 102),(R (R Z6728 u68 68) u111 111),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u57 Z3033 57),(R (R Z4735 u14 14) u78 78)⟩,⟨⟨Z1110,Z5594,Z1110,Z1110⟩,⟨Z2225,(R Z6868 u68 68),Z2225,Z2225⟩,Z3353,Z4890⟩,⟨⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5821 u45 45) u48 48),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2556,Z7154,Z2556,Z2556⟩,Z3713,(R (R (R Z4984 u14 14) u48 48) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4989 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1447,(R Z5829 u45 45),Z1447,Z1447⟩,⟨(R (R Z2585 u54 54) u58 58),Z7163,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3757⟩,⟨⟨(R u65 Z421 65),Z5246,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1700 65),Z6316,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u23 Z2838 23),(R Z7622 u83 83),(R u23 Z2838 23),(R u23 Z2838 23)⟩,(R (R Z4070 u14 14) u78 78)⟩,⟨⟨(R Z650 u78 78),Z5451,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u102 Z1966 102),(R Z6736 u68 68),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u121 Z3056 121),(R (R Z4742 u14 14) u78 78)⟩,⟨⟨(R Z1127 u82 82),Z5621,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R Z2240 u111 111),(R Z6888 u83 83),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3373,Z4897⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5026 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u126 Z1533 126),Z5862,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2656,(R Z7227 u88 88),Z2656,Z2656⟩,Z3809⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5314,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1773,(R Z6424 u83 83),Z1773,Z1773⟩,⟨Z2878,(R Z7714 u88 88),Z2878,Z2878⟩,(R (R Z4116 u14 14) u78 78)⟩,⟨⟨Z803,(R Z5493 u48 48),Z803,Z803⟩,⟨(R (R (R Z2055 u8 8) u39 39) u48 48),(R (R Z6780 u68 68) u83 83),(R (R (R Z2055 u8 8) u39 39) u48 48),(R (R (R Z2055 u8 8) u39 39) u48 48)⟩,(R u126 (R u121 Z3157 121) 126),Z4782⟩,⟨⟨Z1235,Z5646,Z1235,Z1235⟩,⟨Z2277,(R Z6988 u88 88),Z2277,Z2277⟩,Z3488,(R (R Z4932 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5042 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1580,(R Z6000 u68 68),Z1580,Z1580⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7415 u83 83),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3861⟩,⟨⟨Z544,Z5349,Z544,Z544⟩,⟨Z1823,(R Z6506 u88 88),Z1823,Z1823⟩,⟨(R u121 Z2949 121),(R Z7800 u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4434⟩,⟨⟨Z882,Z5516,Z882,Z882⟩,⟨(R u57 Z2099 57),(R (R Z6812 u68 68) u83 83),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3259,(R Z4831 u48 48)⟩,⟨⟨Z1288,(R Z5690 u48 48),Z1288,Z1288⟩,⟨Z2497,(R Z7079 u111 111),Z2497,Z2497⟩,Z3574,(R (R Z4950 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5208,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6184 u83 83),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7548 u82 82),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3998⟩,⟨⟨(R u92 Z578 92),Z5426,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1871,Z6610,Z1871,Z1871⟩,(R u126 (R u121 Z2996 121) 126),Z4614⟩,⟨⟨Z1074,Z5573,Z1074,Z1074⟩,⟨Z2189,(R Z6851 u68 68),Z2189,Z2189⟩,Z3319,Z4875⟩,⟨⟨(R u92 Z1377 92),(R Z5798 u48 48),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u57 Z2524 57),(R Z7122 u88 88),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3642,(R (R (R Z4971 u14 14) u45 45) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4995 u14 14) u48 48) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5835 u45 45),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2611 u82 82),(R Z7189 u83 83),(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z3778⟩,⟨⟨(R u65 Z428 65),Z5255,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u42 Z1714 42),(R (R Z6358 u82 82) u88 88),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2853,(R Z7629 u83 83),Z2853,Z2853⟩,(R (R Z4086 u14 14) u78 78)⟩,⟨⟨(R u71 Z739 71),(R Z5474 u48 48),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6743 u68 68),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u121 Z3060 121),(R (R Z4746 u14 14) u78 78)⟩,⟨⟨(R u23 (R u7 Z1137 7) 23),(R (R Z5625 u45 45) u48 48),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u42 Z2245 42),(R Z6906 u88 88),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3425,Z4901⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5030 u14 14) u45 45) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u126 Z1544 126),Z5869,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7261,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3828⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5320 u48 48),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z6432 u83 83),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7729 u88 88),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4218⟩,⟨⟨(R Z807 u78 78),Z5497,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u102 Z2067 102),(R Z6788 u68 68),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u126 Z3200 126),Z4799⟩,⟨⟨(R u57 Z1245 57),Z5650,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2287,Z7038,Z2287,Z2287⟩,Z3527,(R (R Z4936 u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,(R (R Z5046 u14 14) u78 78),Z247,Z247⟩,⟨Z1589,(R Z6014 u68 68),Z1589,Z1589⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7439 u88 88),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3866⟩,⟨⟨Z548,Z5384,Z548,Z548⟩,⟨Z1831,(R Z6514 u88 88),Z1831,Z1831⟩,⟨(R u121 Z2954 121),Z7829,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4486 u48 48)⟩,⟨⟨(R u23 Z928 23),Z5523,(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R u121 Z2126 121),(R (R Z6817 u68 68) u83 83),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3291 126),Z4836⟩,⟨⟨(R (R Z1312 u28 28) u58 58),Z5697,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z7091 u82 82),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3591,(R (R Z4954 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5214 u45 45),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1635,Z6202,Z1635,Z1635⟩,⟨(R u126 Z2813 126),(R (R Z7584 u83 83) u88 88),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4022 u48 48)⟩,⟨⟨(R u92 Z588 92),Z5431,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u102 Z1902 102),Z6674,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u57 Z3020 57),Z4674⟩,⟨⟨Z1079,Z5580,Z1079,Z1079⟩,⟨Z2207,(R Z6856 u68 68),Z2207,Z2207⟩,Z3333,(R Z4882 u45 45)⟩,⟨⟨(R u92 Z1426 92),Z5811,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u121 Z2541 121),Z7141,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3658,(R (R Z4975 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4999 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1485,(R Z5852 u48 48),Z1485,Z1485⟩,⟨(R Z2635 u52 52),(R Z7203 u82 82),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3784⟩,⟨⟨Z440,(R Z5286 u45 45),Z440,Z440⟩,⟨(R u102 Z1739 102),(R Z6386 u82 82),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2862,(R Z7698 u88 88),Z2862,Z2862⟩,(R (R (R Z4096 u14 14) u48 48) u78 78)⟩,⟨⟨(R Z754 u111 111),Z5479,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u71 Z2010 71),(R Z6749 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4750 u14 14) u78 78)⟩,⟨⟨(R u23 (R u7 Z1145 7) 23),(R Z5631 u45 45),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2252,Z6942,Z2252,Z2252⟩,Z3443,(R (R Z4922 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5034 u14 14) u45 45) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1555 23),(R Z5972 u68 68),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7277,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3833⟩,⟨⟨Z522,Z5327,Z522,Z522⟩,⟨Z1814,(R Z6446 u83 83),Z1814,Z1814⟩,⟨(R u116 Z2921 116),Z7775,(R u116 Z2921 116),(R u116 Z2921 116)⟩,Z4322⟩,⟨⟨Z811,Z5502,Z811,Z811⟩,⟨(R u102 Z2072 102),(R (R (R Z6795 u68 68) u82 82) u88 88),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u126 Z3206 126),Z4807⟩,⟨⟨(R u121 Z1268 121),Z5676,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2292 u106 106),Z7049,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3547,(R (R Z4940 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u102 Z286 102),(R (R Z5050 u14 14) u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1598,Z6056,Z1598,Z1598⟩,⟨Z2761,(R Z7465 u111 111),Z2761,Z2761⟩,Z3881⟩,⟨⟨Z555,(R Z5395 u45 45),Z555,Z555⟩,⟨(R Z1844 u52 52),(R (R Z6522 u88 88) u111 111),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2958 121),Z7845,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4502⟩,⟨⟨Z1032,Z5530,Z1032,Z1032⟩,⟨(R u42 Z2140 42),(R (R Z6831 u68 68) u88 88),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u126 Z3301 126),Z4845⟩,⟨⟨(R u92 Z1326 92),Z5701,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R Z2506 u110 110),(R Z7099 u83 83),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3613,(R (R Z4960 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z5222,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u1 Z1663 1),(R Z6244 u83 83),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2825,(R Z7607 u83 83),Z2825,Z2825⟩,Z4038⟩,⟨⟨(R (R (R (R Z621 u5 5) u14 14) u15 15) u45 45),Z5437,(R (R (R (R Z621 u5 5) u14 14) u15 15) u45 45),(R (R (R (R Z621 u5 5) u14 14) u15 15) u45 45)⟩,⟨Z1923,(R Z6723 u68 68),Z1923,Z1923⟩,(R u57 Z3030 57),Z4698⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5589,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2219,(R Z6864 u68 68),Z2219,Z2219⟩,Z3341,(R Z4887 u48 48)⟩,⟨⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5818 u45 45) u48 48),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u121 Z2548 121),(R Z7149 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696,(R (R Z4979 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z5022 u14 14) u48 48) u78 78),Z35,Z35⟩,⟨Z1497,Z5858,Z1497,Z1497⟩,⟨(R u116 Z2644 116),(R Z7220 u83 83),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3801⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5299,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u102 Z1757 102),(R Z6414 u83 83),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2874 u87 87),(R Z7707 u88 88),(R Z2874 u87 87),(R Z2874 u87 87)⟩,(R (R Z4108 u14 14) u78 78)⟩,⟨⟨(R (R (R Z783 u8 8) u15 15) u48 48),(R Z5485 u45 45),(R (R (R Z783 u8 8) u15 15) u48 48),(R (R (R Z783 u8 8) u15 15) u48 48)⟩,⟨(R u71 Z2022 71),(R Z6757 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u116 (R u92 Z3117 92) 116),Z4775⟩,⟨⟨(R u23 Z1184 23),Z5642,(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨Z2262,(R Z6965 u83 83),Z2262,Z2262⟩,Z3470,(R (R Z4928 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5038 u14 14) u48 48) u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u23 Z1562 23),(R (R Z5986 u68 68) u88 88),(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7379,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3854⟩,⟨⟨Z538,(R Z5344 u45 45),Z538,Z538⟩,⟨Z1818,Z6460,Z1818,Z1818⟩,⟨(R u57 Z2945 57),Z7790,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4358⟩,⟨⟨(R u65 Z854 65),Z5508,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2083,(R (R (R Z6807 u68 68) u83 83) u88 88),Z2083,Z2083⟩,(R (R Z3232 u61 61) u64 64),Z4813⟩,⟨⟨(R u121 Z1276 121),(R (R Z5680 u45 45) u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7071 u88 88),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3568,(R (R Z4946 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5054 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1604 u87 87),(R Z6126 u88 88),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2770,(R (R Z7494 u82 82) u83 83),Z2770,Z2770⟩,Z3886⟩,⟨⟨Z564,Z5416,Z564,Z564⟩,⟨(R u116 Z1852 116),Z6570,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u121 Z2962 121),(R Z4594 u48 48)⟩,⟨⟨Z1067,(R Z5564 u45 45),Z1067,Z1067⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z6835 u68 68) u88 88),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,(R u126 Z3305 126),Z4870⟩,⟨⟨Z1358,Z5705,Z1358,Z1358⟩,⟨(R u57 Z2515 57),(R Z7106 u83 83),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3617,(R (R Z4964 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5235,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1692 65),(R Z6298 u83 83),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2830,(R Z7613 u83 83),Z2830,Z2830⟩,(R (R Z4058 u14 14) u78 78)⟩,⟨⟨Z644,Z5441,Z644,Z644⟩,⟨(R u102 Z1956 102),(R Z6731 u68 68),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u57 Z3034 57),(R (R Z4736 u14 14) u78 78)⟩,⟨⟨(R (R Z1123 u82 82) u88 88),Z5595,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2230,(R Z6874 u68 68),Z2230,Z2230⟩,Z3355,Z4892⟩,⟨⟨(R u92 (R u84 Z1438 84) 92),(R Z5823 u45 45),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2560,(R Z7155 u111 111),Z2560,Z2560⟩,Z3715,(R (R Z4985 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24285 ok24285)
