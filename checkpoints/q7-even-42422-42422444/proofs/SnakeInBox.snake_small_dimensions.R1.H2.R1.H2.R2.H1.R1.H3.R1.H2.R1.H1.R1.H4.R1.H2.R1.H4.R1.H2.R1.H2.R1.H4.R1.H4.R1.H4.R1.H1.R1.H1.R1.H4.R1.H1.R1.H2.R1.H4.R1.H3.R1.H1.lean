import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s32035 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375473) (lf 155653) (lf 155653)) (node (lf 3422904355) (lf 1026906483659030556) (lf 3422904355) (lf 3422904355)) (node (lf 55531042021443) (lf 1035944469373567060) (lf 55531042021443) (lf 55531042021443)) (node (lf 58830516477995) (lf 107761535320076) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 9887652990688889487364) (lf 810742499986800684) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745452195) (lf 8043735273822407524396) (lf 11745452195) (lf 11745452195)) (node (lf 129755929673868) (lf 8855491117547673960538) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129856716849) (lf 107763548586026) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801187861) (lf 954868683447631936) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686353) (lf 954862082821095476) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070629994644) (lf 1103489670777962516) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 69826438225983)) (node (node (lf 1286173) (lf 1080992562489983082) (lf 1286173) (lf 1286173)) (node (lf 12819194011) (lf 8634058111277509328950) (lf 12819194011) (lf 12819194011)) (node (lf 53332690018385) (lf 7305577260705321746440) (lf 53332690018385) (lf 53332690018385)) (lf 3244331))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 9150593952646429409308) (lf 11611185315) (lf 11611185315)) (node (lf 6912925767) (lf 9371954912317672259668) (lf 6912925767) (lf 6912925767)) (node (lf 1071985919098699946) (lf 118757188632596) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302673) (lf 1053936877918584839) (lf 1302673) (lf 1302673)) (node (lf 130304007577771) (lf 8265123224305089069100) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972619) (lf 9371999954911015813216) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 972886383511928902) (lf 811059) (lf 811059))) (node (node (lf 14295670933) (lf 1008922873824018516) (lf 14295670933) (lf 14295670933)) (node (lf 3557187621) (lf 1144013269855027252) (lf 3557187621) (lf 3557187621)) (node (lf 8120901717) (lf 16442982432) (lf 8120901717) (lf 8120901717)) (lf 3260675)) (node (node (lf 87971467526284) (lf 8486276978811053899804) (lf 87971467526284) (lf 87971467526284)) (node (lf 69823216672799) (lf 9150666024534118629430) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709555343520) (lf 87970057289736) (lf 123709555343520) (lf 123709555343520)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 774704906874748956) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 7084360466799689891884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973254153) (lf 1026940568519524438) (lf 5973254153) (lf 5973254153)) (node (lf 69826572574823) (lf 90170691190816) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5435957261) (lf 98965375336500) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 9150611975841031946284) (lf 4228243495) (lf 4228243495)) (node (lf 16175079633) (lf 9372063008604333998182) (lf 16175079633) (lf 16175079633)) (node (lf 2007253) (lf 111063828348996) (lf 2007253) (lf 2007253))) (node (node (lf 12416458903) (lf 128649974693899) (lf 12416458903) (lf 12416458903)) (node (lf 11437512780695877238806) (lf 8855464075059188760628) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245001371) (lf 16443113520) (lf 122610245001371) (lf 122610245001371)) (lf 3211535)) (node (node (lf 12819095703) (lf 9371756723147742019612) (lf 12819095703) (lf 12819095703)) (node (lf 140200551833775) (lf 1116998268757917760) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772442787) (lf 936849886690279432) (lf 15772442787) (lf 15772442787)) (lf 3473751))) (node (node (node (lf 1122313) (lf 1026906483658555399) (lf 1122313) (lf 1122313)) (node (lf 12416589989) (lf 8412535047308448284716) (lf 12416589989) (lf 12416589989)) (node (lf 120410416439491) (lf 1080992560946430038) (lf 120410416439491) (lf 120410416439491)) (node (lf 140203907735759) (lf 12349374500) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7674638256168252833928) (lf 1116991672695062580) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11215908654132681342992) (lf 8264961099116549947444) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 1103500665089097736) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 114362765934666) (lf 17114783975) (lf 17114783975))) (node (node (lf 972865490509791368) (lf 1053965465221333003) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 136902151184567) (lf 8412580088802280210486) (lf 136902151184567) (lf 136902151184567)) (node (lf 105784551419033653416149022) (lf 1103503968992739416) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244315)) (node (node (lf 123708011454623) (lf 8486367050803601473564) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115221553312) (lf 8855464081656258527296) (lf 106115221553312) (lf 106115221553312)) (node (lf 61029808136231) (lf 114358336749576) (lf 61029808136231) (lf 61029808136231)) (lf 3424613)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1116978477548617756) (lf 15235063971) (lf 15235063971)) (node (lf 14295802051) (lf 1144030862041071700) (lf 14295802051) (lf 14295802051)) (node (lf 1630361895557480490) (lf 8191327223218675843084) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11611021453) (lf 954857684640038919) (lf 11611021453) (lf 11611021453)) (node (lf 1417261) (lf 8634031084182186917932) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 9372026973210245202010) (lf 6376005711) (lf 6376005711)) (node (lf 202317723467824) (lf 108863462883376) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 83418980840616371454885892) (lf 981890277923356683) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3691421747) (lf 8486457135990288580660) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 1103489670912180246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1720444884026638398)) (node (node (lf 1946378261) (lf 1144042957273284714) (lf 1946378261) (lf 1946378261)) (node (lf 12752076954) (lf 8855446061760190873654) (lf 12752076954) (lf 12752076954)) (node (lf 1585320401457315920) (lf 5903651732698609958920) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211569))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 9150611967044938924060) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177349128326) (lf 9150611997831264501844) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726061) (lf 12349259798) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433739) (lf 1116987274648551468) (lf 1433739) (lf 1433739)) (node (lf 130304007577765) (lf 8855419034664868462636) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 8855473108646722584676) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 972891881070067792) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283269) (lf 1035944471588290644) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 8634058110177997701172) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711885013) (lf 1103490771363348516) (lf 16711885013) (lf 16711885013)) (lf 3514795)) (node (node (lf 6375612447) (lf 9371720694350722990108) (lf 6375612447) (lf 6375612447)) (node (lf 12953575599) (lf 8412670166292385923136) (lf 12953575599) (lf 12953575599)) (node (lf 6778806339) (lf 7453232278088559411208) (lf 6778806339) (lf 6778806339)) (lf 3195211))) (node (node (node (lf 11074183301) (lf 810733698323546123) (lf 11074183301) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 8264952087519248678956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1477229061658411016) (lf 1144034160575987798) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 69826572574767) (lf 96767761055776) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3288604689) (lf 1026919680147488820) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 9150620983040286703660) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898670224) (lf 9372063014101892137072) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147495) (lf 118760409858116) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139159) (lf 136347495612427) (lf 14564139159) (lf 14564139159)) (node (lf 135802505322663) (lf 8855473082258443518004) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410617757850) (lf 1103500668712976446) (lf 120410617757850) (lf 120410617757850)) (lf 3326223)) (node (node (lf 1318945) (lf 8043600157037493141532) (lf 1318945) (lf 1318945)) (node (lf 4362592305) (lf 8486484164185122619456) (lf 4362592305) (lf 4362592305)) (node (lf 195719848542276) (lf 7305766411889671651336) (lf 195719848542276) (lf 195719848542276)) (lf 3440987))) (node (node (node (lf 1138699) (lf 1035913683047514123) (lf 1138699) (lf 1138699)) (node (lf 828759099600830600) (lf 9371765739143089799212) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15906513099) (lf 8412724223781565628506) (lf 15906513099) (lf 15906513099)) (node (lf 131407411994799) (lf 12349390886) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1812127763) (lf 864791188308672523) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 9150404814656219037748) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 1103469879031496716) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 130855843250256) (lf 2039929) (lf 2039929))) (node (node (lf 972878685320413320) (lf 1053967664244621323) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953526453) (lf 9371810780636921724982) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195679) (lf 16443621486) (lf 123710025195679) (lf 123710025195679)) (lf 3522845)) (node (node (lf 106113677893777) (lf 9371810766343270563868) (lf 106113677893777) (lf 106113677893777)) (node (lf 13356277955) (lf 8855473088855513284672) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 130851011411976) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408231)))) (node (node (node (node (lf 1335429) (lf 3473779) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 8634058096983858167836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295801989) (lf 8855419056655101018196) (lf 14295801989) (lf 14295801989)) (node (lf 130307900137643) (lf 891813891221798932) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 11611119757) (lf 981879282806915079) (lf 11611119757) (lf 11611119757)) (node (lf 3020251173) (lf 981879282807259180) (lf 3020251173) (lf 3020251173)) (node (lf 7449731147) (lf 9150612004428334268512) (lf 7449731147) (lf 7449731147)) (node (lf 132507124990128) (lf 999903583229689918) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 99516339626131) (lf 1035933476472012864) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 9371900851529957670964) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 1103469879971020826) (lf 53332287348821) (lf 53332287348821)) (lf 140204243271902)) (node (node (lf 88521223397525) (lf 6641602571436743295004) (lf 88521223397525) (lf 88521223397525)) (node (lf 532525) (lf 8634103147273783115830) (lf 532525) (lf 532525)) (node (lf 123710025179345) (lf 6125039683181291503624) (lf 123710025179345) (lf 123710025179345)) (lf 3391797))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 9150620974244193681436) (lf 15369347237) (lf 15369347237)) (node (lf 5436399685) (lf 9150621005030519259220) (lf 5436399685) (lf 5436399685)) (node (lf 1941733) (lf 108861718052886) (lf 1941733) (lf 1941733))) (node (node (lf 1695879) (lf 864790093561856052) (lf 1695879) (lf 1695879)) (node (lf 1062944631225090188) (lf 8486511174787770613804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192783) (lf 9371999957110039068772) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023635) (lf 1071975470918910040) (lf 2023635) (lf 2023635))) (node (node (lf 10256632915856606773254) (lf 1117009264881107028) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1098977826827436180) (lf 8412724202890844700724) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909905995) (lf 16443031590) (lf 52232909905995) (lf 52232909905995)) (lf 3211529)) (node (node (lf 6375596055) (lf 810733700605444124) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117047) (lf 9150539929242110165056) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504023779) (lf 7305676339897124077576) (lf 15504023779) (lf 15504023779)) (lf 3391829))) (node (node (node (lf 73735) (lf 954848891969896476) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 8855247897879028072492) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175256455500754599946) (lf 1117015860944044118) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 110621361578709332299202606) (lf 7674728328156437577760) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10805715085) (lf 1035926877187244043) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 9371999926323713490988) (lf 16040452267) (lf 16040452267)) (node (lf 5704933395) (lf 1103473177297993736) (lf 5704933395) (lf 5704933395)) (node (lf 8523800663) (lf 7969930297422576746566) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416360585) (lf 1035947767908483083) (lf 12416360585) (lf 12416360585)) (node (lf 9076626847213796245654) (lf 9150639001836842729524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 16443277380) (lf 69825498701915) (lf 69825498701915)) (lf 3162391)) (node (node (lf 10625612834976808796176) (lf 8855256896282189807644) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691389105) (lf 9371927879724791709760) (lf 106115691389105) (lf 106115691389105)) (node (lf 195719848296484) (lf 7453376393276635529224) (lf 195719848296484) (lf 195719848296484)) (lf 3342687))) (node (node (node (lf 614411) (lf 1080949679992307719) (lf 614411) (lf 614411)) (node (lf 101166882259080) (lf 8265006130714777223212) (lf 101166882259080) (lf 101166882259080)) (node (lf 15906463885) (lf 9371954915616207143002) (lf 15906463885) (lf 15906463885)) (node (lf 140203773452463) (lf 108862791794726) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013707411) (lf 1026920777309929483) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 8043645206227906461748) (lf 12953460909) (lf 12953460909)) (node (lf 12544182333624451366932) (lf 1103489670241091596) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 25233924184)) (node (node (lf 10671595675) (lf 1053968763756265483) (lf 10671595675) (lf 10671595675)) (node (lf 16711622837) (lf 981884780365398070) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612319) (lf 6493884492663606050824) (lf 140202699612319) (lf 140202699612319)) (lf 3277089)) (node (node (lf 15100813457) (lf 8412670146501176623132) (lf 15100813457) (lf 15100813457)) (node (lf 13624729795) (lf 9150639008433912496192) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 8781343810401557757964) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391851)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 8412724189696705167388) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 8486511196778003169364) (lf 1630279) (lf 1630279)) (node (lf 1071986469458690250) (lf 7674737328758622568468) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 647215) (lf 1008900880973791243) (lf 647215) (lf 647215)) (node (lf 3288702989) (lf 1053936877918928940) (lf 3288702989) (lf 3288702989)) (node (lf 14027448519) (lf 9150621011627589025888) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 999906881764573252) (lf 974947) (lf 974947))) (node (node (lf 12147990677) (lf 1116998269764829248) (lf 12147990677) (lf 12147990677)) (node (lf 1499315) (lf 1035926877187522612) (lf 1499315) (lf 1499315)) (node (lf 66526963769431) (lf 1103492969715548186) (lf 66526963769431) (lf 66526963769431)) (lf 1148553160883421374)) (node (node (lf 720662262378037388) (lf 774704903586414620) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 368669) (lf 9371981917422762115126) (lf 368669) (lf 368669)) (node (lf 123709958062288) (lf 7305631303900850290696) (lf 123709958062288) (lf 123709958062288)) (lf 3277119))) (node (node (node (lf 4630683653) (lf 9060401163) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 9150666010240467468316) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436399625) (lf 9371999948313946046548) (lf 5436399625) (lf 5436399625)) (node (lf 62129856929895) (lf 87971265249306) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7600842271574581133446) (lf 954862082686615563) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 9371954890327439704108) (lf 4228259887) (lf 4228259887)) (node (lf 12396716473473078771728) (lf 9150639029324633423974) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1728691) (lf 108864402407486) (lf 1728691) (lf 1728691))) (node (node (lf 10805764245) (lf 125351037157387) (lf 10805764245) (lf 10805764245)) (node (lf 34638307581975) (lf 9150593965840568942644) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224209946) (lf 1103489672657010736) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178765)) (node (node (lf 14966595743) (lf 8486313007608072929308) (lf 14966595743) (lf 14966595743)) (node (lf 12819292319) (lf 1026926274868330560) (lf 12819292319) (lf 12819292319)) (node (lf 15772475619) (lf 7453277314084833198088) (lf 15772475619) (lf 15772475619)) (lf 3539285))) (node (node (node (lf 1122439) (lf 1008892084880637959) (lf 1122439) (lf 1122439)) (node (lf 11208532105) (lf 7822239236948668891180) (lf 11208532105) (lf 11208532105)) (node (lf 15772278987) (lf 1117018059967332438) (lf 15772278987) (lf 15772278987)) (node (lf 132507192090831) (lf 8191246169420499304480) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14026940553) (lf 1053941275965161483) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 7084369478396991160372) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 1103489669972656136) (lf 6107586627) (lf 6107586627)) (node (lf 7986667575) (lf 118760544075846) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942537) (lf 1117012562409111563) (lf 14563942537) (lf 14563942537)) (node (lf 12416639157) (lf 9372062981116543303732) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701903) (lf 16443293766) (lf 69825498701903) (lf 69825498701903)) (lf 3293463)) (node (node (lf 106113677910173) (lf 864776896133988380) (lf 106113677910173) (lf 106113677910173)) (node (lf 869299194036617376) (lf 9150593972437638709312) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9003074083391570215076) (lf 108860778528776) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490145))) (node (node (node (lf 1663115) (lf 1144000075715018759) (lf 1663115) (lf 1663115)) (node (lf 11745468587) (lf 8855301941074556616748) (lf 11745468587) (lf 11745468587)) (node (lf 15906414733) (lf 9371972930014716657754) (lf 15906414733) (lf 15906414733)) (node (lf 9372026984762365821102) (lf 122056931524646) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12013756563) (lf 1053942377691824182) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607917) (lf 8633941016587685855284) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307415701) (lf 1103472078591655956) (lf 119311307415701) (lf 119311307415701)) (lf 136905573990584)) (node (node (lf 14698127515) (lf 1117019159478976523) (lf 14698127515) (lf 14698127515)) (node (lf 16711688377) (lf 1080963973643943990) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 7969624018563054534664) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211559)) (node (node (lf 1335331) (lf 9150539909450900865052) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 9372062987713613070400) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 93467883945996) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539307))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 1035913683047989276) (lf 11208532131) (lf 11208532131)) (node (lf 6778691653) (lf 1053958868151484500) (lf 6778691653) (lf 6778691653)) (node (lf 1630363545429098570) (lf 8191246158425383026700) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 9731940485) (lf 810742494416699403) (lf 9731940485) (lf 9731940485)) (node (lf 15772016811) (lf 8265096202707324796972) (lf 15772016811) (lf 15772016811)) (node (lf 129756332327052) (lf 9150639022727563657306) (lf 129756332327052) (lf 129756332327052)) (node (lf 202317723713616) (lf 108863060230186) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 46732801122309) (lf 105562176667712) (lf 46732801122309) (lf 46732801122309)) (node (lf 132504104607889) (lf 8043735278220454035508) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775720983) (lf 1103490770289606676) (lf 52232775720983) (lf 52232775720983)) (lf 1720444884563640414)) (node (node (lf 18143888236565) (lf 1080992560946429963) (lf 18143888236565) (lf 18143888236565)) (node (lf 12013887643) (lf 9150566945342316298294) (lf 12013887643) (lf 12013887643)) (node (lf 53332690018337) (lf 81372987424776) (lf 53332690018337) (lf 53332690018337)) (lf 3309867))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 12148056227) (lf 9371954881531346681884) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768159698950) (lf 8486529211176512684116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177963) (lf 122055723565076) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433745) (lf 1053936879865249836) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 8412697176895033917484) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 9150666047623862812768) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 999907981276201030) (lf 679987) (lf 679987))) (node (node (lf 99516339626117) (lf 1008922871206674443) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187605) (lf 8265123228703135580212) (lf 3557187605) (lf 3557187605)) (node (lf 8120967257) (lf 1103475378200330276) (lf 8120967257) (lf 8120967257)) (lf 3293443)) (node (node (lf 2214846491) (lf 8633850931400998748188) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893667069982) (lf 954868679890862144) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1859683) (lf 90169080578056) (lf 1859683) (lf 1859683)) (lf 3408201))) (node (node (node (lf 10000375941) (lf 774704900767711243) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 7822230229749414133804) (lf 1368103) (lf 1368103)) (node (lf 5973352457) (lf 1053962166686400598) (lf 5973352457) (lf 5973352457)) (node (lf 62129856897103) (lf 91270202834976) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2214731785) (lf 981883680853491723) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 9371972904725949218860) (lf 7449468967) (lf 7449468967)) (node (lf 15101206673) (lf 9150666053121420951658) (lf 15101206673) (lf 15101206673)) (node (lf 2007221) (lf 8191291225207982391364) (lf 2007221) (lf 2007221))) (node (node (lf 14563942551) (lf 131950455947350) (lf 14563942551) (lf 14563942551)) (node (lf 11437512784544503480342) (lf 9150611980239078457396) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122060489244874) (lf 134704671424600) (lf 122060489244874) (lf 122060489244874)) (lf 3244303)) (node (node (lf 14966579351) (lf 7084369465202851627036) (lf 14966579351) (lf 14966579351)) (node (lf 140200551833759) (lf 1144019866924793920) (lf 140200551833759) (lf 140200551833759)) (node (lf 8634112179769926238370) (lf 972878683709308936) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490135))) (node (node (node (lf 1188959098322862084) (lf 1026906486007955484) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879620745) (lf 8633895976193365557292) (lf 11879620745) (lf 11879620745)) (node (lf 129207314768067) (lf 1117021358502264918) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203907735727) (lf 8191246171619522560036) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1543675923) (lf 1116991671687872523) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 8412535051706494795828) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569923) (lf 1103503963624030216) (lf 14698569923) (lf 14698569923)) (node (lf 17114783927) (lf 8191327257303536304202) (lf 17114783927) (lf 17114783927))) (node (node (lf 972878685320429716) (lf 1117015861950873696) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1515703) (lf 8486367065097252634678) (lf 1515703) (lf 1515703)) (node (lf 105785658228184424395685918) (lf 16443441240) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3277083)) (node (node (lf 10805813393) (lf 8633941003393546321948) (lf 10805813393) (lf 10805813393)) (node (lf 4765294659) (lf 9150611986836148224064) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 8191327221019652587528) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457381)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 8265123215508996046876) (lf 11476983971) (lf 11476983971)) (node (lf 15369543875) (lf 8412697198885266473044) (lf 15369543875) (lf 15369543875)) (node (lf 13355938164155175485482) (lf 122055186694156) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 95118293049477) (lf 954857688062918700) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 8855392013067104190508) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 9372063002007264231514) (lf 7449747535) (lf 7449747535)) (node (lf 132507191877809) (lf 114361021104176) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10537312403) (lf 1008911876090232843) (lf 10537312403) (lf 10537312403)) (node (lf 3691405347) (lf 8634031088580233429044) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038939215151126) (lf 1103490770423824406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204310388959)) (node (node (lf 18143888187405) (lf 1117024658043895920) (lf 18143888187405) (lf 18143888187405)) (node (lf 11946770586) (lf 9150593966940080570422) (lf 11946770586) (lf 11946770586)) (node (lf 1585320401457315872) (lf 7305604282303086018568) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3309873))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 125906229436579) (lf 9371972895929856196636) (lf 125906229436579) (lf 125906229436579)) (node (lf 126457193447558) (lf 9371972926716181774420) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175177957) (lf 8191237156723686408214) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695883) (lf 1116987273641295883) (lf 1695883) (lf 1695883)) (node (lf 130303739076749) (lf 9150566939844758159404) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 9150621013826612281444) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 13960151120) (lf 2007251) (lf 2007251))) (node (node (lf 7822230220957683957892) (lf 1035944469373550603) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098979476296319140) (lf 8855419039062914973748) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711950553) (lf 1103500666968145956) (lf 16711950553) (lf 16711950553)) (lf 3547567)) (node (node (lf 2080595991) (lf 6715425576528734748700) (lf 2080595991) (lf 2080595991)) (node (lf 12953575583) (lf 8486457142587358347328) (lf 12953575583) (lf 12953575583)) (node (lf 6778806307) (lf 7674593206973476683784) (lf 6778806307) (lf 6778806307)) (lf 3244363))) (node (node (node (lf 13221666949) (lf 819740903148535836) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 8412526040109193527340) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 1026943867054456918) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 891813892027105312) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436088337) (lf 1026919677798285323) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 9371981911925203976236) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 1103458883646619656) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 122058944790596) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805747849) (lf 139647037456470) (lf 10805747849) (lf 10805747849)) (node (lf 7010591510958326464662) (lf 9150620987438333214772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999919527894007962) (lf 16443228222) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195157)) (node (node (lf 53330676293663) (lf 8264961085922410414108) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592289) (lf 8634058116775067467840) (lf 4362592289) (lf 4362592289)) (node (lf 195719848542244) (lf 104462731952136) (lf 195719848542244) (lf 195719848542244)) (lf 3473755))) (node (node (node (lf 106507) (lf 1053928081825431559) (lf 106507) (lf 106507)) (node (lf 101166882275492) (lf 7822284272944942678060) (lf 101166882275492) (lf 101166882275492)) (node (lf 14027415693) (lf 8634085152666482901082) (lf 14027415693) (lf 14027415693)) (node (lf 140203773485263) (lf 7674728331454972461094) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422773267) (lf 954863185621057590) (lf 3422773267) (lf 3422773267)) (node (lf 12953460911) (lf 9371765743541136310324) (lf 12953460911) (lf 12953460911)) (node (lf 48933972254741) (lf 1103472078054785036) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161176) (lf 130856380121176) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1269787) (lf 1080989263955099748) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 954863182332723254) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862863) (lf 5682227753418909384712) (lf 140202833862863) (lf 140202833862863)) (lf 3178785)) (node (node (lf 123705863938193) (lf 954848888681562140) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624713411) (lf 9150620994035402981440) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 81373255860236) (lf 135805726941383) (lf 135805726941383)) (lf 3424615)))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 8855419025868775440412) (lf 1351717) (lf 1351717)) (node (lf 15369543813) (lf 9150566961834990714964) (lf 15369543813) (lf 15369543813)) (node (lf 131407411962059) (lf 936849887495585812) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 6346382602072256233604) (lf 981879285827190828) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 1008900880974135340) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 9371972933313251541088) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367919390896) (lf 12752191550) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117108525670547) (lf 1035933474257109003) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482931) (lf 981883680853770292) (lf 1482931) (lf 1482931)) (node (lf 5973401685) (lf 1103475377529241626) (lf 5973401685) (lf 5973401685)) (lf 140204243271870)) (node (node (lf 88521223397517) (lf 6715389547731715719196) (lf 88521223397517) (lf 88521223397517)) (node (lf 532509) (lf 8855464076158700388406) (lf 532509) (lf 532509)) (node (lf 123710025179297) (lf 6272613635771236352008) (lf 123710025179297) (lf 123710025179297)) (lf 3522869))) (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 8855491083462813499420) (lf 12148056197) (lf 12148056197)) (node (lf 5973270597) (lf 9371981933915436531796) (lf 5973270597) (lf 5973270597)) (node (lf 15906676909) (lf 114359276273686) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433759) (lf 864790088797028363) (lf 1433759) (lf 1433759)) (node (lf 1062946280693858444) (lf 8634085127377715462188) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7584096337) (lf 9150666049822886068324) (lf 7584096337) (lf 7584096337)) (node (lf 2023603) (lf 14899675230) (lf 2023603) (lf 2023603))) (node (node (lf 10256777031044682629126) (lf 1117009263874179083) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1098979476296204436) (lf 8486511179185817124916) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232909840411) (lf 1103478677137915946) (lf 52232909840411) (lf 52232909840411)) (lf 3227913)) (node (node (lf 6375858207) (lf 8043591149838238384156) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117039) (lf 9371900858127027437632) (lf 140200686117039) (lf 140200686117039)) (node (lf 15772459235) (lf 7453250292487068925960) (lf 15772459235) (lf 15772459235)) (lf 3424597))) (node (node (node (lf 188423) (lf 85770967367708) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 9150395803058917769260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328513094792527882) (lf 1144037459110920278) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 110621361574202983892762670) (lf 7969876233336327274528) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 11879456909) (lf 1035926879670681652) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 9150666019036560490540) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 1103478674856214536) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 114362497499206) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563844233) (lf 1053962168632688730) (lf 14563844233) (lf 14563844233)) (node (lf 9076653869361651826838) (lf 9371999930721760002100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690001999) (lf 1103496271203270726) (lf 53332690001999) (lf 53332690001999)) (lf 3211543)) (node (node (lf 10625756950164884652048) (lf 9150404801462079504412) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691389089) (lf 8412724209487914467392) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099008066820260036) (lf 7674737322161552801800) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375457))) (node (node (node (lf 1155211) (lf 1080949681536499740) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 8412580083304722071596) (lf 1400875) (lf 1400875)) (node (lf 15906513093) (lf 8634103167064992415834) (lf 15906513093) (lf 15906513093)) (node (lf 9372026984762366017742) (lf 7674755353052736733222) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14161191059) (lf 1035927978913873974) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 8265006135112823734324) (lf 11879686289) (lf 11879686289)) (node (lf 1531270608053633044) (lf 1103490769752735756) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 136905708437720)) (node (node (lf 120407194837147) (lf 1080990363466727526) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 1026920777310191670) (lf 16711622837) (lf 16711622837)) (node (lf 1144037465621479630) (lf 7231754255613330292744) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3326241)) (node (node (lf 15101075617) (lf 8486457122796149047324) (lf 15101075617) (lf 15101075617)) (node (lf 14161600707) (lf 9371999937318829768768) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 6493974566855176880140) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3441003)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 55528357404677) (lf 8486511165991677591580) (lf 55528357404677) (lf 55528357404677)) (node (lf 5839052867) (lf 8634085149367948017748) (lf 5839052867) (lf 5839052867)) (node (lf 1071986469458690218) (lf 108861583835156) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 81605370723245044590002182) (lf 1026915279751708679) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068262641749675245580) (lf 1080958476085805100) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966989007) (lf 9371981940512506298464) (lf 14966989007) (lf 14966989007)) (node (lf 974931) (lf 13154844740) (lf 974931) (lf 974931))) (node (node (lf 14295474325) (lf 1116998268757737483) (lf 14295474325) (lf 14295474325)) (node (lf 1466531) (lf 1053941275965440052) (lf 1466531) (lf 1466531)) (node (lf 8120901719) (lf 1103472079396962336) (lf 8120901719) (lf 8120901719)) (lf 3162371)) (node (node (lf 87971467575444) (lf 8043555121041219354652) (lf 87971467575444) (lf 87971467575444)) (node (lf 1564735) (lf 8855491097756464660534) (lf 1564735) (lf 1564735)) (node (lf 123709958062240) (lf 7453205256490795139080) (lf 123709958062240) (lf 123709958062240)) (lf 3309887))) (node (node (node (lf 4630814725) (lf 123154362793995) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 9372026939125384740892) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973270537) (lf 9150666041026793046100) (lf 5973270537) (lf 5973270537)) (node (lf 69826572574827) (lf 891813891624452122) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1140957193) (lf 954862086377865268) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 8486529189186280128556) (lf 7449485359) (lf 7449485359)) (node (lf 15101206735) (lf 9371999958209550696550) (lf 15101206735) (lf 15101206735)) (node (lf 1108019663920054450) (lf 8781587032269226901566) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12416376981) (lf 125353654517846) (lf 12416376981) (lf 12416376981)) (node (lf 11437260579116744491030) (lf 9371954894725486215220) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1558295504352788506) (lf 1103490772168654896) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195149)) (node (node (lf 10671579287) (lf 8633886960198017777692) (lf 10671579287) (lf 10671579287)) (node (lf 17114325175) (lf 1035933474257289280) (lf 17114325175) (lf 17114325175)) (node (lf 15504007363) (lf 96766150443016) (lf 15504007363) (lf 15504007363)) (lf 3359063))) (node (node (node (lf 1237127) (lf 1008892087498440732) (lf 1237127) (lf 1237127)) (node (lf 12416589991) (lf 819749695953223724) (lf 12416589991) (lf 12416589991)) (node (lf 14698504387) (lf 1144039658134208598) (lf 14698504387) (lf 14698504387)) (node (lf 132507192090799) (lf 108862389141536) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879587985) (lf 1053941278180196404) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446959) (lf 7822239241346715402292) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107586579) (lf 1103490769484300296) (lf 6107586579) (lf 6107586579)) (node (lf 17114800375) (lf 8781623065464292442182) (lf 17114800375) (lf 17114800375))) (node (node (lf 14564139169) (lf 1144034161180262490) (lf 14564139169) (lf 14564139169)) (node (lf 12416639157) (lf 7822284278442500816950) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701855) (lf 16443326538) (lf 69825498701855) (lf 69825498701855)) (lf 3326231)) (node (node (lf 123705863954589) (lf 8043645193033766928412) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115624272048) (lf 9371954901322555981888) (lf 106115624272048) (lf 106115624272048)) (node (lf 1099008066820014244) (lf 8781541966586139164680) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3514795))) (node (node (node (lf 1155085) (lf 1144000076319801372) (lf 1155085) (lf 1155085)) (node (lf 129204361732267) (lf 9150449846254446313516) (lf 129204361732267) (lf 129204361732267)) (node (lf 129756332376260) (lf 8634112174264247173210) (lf 129756332376260) (lf 129756332376260)) (node (lf 9372026984762097385646) (lf 96768432144426) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161240211) (lf 1116992771199516683) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 8855301945472603127860) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098997070630109380) (lf 1103475377126588436) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2007277)) (node (node (lf 14698143899) (lf 1117019160754192486) (lf 14698143899) (lf 14698143899)) (node (lf 2039993) (lf 1116992771199778870) (lf 2039993) (lf 2039993)) (node (lf 1144037465621381278) (lf 8190984947447971807240) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3227943)) (node (node (lf 2617548835) (lf 9371900838335818137628) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 981901273039814740) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1925227) (lf 891813890684928012) (lf 1925227) (lf 1925227)) (lf 3285391))))) (node (node (node (node (node (lf 286731) (lf 3441009) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 1053928081825906716) (lf 11476967587) (lf 11476967587)) (node (lf 5704818693) (lf 1080980466318360660) (lf 5704818693) (lf 5704818693)) (node (lf 1630363545429098538) (lf 108861046964236) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 95118293082253) (lf 864785695515344940) (lf 95118293082253) (lf 95118293082253)) (node (lf 15771984035) (lf 8412670155297269645356) (lf 15771984035) (lf 15771984035)) (node (lf 5436465227) (lf 9371999951612480929882) (lf 5436465227) (lf 5436465227)) (node (lf 202317723713584) (lf 891813893100847152) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10182836931262867980292) (lf 105558888153099) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8855301943827497320592) (lf 8265096207105371308084) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48934106488855) (lf 1103500665894404116) (lf 48934106488855) (lf 48934106488855)) (lf 1720444884563640382)) (node (node (lf 2214830107) (lf 1117021359509012586) (lf 2214830107) (lf 2214830107)) (node (lf 12752142506) (lf 8486511180285328752694) (lf 12752142506) (lf 12752142506)) (node (lf 53332689952801) (lf 7305586267904576503816) (lf 53332689952801) (lf 53332689952801)) (lf 3391789))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 15369281699) (lf 8634103132980131954716) (lf 15369281699) (lf 15369281699)) (node (lf 127007486173379) (lf 8634103163766457532500) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906726117) (lf 7231844335302459260950) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695889) (lf 1053936877918584843) (lf 1695889) (lf 1695889)) (node (lf 130303739125901) (lf 8486484153190006341676) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 9372026976508780085344) (lf 14966972615) (lf 14966972615)) (node (lf 1666396739890462770) (lf 13289062470) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108525670533) (lf 1008922874092453972) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557072917) (lf 8412697181293080428596) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930389) (lf 1103478676735262756) (lf 136904298930389) (lf 136904298930389)) (lf 3318163)) (node (node (lf 2214846487) (lf 8855211860285916020764) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719620923834398) (lf 8043735284817523802176) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6913040483) (lf 7231871349203642138632) (lf 6913040483) (lf 6913040483)) (lf 3457353))) (node (node (node (lf 11074117765) (lf 810733698323546119) (lf 11074117765) (lf 11074117765)) (node (lf 30239724199971) (lf 810742496698466348) (lf 30239724199971) (lf 30239724199971)) (node (lf 1477229061658427460) (lf 1080983764853276758) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 62129856897071) (lf 93469226123296) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3288473609) (lf 1008905281637974068) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 8634112148975479734316) (lf 11879702699) (lf 11879702699)) (node (lf 16174948497) (lf 9372026982006338224234) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 114362363281476) (lf 2023543) (lf 2023543))) (node (node (lf 12416376969) (lf 131950724382806) (lf 12416376969) (lf 12416376969)) (node (lf 105015777091751) (lf 9371972909123995729972) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489244826) (lf 134705074077790) (lf 122060489244826) (lf 122060489244826)) (lf 3260687)) (node (node (lf 14966841503) (lf 7822239228152575868956) (lf 14966841503) (lf 14966841503)) (node (lf 9371810785588483047582) (lf 8265123235300205346880) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876069) (lf 999900281473581064) (lf 1876069) (lf 1876069)) (lf 3359067))) (node (node (node (lf 1122437) (lf 1026906483658555403) (lf 1122437) (lf 1122437)) (node (lf 12416491657) (lf 8855256905078282829868) (lf 12416491657) (lf 12416491657)) (node (lf 8634058124478159274122) (lf 1117024657037197398) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773485287) (lf 114360215797796) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1812111379) (lf 1144013270459334708) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 8633895980591412068404) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 16442785800) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 118761215164496) (lf 16577781943) (lf 16577781943))) (node (node (lf 972878684649324680) (lf 1117015860944044043) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 16711622839) (lf 8633941017687197483062) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195727) (lf 16443490398) (lf 123710025195727) (lf 123710025195727)) (lf 3293467)) (node (node (lf 12953329821) (lf 8855301932278463594524) (lf 12953329821) (lf 12953329821)) (node (lf 5033730115) (lf 9371972915721065496640) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 118756383326216) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506533)))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 8412697168098940895260) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 8486484175180238897236) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407546245323) (lf 7674566191972782178324) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10537246853) (lf 954857684640038923) (lf 10537246853) (lf 10537246853)) (node (lf 3288703019) (lf 9150539918246993887276) (lf 3288703019) (lf 3288703019)) (node (lf 5302214727) (lf 8634103170363527299168) (lf 5302214727) (lf 5302214727)) (node (lf 132507057660081) (lf 8781650074967428808752) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12147925139) (lf 1026926274868150283) (lf 12147925139) (lf 12147925139)) (node (lf 3691405331) (lf 8855392017465150701620) (lf 3691405331) (lf 3691405331)) (node (lf 103367511405016791359471638) (lf 1103503964563554326) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 140204310257855)) (node (node (lf 2214830101) (lf 1117024657037197323) (lf 2214830101) (lf 2214830101)) (node (lf 104465551409306) (lf 9371954895824997842998) (lf 104465551409306) (lf 104465551409306)) (node (lf 1585320401457250336) (lf 7453178234893030866952) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3277107))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 8634112140179386712092) (lf 12148121765) (lf 12148121765)) (node (lf 126457663250566) (lf 8634112170965712289876) (lf 126457663250566) (lf 126457663250566)) (node (lf 1974509) (lf 7674737329858134196246) (lf 1974509) (lf 1974509))) (node (node (lf 1302663) (lf 819754091852234763) (lf 1302663) (lf 1302663)) (node (lf 1062946280693907620) (lf 9371927868729675431980) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510223439) (lf 9371981942711529554020) (lf 6510223439) (lf 6510223439)) (node (lf 2007219) (lf 999917876880851032) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 1053958870097805396) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319124) (lf 9150566944242804670516) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136354476007636) (lf 16443015204) (lf 136354476007636) (lf 136354476007636)) (lf 3383707)) (node (node (lf 4228112411) (lf 7084360458003596869660) (lf 4228112411) (lf 4228112411)) (node (lf 17114341567) (lf 8634031095177303195712) (lf 17114341567) (lf 17114341567)) (node (lf 7181492323) (lf 91268592222216) (lf 7181492323) (lf 7181492323)) (lf 3342673))) (node (node (node (lf 13221798021) (lf 864776899422322716) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 8486313016404165951532) (lf 15503581351) (lf 15503581351)) (node (lf 58829979639883) (lf 1035951066443415638) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324303) (lf 8191210140623480274976) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5436219409) (lf 1026919680415924276) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 8855491092258906521644) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 1103469878763061256) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 130855037943876) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416458901) (lf 139646433148939) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651925158) (lf 9371981916323250487348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1103490773510832196) (lf 1826911) (lf 1826911)) (lf 3227925)) (node (node (lf 53330676293661) (lf 8412535038512355262492) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 8855419045659984740416) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603336999258325028) (lf 7453367386077380771848) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490139))) (node (node (node (lf 221195) (lf 1053928083772227612) (lf 221195) (lf 221195)) (node (lf 96768164659336) (lf 864785692227010604) (lf 96768164659336) (lf 96768164659336)) (node (lf 15906463941) (lf 8855446081551400173658) (lf 15906463941) (lf 15906463941)) (node (lf 140203773485231) (lf 7969885243834116915238) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 100064618528822) (lf 10134659219) (lf 10134659219)) (node (lf 16174686383) (lf 7822284277342989189172) (lf 16174686383) (lf 16174686383)) (node (lf 1531272257522516036) (lf 1103475376589717516) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 25233924214)) (node (node (lf 10404098780955983101962) (lf 1080989262411497483) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 136902151184565) (lf 8634031089679745056822) (lf 136902151184565) (lf 136902151184565)) (node (lf 140202833862815) (lf 5903588682303826657288) (lf 140202833862815) (lf 140202833862815)) (lf 3211553)) (node (node (lf 123708011454621) (lf 8043735265026314502172) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161584323) (lf 9371981922920320254016) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 7231799293808627335180) (lf 131407143297191) (lf 131407143297191)) (lf 3457383)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 55528357404707) (lf 9150566931048665137180) (lf 55528357404707) (lf 55528357404707)) (node (lf 125908377182341) (lf 9371927890719907987540) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407411962027) (lf 12349243412) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647185) (lf 981879282806915083) (lf 647185) (lf 647185)) (node (lf 3288703013) (lf 1026915279752052780) (lf 3288703013) (lf 3288703013)) (node (lf 7449862223) (lf 8634112177562782056544) (lf 7449862223) (lf 7449862223)) (node (lf 132507124760752) (lf 891820490707484740) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117110136283283) (lf 1053947873035026443) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 1008905279020646452) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 1103486372645683226) (lf 66526426882133) (lf 66526426882133)) (lf 140204243140798)) (node (node (lf 86322065875085) (lf 7084324429206577840156) (lf 86322065875085) (lf 86322065875085)) (node (lf 434221) (lf 8855473083357955145782) (lf 434221) (lf 434221)) (node (lf 123710025113761) (lf 6493974564656153624584) (lf 123710025113761) (lf 123710025113761)) (lf 3359031))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 9150638988642703196188) (lf 15369412773) (lf 15369412773)) (node (lf 4765294601) (lf 8855491114249139077204) (lf 4765294601) (lf 4765294601)) (node (lf 1941677) (lf 8781587010278994346006) (lf 1941677) (lf 1941677))) (node (node (lf 1695903) (lf 864790093830291508) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 8855446056262632734764) (lf 3288719403) (lf 3288719403)) (node (lf 6510223377) (lf 9372026978707803340900) (lf 6510223377) (lf 6510223377)) (node (lf 1859795) (lf 1071978769453793374) (lf 1859795) (lf 1859795))) (node (node (lf 12282159251) (lf 123154362794070) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 8634085131775761973300) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275530) (lf 1103500667370799146) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260681)) (node (node (lf 10805829787) (lf 8264952078723155656732) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117023) (lf 981890277923536960) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789635) (lf 93467615510536) (lf 15369789635) (lf 15369789635)) (lf 3473749))) (node (node (node (lf 319495) (lf 981870486713761799) (lf 319495) (lf 319495)) (node (lf 11879637157) (lf 9371756731943835041836) (lf 11879637157) (lf 11879637157)) (node (lf 13893198019) (lf 1035953265466703958) (lf 13893198019) (lf 13893198019)) (node (lf 132507192090855) (lf 8191237162221244547104) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14026940557) (lf 1053941275965161479) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 9372026947921477763116) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 134702523547656) (lf 5839151171) (lf 5839151171)) (node (lf 7986798679) (lf 8781587036667273412678) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139157) (lf 1053962166686400523) (lf 14564139157) (lf 14564139157)) (node (lf 9076653868811560468630) (lf 9150666023434607001652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701911) (lf 1103500669249847366) (lf 69825498701911) (lf 69825498701911)) (lf 3227927)) (node (node (lf 10625756967207516225552) (lf 9371765730346996776988) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691323553) (lf 8486511185782886891584) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008066820260004) (lf 7969885227341442498568) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3408225))) (node (node (node (lf 1269899) (lf 1116978478555529244) (lf 1269899) (lf 1269899)) (node (lf 10994466657705893576714) (lf 8486367059599694495788) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027366541) (lf 8855464095949909688410) (lf 14027366541) (lf 14027366541)) (node (lf 9372026984762366017710) (lf 8191291208715307974694) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10403111059) (lf 1035927976698888203) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 8412580087702768582708) (lf 16174686381) (lf 16174686381)) (node (lf 1531272257522401300) (lf 16442818572) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 136905708437688)) (node (node (lf 10537361555) (lf 1080990361923141643) (lf 10537361555) (lf 10537361555)) (node (lf 1581241) (lf 1035927976699150390) (lf 1581241) (lf 1581241)) (node (lf 1008928926708908190) (lf 7305541231908302716936) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227941)) (node (node (lf 123708011454609) (lf 8634031075386093895708) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235342531) (lf 9150666030031676768320) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 8191075021639542636556) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3457387)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 55528894275589) (lf 8634085118581622439964) (lf 55528894275589) (lf 55528894275589)) (node (lf 6912794691) (lf 8855446078252865290324) (lf 6912794691) (lf 6912794691)) (node (lf 1071986469458493610) (lf 8191291198819703324692) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187979) (lf 1026915279751708683) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 1116987273641639980) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 8855491120846208843872) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 909835988728627270) (lf 974899) (lf 974899))) (node (node (lf 12147925125) (lf 1144019866924613643) (lf 12147925125) (lf 12147925125)) (node (lf 1466515) (lf 1080962874132316212) (lf 1466515) (lf 1466515)) (node (lf 6510288981) (lf 1103490771094913056) (lf 6510288981) (lf 6510288981)) (lf 3195139)) (node (node (lf 87971467575436) (lf 8264916049926136627228) (lf 87971467575436) (lf 87971467575436)) (node (lf 69823350956087) (lf 9150639002936354357302) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709957996704) (lf 7674566185375712411656) (lf 123709957996704) (lf 123709957996704)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 126452897726475) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 9372062967922403770396) (lf 125905692565637) (lf 125905692565637)) (node (lf 5973352517) (lf 9372026969911710318676) (lf 5973352517) (lf 5973352517)) (node (lf 62129856929871) (lf 909828290133966874) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214731789) (lf 98961818288135) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 8634103141776224976940) (lf 3154468903) (lf 3154468903)) (node (lf 16174948559) (lf 9150666050922397696102) (lf 16174948559) (lf 16174948559)) (node (lf 2040053) (lf 8191246189211708604484) (lf 2040053) (lf 2040053))) (node (node (lf 14563860629) (lf 126452897726550) (lf 14563860629) (lf 14563860629)) (node (lf 11437512784544503578662) (lf 8486529193584326639668) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765570287405265141786) (lf 1103496269726875696) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244301)) (node (node (lf 12819095707) (lf 8855247889082935050268) (lf 12819095707) (lf 12819095707)) (node (lf 17114325167) (lf 1053947873035206720) (lf 17114325167) (lf 17114325167)) (node (lf 15504007331) (lf 882806691161735176) (lf 15504007331) (lf 15504007331)) (lf 3408215))) (node (node (node (lf 1368199) (lf 1008892084880637963) (lf 1368199) (lf 1368199)) (node (lf 11879637129) (lf 8043600165833586163756) (lf 11879637129) (lf 11879637129)) (node (lf 15772246211) (lf 1080990361923141718) (lf 15772246211) (lf 15772246211)) (node (lf 140203907735783) (lf 114359947362336) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14027071633) (lf 1080962874132037643) (lf 14027071633) (lf 14027071633)) (node (lf 62126769446957) (lf 819754093999734836) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698586323) (lf 1103492968507588616) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 122059079008326) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139145) (lf 1035951068658057312) (lf 14564139145) (lf 14564139145)) (node (lf 12953526455) (lf 864791189785149494) (lf 12953526455) (lf 12953526455)) (node (lf 69825364451415) (lf 1103500669920936016) (lf 69825364451415) (lf 69825364451415)) (lf 3162395)) (node (node (lf 12953329823) (lf 8265006121918684200988) (lf 12953329823) (lf 12953329823)) (node (lf 106115624272032) (lf 8486529200181396406336) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892455) (lf 7969903241739952013320) (lf 1892455) (lf 1892455)) (lf 3375461))) (node (node (node (lf 80999653353768227677749252) (lf 1144000075715018763) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234467) (lf 9371810775139363586092) (lf 11611234467) (lf 11611234467)) (node (lf 114362766885004) (lf 9150621008329054142554) (lf 114362766885004) (lf 114362766885004)) (node (lf 9372022478413690945710) (lf 891813892698193962) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1220629) (lf 954868679756480519) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 9150449850652492824628) (lf 12953460881) (lf 12953460881)) (node (lf 1098997070630109332) (lf 1103478675661520916) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1999084)) (node (node (lf 14698111123) (lf 1144040758250029158) (lf 14698111123) (lf 14698111123)) (node (lf 12819259563) (lf 1144014369366655030) (lf 12819259563) (lf 12819259563)) (node (lf 1144036915530023070) (lf 76974940848136) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3309863)) (node (node (lf 2885984291) (lf 981870486714236956) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 1008922871206690900) (lf 1613893) (lf 1613893)) (node (lf 61030076801099) (lf 909828289194442764) (lf 61030076801099) (lf 61030076801099)) (lf 3309935))))) (node (node (node (node (node (lf 286739) (lf 3457393) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 1080949679992782876) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021381) (lf 1117009263874195540) (lf 55531042021381) (lf 55531042021381)) (node (lf 1630363545428901930) (lf 114358605185036) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10537279629) (lf 864785690750451723) (lf 10537279629) (lf 10537279629)) (node (lf 8633859947400709554314) (lf 8486457131592242069548) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465223) (lf 9150666044325327929434) (lf 5436465223) (lf 5436465223)) (node (lf 1657386792661942320) (lf 8191246178216592326704) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10182981046450943836164) (lf 981890280943468608) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466419) (lf 8412670159695316156468) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 16442884116) (lf 52232641372183) (lf 52232641372183)) (lf 1720444884563509310)) (node (node (lf 15944730714125) (lf 1117021358502264843) (lf 15944730714125) (lf 15944730714125)) (node (lf 12752142490) (lf 8634085132875273601078) (lf 12752142490) (lf 12752142490)) (node (lf 53332287299617) (lf 82472499068936) (lf 53332287299617) (lf 53332287299617)) (lf 3178801))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 8855464061865049227292) (lf 99517413499043) (lf 99517413499043)) (node (lf 113263053914246) (lf 8855464092651374805076) (lf 113263053914246) (lf 113263053914246)) (node (lf 1941739) (lf 891813891356016662) (lf 1941739) (lf 1941739))) (node (node (lf 1302667) (lf 1080958476085461003) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 8634058105779951190060) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 9372063005305799114848) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 13557497930) (lf 2023669) (lf 2023669))) (node (node (lf 117110136348821) (lf 1026937269984591883) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387137825643986964) (lf 8486484157588052852788) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101272277) (lf 1103489671851704356) (lf 15101272277) (lf 15101272277)) (lf 3482023)) (node (node (lf 4228128799) (lf 9150359765465805717532) (lf 4228128799) (lf 4228128799)) (node (lf 12953575607) (lf 8265096213702441074752) (lf 12953575607) (lf 12953575607)) (node (lf 7181475939) (lf 7305658325498614562824) (lf 7181475939) (lf 7181475939)) (lf 3162443))) (node (node (node (lf 13221601413) (lf 810733703893778460) (lf 13221601413) (lf 13221601413)) (node (lf 56628540137507) (lf 8043591158634331406380) (lf 56628540137507) (lf 56628540137507)) (node (lf 1477229061658427400) (lf 1117012562409111638) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 69826572574799) (lf 7305703374689027883040) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5435957257) (lf 1008905281906409524) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 8855473077860397006892) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353681) (lf 9372063010803357253738) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523817079) (lf 8191327254005001420868) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563860617) (lf 136348502523990) (lf 14563860617) (lf 14563860617)) (node (lf 105015642841239) (lf 8634112153373526245428) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489179290) (lf 2007224) (lf 122060489179290) (lf 122060489179290)) (lf 3293455)) (node (node (lf 8191210140627843104918) (lf 819740899860201500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 8412697187890150195264) (lf 1581121) (lf 1581121)) (node (lf 55531981545509) (lf 12349145096) (lf 55531981545509) (lf 55531981545509)) (lf 3391835))) (node (node (node (lf 1187977) (lf 1035913685262712860) (lf 1187977) (lf 1187977)) (node (lf 12416589961) (lf 9150404810258172526636) (lf 12416589961) (lf 12416589961)) (node (lf 14027415749) (lf 1144050653250650198) (lf 14027415749) (lf 14027415749)) (node (lf 131407411994831) (lf 891813892429758502) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3422724115) (lf 1144013269854748683) (lf 3422724115) (lf 3422724115)) (node (lf 106114751783085) (lf 8855256909476329340980) (lf 106114751783085) (lf 106114751783085)) (node (lf 981901281160872082) (lf 1103466580496564236) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1144050661371723958) (lf 8781650092559614853200) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 972878685320429704) (lf 1035953265466703883) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 16711622839) (lf 9150449851752004452406) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862875) (lf 1103512765488545886) (lf 140202833862875) (lf 140202833862875)) (lf 3391773)) (node (node (lf 15100813469) (lf 9150449837458353291292) (lf 15100813469) (lf 15100813469)) (node (lf 5033746499) (lf 8634112159970596012096) (lf 5033746499) (lf 5033746499)) (node (lf 13208400238163494748198) (lf 122054918258696) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 8486484144393913319452) (lf 15235113123) (lf 15235113123)) (node (lf 15369674949) (lf 8634058127770183745620) (lf 15369674949) (lf 15369674949)) (node (lf 131407546245291) (lf 8191075026037589147668) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 11610988677) (lf 94563771711499) (lf 11610988677) (lf 11610988677)) (node (lf 26941055131661) (lf 9371900847131911159852) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 8855464099248444571744) (lf 6375989323) (lf 6375989323)) (node (lf 132507124990160) (lf 891817192172601406) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14295408787) (lf 1026926277485690944) (lf 14295408787) (lf 14295408787)) (node (lf 11289650596080848748562) (lf 9150539922645040398388) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1777753) (lf 16442900502) (lf 1777753) (lf 1777753)) (lf 140203773386943)) (node (node (lf 10477894764999764770828) (lf 1144050653250650123) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 532533) (lf 8486529194683838267446) (lf 532533) (lf 532533)) (node (lf 1585320401054597152) (lf 7969687068957837836296) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3309875))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 8855473069064303984668) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 8855473099850629562452) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177901) (lf 8191246163922941165590) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433735) (lf 864790088797028359) (lf 1433735) (lf 1433735)) (node (lf 1062946280693907596) (lf 8412724198492798189612) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7583965263) (lf 9150639028225121796196) (lf 7583965263) (lf 7583965263)) (node (lf 2023651) (lf 14497022040) (lf 2023651) (lf 2023651))) (node (node (lf 47832446984211) (lf 1053958868151468043) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002839869819446395028) (lf 9371927873127721943092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 1103503965637296166) (lf 1794139) (lf 1794139)) (lf 3178761)) (node (node (lf 4228112407) (lf 7822230220953321111580) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372703) (lf 8855392024062220468288) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181459491) (lf 6494019600652427411464) (lf 7181459491) (lf 7181459491)) (lf 3375445))) (node (node (node (lf 1105927) (lf 864776894657298443) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 8633886968994110799916) (lf 15503646887) (lf 15503646887)) (node (lf 58829979607107) (lf 1053965465221333078) (lf 58829979607107) (lf 58829979607107)) (node (lf 110621361578709332567638062) (lf 104464342564896) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 9731940489) (lf 1035926879402246196) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 9150638997438796218412) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 1103472077786349576) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 111063962566726) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563942549) (lf 1026940568519524363) (lf 14563942549) (lf 14563942549)) (node (lf 9076653869361651925142) (lf 8855491096656953032756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034775) (lf 1103500669115629636) (lf 53332690034775) (lf 53332690034775)) (lf 3277077)) (node (node (lf 53330676293649) (lf 8633895967397272535068) (lf 53330676293649) (lf 53330676293649)) (node (lf 4362477601) (lf 9150566950839874437184) (lf 4362477601) (lf 4362477601)) (node (lf 1603336999258325028) (lf 107761266884616) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3318163))) (node (node (node (lf 352267) (lf 1053928081825431563) (lf 352267) (lf 352267)) (node (lf 101166882275464) (lf 8043645201829859950636) (lf 101166882275464) (lf 101166882275464)) (node (lf 13624713357) (lf 9150593986731289870426) (lf 13624713357) (lf 13624713357)) (node (lf 140203773452495) (lf 8191246172719034187814) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403094675) (lf 1008906381149601846) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607919) (lf 864790090273521716) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531272257522515988) (lf 1103478675124649996) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 206716307161176)) (node (node (lf 85232590831888008332066826) (lf 1144039658134208523) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515701) (lf 9150539923744552026166) (lf 1515701) (lf 1515701)) (node (lf 140202699612367) (lf 6124949611188743929864) (lf 140202699612367) (lf 140202699612367)) (lf 3244321)) (node (node (lf 12953329809) (lf 8265096193911231774748) (lf 12953329809) (lf 12953329809)) (node (lf 15235326147) (lf 8855491103254022799424) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 6272586616372495335436) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359083)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 9371927859933582409756) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026937276495052932) (lf 8412724220483030745172) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407411765419) (lf 107762072190996) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385055) (lf 1008900880973791239) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 1035922479141011500) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 8855473106447699329120) (lf 14027448523) (lf 14027448523)) (node (lf 132506990543024) (lf 936856486981271620) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10537312389) (lf 1080969471201902603) (lf 10537312389) (lf 10537312389)) (node (lf 12148170899) (lf 1026919677798563892) (lf 12148170899) (lf 12148170899)) (node (lf 6510288983) (lf 1103490770692259866) (lf 6510288983) (lf 6510288983)) (lf 140203706269886)) (node (node (lf 88521223348365) (lf 7822194192156302082076) (lf 88521223348365) (lf 88521223348365)) (node (lf 434205) (lf 9150620988537844842550) (lf 434205) (lf 434205)) (node (lf 123709622460577) (lf 7010483398720960593928) (lf 123709622460577) (lf 123709622460577)) (lf 3522871))) (node (node (node (lf 2483200005) (lf 98965106622475) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 9371999917527620468764) (lf 15369281669) (lf 15369281669)) (node (lf 5973352519) (lf 9150639019429028773972) (lf 5973352519) (lf 5973352519)) (node (lf 1957999) (lf 118757322850326) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 954862086109429812) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 9150593961442522431532) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192721) (lf 9372063007504822370404) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859763) (lf 15973417070) (lf 1859763) (lf 1859763))) (node (node (lf 819742003734659206) (lf 123154631229526) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 30239992635415) (lf 8855446060660679245876) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224275482) (lf 16443064362) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293449)) (node (node (lf 12819112095) (lf 8412526031313100505116) (lf 12819112095) (lf 12819112095)) (node (lf 12819292335) (lf 1008911876090413120) (lf 12819292335) (lf 12819292335)) (node (lf 15369789603) (lf 7231916385199915925512) (lf 15369789603) (lf 15369789603)) (lf 3490133))) (node (node (node (lf 581639) (lf 981870486713761803) (lf 581639) (lf 581639)) (node (lf 12416508069) (lf 7084369473998944649260) (lf 12416508069) (lf 12416508069)) (node (lf 14698537163) (lf 1053967664244621398) (lf 14698537163) (lf 14698537163)) (node (lf 140203907735787) (lf 107762877497376) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11879456905) (lf 1053941277911760948) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 9372062976718496792620) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 1103486371437723656) (lf 5839151123) (lf 5839151123)) (node (lf 7986798647) (lf 8191327255104513048646) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458889) (lf 1117012563415990362) (lf 12416458889) (lf 12416458889)) (node (lf 106115288719541) (lf 9372026952319524274228) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690001951) (lf 1103503967784779846) (lf 53332690001951) (lf 53332690001951)) (lf 3277079)) (node (node (lf 10805829789) (lf 7822284264148849655836) (lf 10805829789) (lf 10805829789)) (node (lf 106115288670369) (lf 8634085138372831739968) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099004218327990436) (lf 8191246156226359771144) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3440993))) (node (node (node (lf 1400971) (lf 1116978477548142603) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 8633941012189639344172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906513037) (lf 9150612001129799385178) (lf 15906513037) (lf 15906513037)) (node (lf 8855513644349823500462) (lf 8781587019075087368230) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013723795) (lf 1053942377423388726) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 8486367063997741006900) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307530437) (lf 1103469879568367636) (lf 119311307530437) (lf 119311307530437)) (lf 1121531563521802424)) (node (node (lf 120407060603027) (lf 1117019160485757030) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711688377) (lf 1053942375477067830) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621479582) (lf 7453115184498247565320) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3162407)) (node (node (lf 8265006124671624773776) (lf 8855392004271011168284) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161633475) (lf 9372026958916594040896) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720617126) (lf 87970325725196) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506539)))) (node (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 10773348927598900822020) (lf 8855446047466539712540) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5839118407) (lf 9150593983432754987092) (lf 5839118407) (lf 5839118407)) (node (lf 1062978719843958954) (lf 114359142055956) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187975) (lf 1035922479140667403) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 1144008871808516140) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 9150639026026098540640) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 936857586492899398) (lf 811091) (lf 811091))) (node (node (lf 14295408773) (lf 1008922871206674439) (lf 14295408773) (lf 14295408773)) (node (lf 1482805) (lf 1116991671688151092) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 1103500666699710496) (lf 66526963769429) (lf 66526963769429)) (lf 3227907)) (node (node (lf 86321998758028) (lf 8412490002516081475612) (lf 86321998758028) (lf 86321998758028)) (node (lf 69823216672815) (lf 9371999931821271629878) (lf 69823216672815) (lf 69823216672815)) (node (lf 1013431976446263456) (lf 8191075019440519381000) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 131950455947275) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436549) (lf 6715425585324827770924) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436383241) (lf 9372062998708729348180) (lf 5436383241) (lf 5436383241)) (node (lf 62129856929839) (lf 8191246166121964421146) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288473613) (lf 98965106901044) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 8855464070661142249516) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353743) (lf 9372026979807314968678) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007269) (lf 108864805060676) (lf 2007269) (lf 2007269))) (node (node (lf 10805764233) (lf 126450683002891) (lf 10805764233) (lf 10805764233)) (node (lf 11437512784544503578646) (lf 8634103146174271488052) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 1103500667773452336) (lf 122610245066907) (lf 122610245066907)) (lf 3162383)) (node (node (lf 14966579355) (lf 9150395794262824747036) (lf 14966579355) (lf 14966579355)) (node (lf 17114325151) (lf 1080969471202082880) (lf 17114325151) (lf 17114325151)) (node (lf 15772442819) (lf 891813890416492552) (lf 15772442819) (lf 15772442819)) (lf 3424599))) (node (node (node (lf 1630343) (lf 1008892087766876188) (lf 1630343) (lf 1630343)) (node (lf 12416508041) (lf 8264961094718503436332) (lf 12416508041) (lf 12416508041)) (node (lf 15772377291) (lf 1144040757645852758) (lf 15772377291) (lf 15772377291)) (node (lf 132507192058063) (lf 999900283352629284) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14027202705) (lf 1116991671687872519) (lf 14027202705) (lf 14027202705)) (node (lf 62125695672337) (lf 8043600170231632674868) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916739) (lf 1103496267042521096) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 130855172161606) (lf 16712130743) (lf 16712130743))) (node (node (lf 828750302433935496) (lf 1035951066443415563) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953526455) (lf 8265006136212335362102) (lf 12953526455) (lf 12953526455)) (node (lf 69825364451407) (lf 16443375696) (lf 69825364451407) (lf 69825364451407)) (lf 3195163)) (node (node (lf 15100813471) (lf 8412580074508629049372) (lf 15100813471) (lf 15100813471)) (node (lf 106115624206496) (lf 8634103152771341254720) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029808365607) (lf 111059801817096) (lf 61029808365607) (lf 61029808365607)) (lf 3391845))) (node (node (node (lf 9887580933094851559428) (lf 810742494416699399) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15772000427) (lf 954857684774584364) (lf 15772000427) (lf 15772000427)) (node (lf 129756332376204) (lf 9371981937213971415130) (lf 129756332376204) (lf 129756332376204)) (node (lf 1974385) (lf 12349423658) (lf 1974385) (lf 1974385))) (node (node (lf 46732801122323) (lf 954868679756480523) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174817457) (lf 9371810779537410097204) (lf 16174817457) (lf 16174817457)) (node (lf 1098995421161226388) (lf 1103486372243030036) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2089087)) (node (node (lf 8043492070650799079562) (lf 1144040757645852683) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819259547) (lf 8412697182392592056374) (lf 12819259547) (lf 12819259547)) (node (lf 1843297) (lf 828743704423596040) (lf 1843297) (lf 1843297)) (lf 3195179)) (node (node (lf 2886000675) (lf 1008892084881113116) (lf 2886000675) (lf 2886000675)) (node (lf 6778560579) (lf 1026937269984608340) (lf 6778560579) (lf 6778560579)) (node (lf 61030076604459) (lf 12349177868) (lf 61030076604459) (lf 61030076604459)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p32035 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20743df47a7903a1f823c2c8290f091d9e41487668e3f205438f4775902a1dd23a6c8150e991cfe412873e8e37209438d479f904a1e9a3c9c79f0f251da63cf87688fb31f6c3ec47cd8fb61f323e1c7db0f851ede3ed87b68fdf20243fa47ed90121fb23d2c8090f491f8e40487e28f1b20b43c647e7905a1fba3e8c82d0fcd1e763ce87fe8f9f1e743e847ad8f3a1eb2390c7cf0e411fee3e787fc861f1fec18747718ff61dc238ec8270e391a9640986a48f1f2044352478d90161a92187c78d061d1c863c7830e80131c84004471f8e3e002238ec71d00111c6e38d80089e9b030c0288fde8347068c8034f1580ee3d32166c07705993c4e02f8f1281b3036478a4f1b81ba3c6a2eac6bf0ba90cbe361832e86631b0c198425380ba094a143c077050d1bce35e86f289fb1b0427e413780b604da049c0730125174e35f85d28bb71afc2ed45d78d7e175a2ecc6bf0bb11406360850089f71b0427d44ff8d8213fa196c6c306590cce361833286571b0c19546f78d7a1bda07dc07501f505fe03a817e8857017c215442d80be10b2793c6c31e4d3c8e1f88f229de70174779500b8ede0742804c6310df93f7e7ef8062a00f01b4072818302d93f0e2df80268f1303147e1477f8f121dfa217c05f085d401631482aea007195c38b479b8f9e1e6a800c6b10e291df62aa8a908ebb20943ae4745893a11fa391c0090e461df2125c0550495026e3a2809a9fff037c24c80b89ffb037c7fdc49b01713ee67dc80809ff30bac05c4ff785da02e23a7c7fb0e9d3fd606a81a09fe70d8c1a64ff18bc620343f447a9904e1ea27f7c077058a02e217dc2fb01711e2e04d878b0265119603c84649fdb017416380b89fd7126c2be4001867200027f4c02b01013f9e26280b88e931d2404d4fe580a204ca39fc73f01353e8e17f83de9f2f3e5c125480d90522034352400380a200bc031400180a200043e7877d0492001c0018fa28003014439b875900011e663fd87989fc71d543b04fa98012026c7d4871c8f071f3c3c1467d859619f27f0c0b709911e863ce87a09f733ee404d47418e82026a7efcfc903a13f76399873c9fb7134c2a7853684eb01bc13a4fd98d8e3ef62a88796854f01cc06982a71f793f5e0f2819a8e471f3c39147298e521eda7eac6c70dd93f4e41787c790521f1a40dc81d10351d1e3a3809a9fa31f0c3ed88348f6320a43d84fcf83da0f7a7e6c6d10aaa1c1a415c82d10563e0a7e5c49d017100f6067803c8ef720543bd4fc98ede1cce40a87329f8701547e14fc787d6120a7e2c77f0f120b8a7e1c02d00c51cee413873a9f833bfc3ee4fbf8b963e7e3528f9f0fb93ef602280929f7707b41f04fb380aa3eca7dcc73f104a1ce201ec073007a024a7dbcacb1f6b18ec56347438e86026a7d9c1ff04950006031800102613ec639d8789904e1e227d7c0791f5b125c05c47578eae026a3aac8150ea91e2e3aa88150e851d5e3a2875702611c96392878a8ea320943a84fab80a600bc0618f9580c6026c7ca872e8ec71fec3b14f2f9e5e0b823bbc8250eed1d7e413875e9f53209c3a04fa781923e960e8809b1f2a1daa7d1c13100c63e863a888250e5d1d2e413874a9f3f20b44054f9d81921e1a790c0791e413e6e392877c9f3320bc3f8c8290fe13e5e3be809b0e4a1d1a3c3c2e101361e1c7cac8250e7d201e41986850e4f1c9c4034f938d8e1cb43824f91895611ea7c7c2351e613e3628d8a9e9e071b1c7814f8b8cba1c4a3cbc52309663d02395c72b0f2d3e262778f878f6e1bbc394c72910411cb6396882a9f0b021c2414f838d8e1c1a3c8c8290f213dfe3618f7e8e5b1cb440b86ee9f031b5421085089eff0c441964f7d816e15ea37ac6bd0de93dee36386ee840f081c0134f798f6613ba7bbc6d30e0d3dd608c8f728f2b20b43ca4f738d7a0c4c1b9832c9ee31ec441487d49edf078c7b54f6d83923dae08d819a9ed30dbc7b24f678a3e1bba7b2c6c1062604841964ed58c82108476a4f638a2e108476d480f901e1a927b0c4c50d251ece40e87b29ebf1b6c3894f5d8ad63d427adc7af0f8b20b43e24f598f8a20b440b4f578d4a1f2440e880e9eab14243d787bb905a1eea7a9c38707120c6c1434f5186060bbc05c4f4f810e07ac0ce4f4d841e0b441434f4b83d2021c0ce4f498d521bf2166c2cd050d3d1e313845f08f53d1638186831e8720ac41688009e831bac2c48f3f903620743eb4f3d8a263cee26684ec9e730e1c1c58f3780ee081416782869e6b0eb41c34f3380f2127c1f884649e631b0c1b4832a9e5f1ddc41287869e5b028405285749e5712940e185749e5310dc6ec442780be109a3abc7fb0ead3c9e189832a9e4b02ac0588026840f081c10486ba9e47017c24f84269e4312842324f1f895202e278ec1b90ae916362a8858c8df31af437c4f1b8b2a3c6624d84c89e2f0b2c33d45778d8608d42ed442980be0fa421445738aee02d42b94f1589321322789c499084d3c4611f822b004d3c3e35586fc9e1b1bb42e58f0b90321f7e41487de9e131aac783c6350df93c1635c86b1037606f41a74f038dda1c14780c8171dff20b44154efd8d621aac1b3852b0ded03ee07d817e9df71b343774ef9975e0e445454ef789be13840134ef585ba1a22779c20b059a094a778c54f09a614d2777c51b0a462eda776c4210889) (ReplayFast.packedGroup 6 0x1512152c2a50a3224fa152d09b125603f4306897f0d8e20f4034806d00e21bac40c881710421e443e387f11dfe1f6482b87670a721c1c2c5907f12a20e6c0e488690226049c09288d102f206742a48389070e0c1c35b831b064e009c1ca821308c60fac44f8971054a418c2ec89668ecf426c49587c720ae1d9c07e860d12fe01b4035854d0aa216144a8818f21161512850c5b7004d41fe1cb907ea13f154429c505780da01c426584dd20ad426e25580fd00e201bc28f90a712a2426c3ea87b10fe213bc27a869f07fa427a84dc0fd0a3e429c4a8860d12fe1b1c038806f213616148508869215213bc34f86eb1032205c3f88eff0e0e0e6c304907312e142a6306897f0d8e3e1a853c06d00e2410c852c4cf1ef33de43e450a38c521bf284fcf47213d42862c281c90a3e18344bf86c702f2067402186ef01fa18344bf86c7107a01a4038806f1032205c3d887f11dfe13bc38384cb0d3e0e6c2a4838701e20c6c0138463213f18244b8509b8a3e426c2c5509d85fe0f8284dc60d12fe155449f509990321bba84bc6bf201142463ea87d70f62206c277869b0ddd423e09284fea10716dc2da8026a0cf147c27784ed01fa0ff4832c1a109060724255858e8c1f13742a1460d8c1a1f2c3f7860f20ca1bf44b886bf20cd183e30687cb0fde1f2440d863112ce418c4b890830c1d41f6038806f0c0d0bee17482faa0f7414c38850578a762542306c60d20ae257c83e907b0d621c4433086630e2a20f403484c10b3a06dc0f880b8a0f701b4038908f1256410c4a8909110d2183482b895f20fa20f4034854502e6425438886a720f54256331866101724234263859ca127198c05c5091a0f61b0c1cb88d0a11f1b0483d508d83d6076c05c507b8c1a415c4af907d0dfa41ec3178951113e15141cc908b82f221a2844c81b1df5421e0938330a10b046c27e50838d8a1b6c3768978a0fb01b4038854d0ace254449f84d30a79183683d860d12a1418611a832a8c1b415c4af85670c1a150c83e90610e2141f682b895f0ace18342a1845f08ae19dc16b871520c31a9c83e460da0ae257c2b386b10e2a1c4416b860d08be115c33b460da0ae257c2b386b10e2a1c4416b863709961834495807100de42044b886770c0e12743f985990f66143c27683fd20c211ea840c6ab1051183682b895f0ace1b0426e85430c1a41f636286db20fa25e283fc12111a141f682b895f0ace117c4b8907d0fe6206c37e84690b32143c375507da0c640244b3460da0ae257c2b384dd0a861b0438a871105ae128c33b860d0df941ee03680710a76134c49f507992a2410c495507784fe186a82bd05700da01c483b89710dfa1b0c36086ad0d7e23444958967072e0e3c831886912261fdc79a87cd02f2410c4a85077a0ae419683286fd0d861ab44688395113e41d613f8384a0cb1bf436188d1071e4192839c399072e227c468827f20e30c4c1c2506f85f21a4a82bd05720db18b44ba506b840a0a1a834c6270c6225c4833d06312cd41961d689128c1f18a444f8391072a244c4688313075a1c4c3078384a0c701c40379044a0af19fc82b90618c6a189c44f8391072a244c4688313075a1c54389838505a212a433b505f8c124176375905b90361fca82cc2f107b5415e829893f0db625e436286b300da415c4898f3520b225440bc8869073218d444f50598a32414282bc93f0db625e428c86e311ea1acc35880711df620643e38ef112a20e4c434905582f215143868386a0a71a9c37e50519fb6413e3e4904d90361bba825c3ad0e25412624d84c70171411e038806f0c56188c4b38971208b169c3045043899e14ea002c743000a092a820cf4b017201cc0ce4fc79f8e119280ec0dd20393fee0dc80dd1ff51e6e2dc861887471d1c3cd83a2a07f0b2c345849d0ced40f603a856b0ace02e400b817ea07718d42404fff8a7e03ea3bac1af067204c213bc6251ffd087e14581fd04ed04263a687750e3e087c08450398d1613227e1c5c11f8540de2978574a06b126c2bd50338d821bf2818c2c906090fd61fa83f30d7540be3f087c90a6940b63308710a0570c44195502987d23c4a813c6270c3d40962d985d2a047188c810c6570c391a3634686fca03f02ec0158062a03b16540fb501b81d205b280cc62d0df9405e1d580b8a02b0b240e28ffca027071478f50118cf619e42dc861ea01f196405c40ed81da04da3c7c7270f1d1db60e9807f0e761db2806c3ed082d3f7e2548fde9e3f0b5c78f5007894a10b27ffc5b30c3d087e200821e9fd31d3439e4fe58b7217d27f1c6230c3d3f267e481d29fbf1c3c7cb4fc5882e18c423f4fb987d2109a7d5c63108f53e8635e86fc9f2f0b5c33d416f82663f8c0b74f298e9e0022416c61f0b66170412042ab85561bf2214c4a7085109de15a8fc504ed20a631386fc904f1c3c16b83c4904b1f0c352481d8e66018a40ac3e9082d204e7d0806287db0fbc1f686ba9023138c2a443538fb216221a5c34b0d660d4a407c06b1f71202e02a8f96901306947d547ff80be3ffa3fec1a51fc91fd60358fe88fd7110c794406380a2018a0b6c06d02d9092602a8248810301ac040427780de09da0b7c06d02dd01f6035807c88a701c4229442380ae108a099c053026504c6029813088a301c4228407f80d601fa3f0c81d101d1f6e40e87ea8f7f)) (q (ReplayFast.packedGroup 6 0x449e0398075224b079c0ce51238fc220c2890c6570d25447e106820f0d75447635d820f0715446e77885190a9e1f1c3ea858a856b01bc15a87468e3701540fd871aa23301c4247873ea22f0b040d987429d8f02fc0648d6c9cab04741994e539ca616042c38e549ca73b1c2c28e52a22b1b3c382511381b644460db80b8a21f11b437e510d81b606e405c510b894e10b2884c39117bd441e5fa839115a520ae4158816a20b2b3c881c39117e144062678536a1ff3c2c37650fd95ae43ee1c88bf8a1e343c45e750f9951a0e445d850f78b4e173a87ad0e3017201d41c550f3975a0e4454450f187222aaa877d05b0c0943b634290eb8e4e207a874cae5071e2d9234ec5a50b5a2e421a1cfd30a6d0cee19d869d0685087e34085ff043d439e2f68252a03706ac80d4fb1806a3ec2872c81d0e79407605d802b203a060403f50e380ee0b3c05c50e18c4e186a86fc71d0e611e2e029878aa1bb013401350db8b76436637286baa1af0bdc31a877f81120aba170c2b505c21dfc13a4fb1852e02047d882e2893f06ec07a813687e3127c1f850cd8c0a43161cd90ad84e60e12839c7cd106a1f2c3f7863b0c0641a634c87028c9b0e9c18c83848abf157c3268702a08f02440d0497f92fe0f827dfceff0e0538260f990ac92ff40542d04807900e1c124bcc5a50b9525d6266851109dd25c63e887dc91eb133447a49678b4a3efa4a8c511125715547e6858b12271f6441a48f58a223f3427787b310612346295859a913f0bc41f0486986e20cb23fcc3770df11da608c832c8c1b08b419542a982320a961b7832c831f0dac196411180d601b4306897f054a25e4088886912a21fe43f7876910660e4c1cc83971226227c468836d06263c9c19680fd031e07241ee83e107360e9c15482f911ea24ac4ba86d312e2257e31d870492a341a40888869054a25e41c98399072e24ac489889f11a225c41b6831320c60cac11d89669257044443482a512f220f4034839307320e5c489889f11a20db4839831304fe0cb419583ab0716012411380ef004e05fc2df84630c3d044670481111256254249fc39b07b924ae1528979125614ac4af492b8c1a25fc28782a512f201b40388551213e1f243e387b30f7e1f542c48529125624fc2678f3d0da210c42844111854a25e435e81110df9204616783c4822318d4088461189ba13ea088d047054a25e441e8069113e0e441ca891311a20db4088812302f20c4c793838b040a3ce43088811004d411e15289790d7a411c37e50bb8d7a4062836c6230df93bf6254867a87e30fc42174e099dfa41b470450ad8b42166c1f0901507b942a631986fca14f1af47834efd913e18d477e50798b92415e3d387f29dc718ac34b4e09854a25e435e86fd1c1224ac038806d1dc6410c4a890478c6a411a771ce091dc624aa823d0c5113d3b8e3e587ef1dc6100c85d89669dfb0a947d089789dc71f243d98f3d127d382668989510c1a25fc038806b0a0213f482b893f0f9a1b442ae8835208e1c1c77e85731dc611bc7044efd8d620a944bc86f7054a25e4306897f1dfa0de485688f4a08f18344bf86d10d620a944bc851712be3bf437b88f506f2244c1ce87069a2b15442c54d1389ba13f2152c2a51032429a152d0cd12ce1fc4152906312e10a963f890a9208e1f1c0368071054a257c37e86ab0d82345483c42a58fe242a482387c7054a18344bf806d00e2427c4a890c5113e344c37e50d186260e2a689c06d00de1b0c468839710d209fc0bc8d12a15343344b389750fe21f1c3ef82a50c1a25fc363806b21a2257c854892b20ae13fc27e83fd0a1e172437585a3103e41a439384b30d0618dc30c846f08ce381a854d0cd12ce1fc43e382a50c1a25fc363806d00e2147c82186eb12a24314410845f113e41a43ec90d507fa3d1c83284ab10d216242c7854d031a42a42a150d58f621f7c2e4869f09d9434686689670fe21f1c3ef82a50c1a25fc036807120d24344495905709fe0ff42e4893f0b461a7c869895108be187c30c854305a2159433d50d38aba14f2868d0cd12ce100c49f8515099a1ec427650cf89ba13fa866d0a710321fc485dd0cb0c1a25fc038806f0c56189485d8974a1971afc37e50c984760cc2863c313066141960489064a18b0e441ca839912262344434831302f20cb40cd83d3070d430e31b8702a17b0bfc34850a78c1a25fc36390a70ddd42d63f78608a14f146c49f4f89881e1762152cf89054a254407e86fd0d8224ac29090a6a0db0e641ca886902322342152c2a51f1342f483642a59f120a944af86fd1a2b20f4034806d00d61b0c468838f072e0e544898869113e42d40bc8d150a8a339c1d583a90aca021405c50c18d861bf285fc27f071542f6152895f0c1a25fc363807100de189c4b8863b21721fcc3f787f1103620cc40187030a9a1a0c37584ab0a1e16627c4c0fd0c1a25fc36384cb09ba24ac49f85151f1142ee4b890b98c76181a85bc5b30c3142d61cd817921670e1c858c6ad0df942b61ce8912a12307b41ee507f87360e1a152d07f1256147c07e909101fa0a9483f892b0a3e42a4853895100e201bc2c4854d215a20643d887f109de1a7c3048971215f117c2a150ad8c1a25fc83f892b2157147c7bd50a98c1a25fc26584ef127e426e3d8855521171f542c4507f823641fc434476782f2) (ReplayFast.packedGroup 6 0x13e429644ad82de017c41c80591b7e110c75089111d46016c713805d1cce12b425a84b310ce02b407e802d01c6193c39787310e6e1d4439d874b0e4a1dd474786511bf620fc0af91930302041c274852c907f016c02f8e2700b203f402e8e67013e013c0058e85056e0b8c144809308de3a74038873f0356057c0c98e3a8ca3016402f8dbf005a03f4056805b00fe1fd40c0818b030e392c71d8381232639f41478e848c9f016402f8dbf005a018a0b7c83900be016c0b7864f1c5d05be41c865100be05bc70d474f8056439403f416f90ce12d441c816f107e14b4274815b087e02b402f8017005a038c3278e591d7a13dc4b58e030e9e06040c18e3f08de150c0bf474f80ba017c737802d020e1d3c39a80030f12398c1308e8692d7062c756464f82de219c25988390ca220fc29686c1087e110c05880ad0aea137427f840f0c9d20fe221879d80be3b62328c16f08860554259883900be10fc6aa8867212e193e37e862d1302262c4b585a723021bc226ac6c70e050b0e22f861882df219c0b782478a46145c4a3416f896620e402c805f1bae20fc02e8da700b6361425684b510ce02c4056804f1baa05540ad8d811b32038c0d2816f0a5a15d42bd852f09ba1bfc27f82c30eae1d0c3a08749066e0ce43d4879d1b921c3c6ed864f0ca216b4123882509aa1c7c22880331ba211bc6ba42c380ba017c02c8da705860b046ed870f1b9105be02c805f00b636140d280e300ba369c05880ad0f160b0c15e82c11bb636c46e4870f0af214bc1c0816f1b1520fe02c805f19b6406441f49438c6a024424148eb83f6466241cc4b3107210dc21c84ad096a01644758dc71bca361c0aa8d8301c6016402e84391b5a361c21b8de5107e02c4056805f02b6250c2bd8e79084206944b991ab0dc217dc16091b0a367219c2964839887212b425a805911d620e46e351b18e1e372a41cc05900ba10e46d68d87086e379425580b1015a15ec0aa815b1b0639e407181a5234e20e46e5870f0c5a1a3a41cc04f06720b043ab8839084220f28d3c6e1234d46ae37f805900ba36b402787570e920ce43ce8dcb0ca21c3c6f44d89899e13b43d787c5034614da6b5cd6b1ada061c6c44d6b8316060c6b54fe98fbe08642e84ead80fe3fa4083483990721e2a74ac0591b8d3a4602c8d8286cb0d948d54d8780b601646c34e7980b23682433c37b10cd260631686271301379e0e4815e92fb18ac2e9495d899a3e024a5c2f907c124f623886fc92530c4c1964911887210fc74a48f38dbe0d8437a48eb80be01644798edc90cf219c02c86f511d646cc479c4391bcd219e1bd886691d702c405688ea90cf219c02c88f31b8a219c479805f1d5a10ec75148f3816202b437b88eb8db615ea467c0b1013e18b4264486786f614a428791ab22a6219c47588f290cf23b48a991ab015a02c42bd850f015e46cc43383c51d22233c36b84211279233e488839d12f9219e05688ed016215ec8d985290a1e1bd435986c50dba46c449e842112ba24a42c487d507ba1ec40f2814f12ea219c4348101119d24f605680b10af601744a58935127a16243e98eff0e06178473c51b1873646d4210894b236224d28dac97d236225728d9c05f1d4546c636291af8e0e46b61a98834a3571b7c37a51a982f2066a8d3c05f00ba19742fb51a5875a0f7a477c05d00b60eec18c835491db0dec8d148eb91de23b48ce88eaa3471b6c37a51a19d3e10d474b519fa2de422a412c6d5104a3e028cec4cd1f0216243dd87d2a3370bd41435199856e202a8cbc319070d46560fd82c30495464e06d83d503ee164c0b251918dc61c4a8c7c0d10326024a0b7c1ab01d2060c0b7518d8d863c1a8c5c1f50986167209dc6cb0d9a1b145bc813b188a159c1dd871482771b2c3668b79077604ea8c4c4c3128b42342ce413b8d961b1436686c918ba2de438a87130ada15ac3388665063214bc4a28943070a04ec1c342518fde1f2a09dc0b9098604ec14380890c6a461a09dc0b9004209440bf8355069a4234043813b0341461e7e3847ea30b0d741ee518380b601640f98160a30320643ef85c8a2ff19748bec6e10e2145ee36486ea8f731b7c3c9c3650ded173e20184f50f6a1ee43f187930b9e0c9e3508326a2f3100c8bbc5a70b9145d61ad8f7ea2e71b8c1d88714a2e306dc87150738aa241cc34f869b0c063e6438150738aa241cc8b3516f8a3a45b620190d4a2d70ddc37a516988be120283cc63b0b4e41e43014115862e045419851678aa214d28b2c6390b5a180a8b1c63501220aba8b0c5271a25457e1ed82d90d0945763d38804a2b701cc03b863304760ac28acc22d0665455e29486f69f8b01e4039801f001a3f1423e4f8b8dc23e2a8aac07900ea151a8a9c6dd0de945460f983e0a28f3bfc382427780f201dc13b8073003e00343139146a043188c810514f8d4a45363db84eca2971edc352514985fe1a5a89fc62d227d451e20b8480a28b18dc38951438d9a3c32898c07300ee0be4898513980e601d489c514184323c3289fc07900e6130423f513d8b4e172a89dc07900ea159c2a3513983da067289bc4cf09dd44d603c807509ba1522899c54d0a6d44c631782aea25f1f8c2e4482380ee01cc411502180f201dc810482385e20aba395c6cd067e1bbc3958822a25b098c1f0512b8aa214da894c1e507b9))) (q (q (ReplayFast.packedGroup 6 0x460c0f389030726214a1ebc9350a460dec4a3416181fa372200bc14d01fa016c02c8161020e091c02c8107029a005c4678650802f038c0568059002e15fc2ca8de30362124c28381af0eb6079c3e788530ac214bc0bf8d8f030e14cc6bc846b1bb909161eb8e94826300cc03580e3034a376c05e873d0e721d5438f873f048a04c21ebc10700be10e41eb80bb095a3aac23a8dfe87af05340168063020e10e40a6802d015e017c02e805b009e006439787310f3e1cec2568e691c523aac071846708ea3a9c6ff848d07ce114c0408e030bf60a241438e7e835f06c42838132820f017c752810700be06bc744864f07ae041c0a68dd1103a017c3a5481d9a2e038c06280ad00be01740278d751c0a119c7388ecf056e1e2439787310ea21cec3ba8eb907a6407476e81b12231193e0ad810687af041c6e8805f02b6362a0d7c3d7035e1bf21ebc3d70c9d1fae75f843f1da5193e057809f0c5a193a3a5cd7508ea362a0d7c05f1ab100060d78000820f041c02f8e5a820f041c0b78dd11b020534061802d1aaa345a0b7c57f02dd041e6c0881d1ba2053402f8e9f00b6017c71681a501c6030c01687eb00c636f4398857f0e96041c274837b0a5936060a681810316017c702881d1ba2360404f800b012618d402f846f1b0a1bf26c0c09f0016024c31a8d8108f535560d28dbc90b705bc42d481d903a069468bc05b00be38c240ecdd1029a030c016881d119e345c37e80fd00be016c35f88ef1a16353467981a101c6062c4b5840310c5345e467805f08ea1bf436086bd1a9a11042968d54903b37440a680c3005a345c40e876e9a2f15fc6e880c303a6017c0a68dd11a2e062c7024d178306060402f80ad002e11d468b817f1c2235346df4e1188d6017c2208dbf0d5635542c885429a2f017c68b8dbe82df16140b74ddb8316376a701c06f03fe1c726fdc0331bb702f403f4dd78c5a17526e9c74d0ec11db60c5876c9ba3017c02c8dd89b93016402d81609b0702f44b544b58d6a13fa0a6c14d096a372402c8d829b9312d474a4dc380be01646ec8dcf086237826dfc4770df9340e0e48059009e340c3a48ec7017a35c2681c2b71a05158e24981a90afe02c405780590f421f3c21185630bba178437f867b1bd136be87586829b0705546c14d03857a36ba25acd03096a053402f84ad00be055470d4dbd9f92018a6d8c5b10ba5353e40f86f09a0712d402f84ad029a12d421a81551c2d12d625a814d02aa340c477879d1c3d340e68180590872360a681cd4f1a0535fe0fd82489a9f12d40aa814c99c319042f14cd58c820e7488a44b591de1e740a6805f00b212d427c8d7f1c2210e470949738d961bba328cce10df9053602c814d1b060534681843b1c41053602f8059029a25cc3288dbf1b863354219879d1b79194602f865092e7017c6d88973087610e475449739d42110c74f424780b2353c4b984371bc105360a682469b173afc2208ed8829b017c0a688ef1b1637146aa84411a99371621a843b1d9136166a9843f1a9905362a686fd029a166c46787ea9a9f10ec6a747eb80be01646c287eb1b8a37246e94dc5887637826c2c9731b92353e21c8ee48c9f18d418242478c9e3614123843908763b9421a843b10721e74764483991de353a123c839048e193c6c2805f1ba2375c2218dc51d3d375e02f8dc51d413746327805f1ba23b626eac2bd1f6537466c2844100be3afc6ac879c9b93017c6ba4d858c9e091c41c8d851b6237160a685a09b8320ac7ea4db180be01646df8dc3086e37026cccd991bb1369e31786fc9b0b193c02c8de51b0a017c02c8dd900b236662198dce9b17017c02c8ce119b610cc66c4d8588e6360647786fc9a871b6c37948ef8036002c36086bf082d1e7623986fc8c9f091c41c80590f3a193c2c881551b89193e41c82470f3a23bc02c864f086205542938cd51b7a258e4b186fc8c9f1e7402c864f107124860bc919691df1e746c2883890cf1b8c477479d848e20e43ce8866922311a437e479d886a10fc1fe805f0f3a1644490479d80be1e72433c2471072017c00d800b10ce16440aa85271222105c4b190ca9223244474b49638036002c31884169243055475148678a4e12d40aa8e98896b006c0059097082d091e41c8247096a01640aa8dc6896b219c02f815509691e760aa91a0848f3604123886712c6016449085211bca091c4338963124214843ce84351242350c3784d8580be01640aa8dbe8f3b091c43389631b022484290852d0f393606123883902360484462c85b072e23126baced308863b626a1c8190f6213d241cc8391a07017c70d48399d2210e421a843b1072388470f8e230b2220fa4c0c6eb0bef1e3440b42478afe091c748857f10ce17dc12380591b8e0554123897380b23792498c5b10ba9193e0aa8dc080030b0400045f78a4614744988121023623841cb8874848f17dc327897310ce091c02f81551db125ce21d864f0bee05540b78ee5119e358c37e45f782de17dc21a8839107e387a2fbc16f00be3864681883e8be717dc35785f29073006c00586c10d7e105c680402b80563e52327ce150c9e053c0b788391a863aa441fc8cf0df920e643382468ca33abc21d8ea48c9f016c02c816710ce017c25ac52d09f212b674d84351d4905be433805f00b220e40b78dbf0886244475084ad1c22) (ReplayFast.packedGroup 6 0x18e4171916488371b748b543e38dc2412a1b9c3b123210b8e3f882cd90061a1215ac5b30c4a1752123c68921d61bc20b4c313070d03b60768168848b128c16886170ced082e7538eb70bfe39fa101c515099a14320eac3970732294a0e9c6d50d961b4466041af88721faa0d5c38b053a3ce20b7d15d0d09053602c80cf1e3d04c626e8544821316f4013400b8d8e002a083c20b059903a61b986f4817b189c2df845d0c3102b61018252813f19cc05b8674813309fc1564097853e0206023809280ff01b407481ab1f5101f601c810880bf1b242d291810dd9013e2fb86ec8007016c0838003009e361c21d8e36809f013c02d8003020e017c21a843900fa20fc719404f8006041c0a6804f00be10d403e802d0b22165c2bf805b0dfa36fc2398e251c5637b406181a90ed901f602d88ef1a11017e0018d86809f000c6c381070006016c21c8e32802f133c276400b8e5a1c0a002c7790495000e02f8017035e091400b800302b639e4083814d048a005c001805f0262002c0b7883b01c6013c00282e300f900160a68107048a005c001805f0262002c0b780cb034a121c0ad80fd031a216c0e990470ee600143d6867f097101f606581a5013e07541c981d28017091c0ad807d0036002c20b852700fe020407180b1015a016402784751aee35b4038848d07ce0ad40d28d7101920adc1eb80970a0e1ea46bd903708a1020602e80591b5611d46b7407f8016006c20b84e901c6017402c803300fe360c6c8407f809e026473c407d82b6017402c804f07c601f46d580991b3901f61f188ef07fa056c20780810066143c071805d00b201fc6c88da9017a01f203fc07b00b2013c04c8d951b363b1c15b848d07ce01fc0d88d9f0b2246ca03fc04f013200cc03d806b01c601643ab809706721cec7018d9700fe364c1c08d6a813300cc03580e3034a02f404c8dda87c7056c07180b1015a017402c804f048e11d46bb8d6d1ade01c424683e7034a0ad46b880c9056e0f5c04b85070f5235ec2288591206d0ad647780818d1a0202123c0591bc106be477852712c504c600b805f08ce000c122815b029a038c083805d00b2013c23781af048e0ad46d58d9d034a062c05e8dfb01331cf439d8755012e04cc04c841b02610ad60a680330006005c122815b018239e40d2816f0ed9091e00180591af906be02c806b1af902562a0817e80bf000c00b824502b60534071810700ba0164027805f035e091c15a8e79034a11ac04a8da51b6e35cc15b80c9031637ec39d8096812b11ac0d280e300b2013c1f18039083e026404a80970e76376c6be441f88d601646be805d00b2013c0988dac883b1b0429642b5820e005c00181af048e017c122815b029a0ad420e848d00b2368402c8dbb00ba01646d680c9034a038c02c804f056e1d5c19c8dca883b01646ef42b5820e005c00181af048e017c122815b029a038c02e8059009e0ad46cd8da91b9a36e40d283e30072032415b80970ebe380c6d983811b1a060c80d43d7834a03243c542b5820e091400b8003035e091c02f815b029a0ad41eb88cf09010f5e123815b00b216441eb81a50362367a1ebc3d70dfa02bc02c80192076130431382871b42017402c8dad07ce123402c804f0262340c6bd85070ac50f5e37d8480856b1234071805d00b20ad42c88dbf19c633346688cd30362141c06482b70f150ad646782b485c7017402c8dbb056e36b215ac05919ca1bf2123c24700e20164235847719ba1bf2123c07100d6016466589111aed025e3a980970e8106be0018dc282c309d43c182b4813f1dbc3b587550e7e025e20f813280bf000c1228107029a370c02c8ce501021a2c6f4805d00be17cc02c80e300ba013c1308dad1b9e368c2f083e3007207ec41e8723232902067838005815e027c1ba83048007005c122815b020e10d40028097000611d472b4003812e005c122815b00ba390c04b8107029a00b400b824501c602040ad804f1bee02ec00182611c81020604b8005002e09140ad8107029a020405d80c51be502060ad80e30162027c72487890e5e1d440d78081048e37d433f8591099102063c487310e7600b40b08080848f1e2415b87370e4a0b8c6fb816181c61e2439787510eea1cc439d802d00fe0a3c0c38e391c9e0e047224097800a041c21a814d002e025c467816108ea354437e4161886a05840618e0103161d3a0b0c8ef107d025e0d280c3005a038c2bf859102c21db404b81af1c1505860618475102606bc76540978186204a03ecddb12d612341f3873d0e721d543ae879f035e36242284005820e05340168017048a056c0b08097018601f40028063087210d402e8e6b01c602c4056872f0ea21e7c0d787fd1cea106c20f846f0aea39cc2978450800b00140618439086a00b4071804f1d8a399403181fb0e5e1cc43a8846f0ffa3b8420d80710e3900160278005087209847454005834a030c0718789056e1cbc39987510eee1ff4210841f000901f621c8e07018600b4031818b034a030c01687310e6a1cec3b8807d07220742001c06b0005025e21c8e5c800707ec04b80030836437a04bc1fb00d602ec001872f0ea21ddc38d8133083a025c12541618a4e10e421a8ec51abe258a00bc107048e058400b8dc5020d05860838017087610d441c879c802f053400b81070a0a091407e816107ae)) (q (ReplayFast.packedGroup 6 0x112c159846b0112360c0e381c91b120e3c6ce89629b13251c6cd8af115fa446c57741c78896016c6c0846500360fac0118013025616347d082b308d601e413c80890172360c0e383bf077236243c5838f1b160c246cfc39713853626139883d030a365c1c989b3137e27044d589af09d713ac2678efb1eb2459a0e3c273070e465c4a081c7060e04b46c4878b071e362e4b1883f072e276c4f389e913be133c36385a71eae459a6c4cd93030a36244a3839309d626ba6c4cd890b4e18241c987f3137e42244d5418595e226b45798aff1b1615440c281891c1d364e59489bb15f22cd45728d9316a5360e2ce86fd22e2360a6cec39713b6279c88d89d89b370e4c4d989bf223626c26cbc393136936265a28b4315c60e74395458d85ea016c1c08d811b120acc2c68231071e363c23283eb1282258c41f839713b627a44ef855108063b2a6cac7c50fa516366c78465070205ac1f583f91b0209cc225858d1282174c6c58393136626d44db89c10aa23b2c20189ae9b2715440e6839d1c9936460e6911a9b17362c576458d9b1e11941f5844b16162ca44dd8af9166a410c3e387d50b19363e2608fc68b1b07342418941095616345a94d8980b61194011817f036a0e040b583eb07f23604139844b054611ac2eb8d89128216743c58397071e258c4ed89e913be361484f4d8da0863d643764d8984e620f441f8d8b072626cc6c489b69b172bc457a8d89a08636162d390b50f95360613c807905f235f4232801b00460fac6c08d851b0f1bf424186ad098a405c1c34d8585f235f403c808901721bf41d58d838d5a0e1a6c0c38102fe06d41ef4d7d897a128c349405b9ade016a6bdc2cf2312438a6bcc51f09e903b607681669aef0bdc1594d758b1e35ce79f86f09ae3415c3044d6f82f23c242a24d6d8c7230ca6b5c4210bc5358631d800a9abb3e1c4ba4d559ef61bac3658b209a2f04044ba4d0988063cf202dc05b117d338621385f891c30bc415948bf9e1e151243dc63b1f2521d63968fcc90e726f41c98afa90db42e431d88638fde20cc382485395ea2bf457785a70d96417a425caf3135a2bbc47a818d12a11f3e4e0839315fd107611e85d880b7016c20e47ad90363f5202dc45708b601e402d858504fa05f4470405b87021bf43538715070622fc22b827300f2112c8c587cf00b601741aa8ce10d7e1af43d6839710da218c43d887310ea214c42585a721721b1c26683091a071f843f94ce1898233460f9859c92d7190488a48e5836a02e245fc45708b609cc03c844b02fa0e0413e86fd0d4e1c5445f88e18f9e009c26180890b3a120c06d896a917f1afc35e88c911ae238445b88e50b4e1b1c45f86090a2a41724b5c04d0565258e1cb838f13b9251e4da839315e525068298714926b0e3c5eb490384621762477c35f0695239e40c8f7a91a3416c8bd48cfa0ae172a462c5a70c121fcc3d388a7880643da44cc8990c121fcc40d87a70de2172c5a1489996a62cfc5a8885b8d8e3c32428c2310565213657a8393136d20fe41f8397071e275a41fc9af07262bb241ec9bb0f130e4c57c45858b0a1e2241dc517180520e61688690906f1c5c38a86e10489209e3db8974903b0bc42c148138db61c523fecb53169e2d1c58d84b31da9107620e845708b601e40be827d00061f3c01387fd01be08bc15947fd890601343fac2f30565107622b845b00f211bc235808f0112107446287cf84f205ec05c441d883a1f3a3f5c1c907360f7a3e7c07902fa09f401387ad90a20e5c45b441d853e05f4095841c8b0b0e5c1c7884c883b1bf42c2841c8f170e3c1cb89e28b0f0b4433c45858702160e1ba83da883b1af40bd81f7083a13ac2c28d5c8b0326f485c89c089d7143c2c185810b0e394c2758e0e8b071e2c76185831ca11ea636386cd15d51e767bd8efb15d5161668f85851ac11e2e2758e1d0b0638323c4c847072622c23c1c6cf19c11de602a91168eef06fc81e42038d96080a0d7c4ab035d0536039814c813318a404c477380aa380a3b8cdc51b151dbe31d90728edb079c468475f8592444a3aec4d321a502560df8094812f034c04b475b8066376a3abc37922ad1d4e16a90e68e9f0e747bb474b838a209a3a0c0bb0fe91cf631290b68e6f04648ba4735837e3ffa30ac6151e291cce0bc85468e4b05e4391c5450d720e2a25cc4a905a202e2171c4b905c51c761c78395110d1c6e03889411de2255233ac6b3070919ce16c83de8ca30e5c437464f8c9e227431288a48c9f18cc31489688bef206c376459583da1672098c1790261158e3598f348ac30bc47e744b98c6212e431a8395113912e625c86350c5a14ce1ca88a68a1b0c641a644e986f61be225cc627072a18d445290630b4e1fcc3fb87f110361e9c3ec880322f217241c7888d07fa221c25c88ab06ee13a42878525113212cc282c58f0d12072416c83e089731bb4365888e85c70b8c31a88830c62189c46584b911b113a627d86b10ded12e683185a70fe60a543d385ca895b413c778441f86ee468a171c2e30c5a2372171c83700d201c4035806f0c4e23641718111083e181c85c90630c1218dc47388cb0b461b848be86330be217bc389824d020e12940e280b91cf6034c6fc441f85c6044431388d90fe2200c34286370c76239c37087130c6a220c1c883ad11650b8e31388d900e2) (q (ReplayFast.packedGroup 6 0x1b1c2908e3e99770244650851f1c6e3bec5cf86ef0d92390c65d4e4f899e3e842258c9f198e15448b387c90f8e1ecc3ea8e4f1cc7162c27781c901fa411a727c51118c538e613c8e23116e254c6c38e21871e2f2a6c6c4970986388245bd0cb116d240e71c8943092e11941fc8902916f09e4139844b116e393c6c68e631cca1fc47198803160e2c3472b8b109ccb18242d38b4521722d02731cb2516562cbc72ed0b91cb7395c72cc7e7100138ce267809100f2112c3f987f70f661f34821816b033e03f427983fd1286125c232801b1c65395e31d90790d06394e1fe84ab12853676369839d0e093636048844b16522c2c5a98fa116a23674363912502d63632728c07903da462c0ce859d02e23eb2727c8b71c9b20dc83d4e4b8d9a1bb2722c5a70d9a17dc304483784f2024403c84a308ca006c1f589431c660e0441b4e33833a037470fc1d7017122de13c809104e6112c7d08df71c3e388c7198b0716062c4445b8b0f0b4e361c3048aed0fee1fbc3e688331c8a38bc5824e458aa2427c7c1874f02d60e6c8cb8ada9c6738bc7d08091089639142678d851c6638b459885a70c121fdc3e685351c93157458a4e33968a2cec2d386090fe61fdc3d98e329b0b2d0c5ac8d85167139167d0844b164a2cb45918b2f1ae3169c28f8d710c11390e12785f29c47024403c84a308ca006c1f58943098a02e437e81710d5a06740db83869c3f2cfc5948b0b1c3e388a6fbc9411b16366c1c08df71c83078c0ce4e3f8dde20643d887c709de410c07e816b033d02c605884649c770fe42324d9d965236745854e198776386271cc0790816104c01381750216067a71bc81910421ec4719c7d920cd38c606e819c9c5f13043474e2d899e36ac3e487c70f661f548334e2b8f9a20d43814e2587fa250a711c44b1f423674705c4c11b4536765a88b53166a367428f8dab1c160ff43e380fd0faa41926c3c09100f20be48378d7d08ce13146c38e2182e202e270fc0910896128c33c8fa11b1e100c6ce4e1d85f61a4a027c5ad0d92013a70cc6e30e31385e3db87e4830b432c0c24e1393720e4c57b4dc39b8626ca708cdd11c1f1eb44184e0d8a3e36ac3e48dfb90363dea6e4c5b10bdd36f63208f9283770d3c07ac1bb01ea05fa6ddc39d15c9214e1f585d28b030eb441b41859f42061413c805b0896214c6fd85809b670e5c1c789e69acf26fc1c98afc947b36f4439458184e61bf435685811b6636ec51e839713f2381c4fd4a3d947a0e5c2908d67217235c6363905c9acf35c45154a3d872e285451e863b1ace15745044dbb9b9236ec1cb89f69b7709cc1cb8a3b1b76289c50986c70b4e133c30487f30fee1f843e68309208627440b58e05874e465a6fdc4a30cf137261cb8a389b6736cc6e48397146e28946fd8f7b1c0745b440c4dfb8a2a28126e4c397146916066fd858116222c347038b0e8b0338346e489bf138238142c04dc99c1e380c6e490b90c761b1c3fb87ef0f9a20cc8218df30e09380e5928e030a2a2c4a707cb2d16b2133c85c87f70f9a14d42ae8b1e9c1b2cac5ab8b41099e169c30487f70f9a14d42ae8b1c9bf72d4c5a88b2913762c2c36384cf1c1a1bac40c87b10f8e37ea706c5151635382e6d584cf0a3e3de2703d0b91c0b1b1c2fbc5f70fe5380e2d386090fe61fdc40d87b30f9a3dec3758b2f0d3637ee821818909dd36166c28daa90a7214c37e88370d4e0efc38884a308ca37dc1f584c30112120a468c8190de1231628f8efa90a720dc1d6883f10a637ec41b83bb075a112c46287110d8a0e5c1c789c313b2276c4ef8309099a169c35287cd1de2258a462c8531bf620dc1df83ad04e6112c25184651bee0fac044848301be0acc1098397071e23144ef48539bf620dc1d682730896251c41f8e0322fa14744298393137a26fc4dc88d122c9380e41b83bf075a09cc22586370946181c2328df710e61fc41f580891006120c700c4ab0d0537ee41b83ad0f1537de232801b21c537d66dc87ce9be70e6c0b583869bdb14748528daa907b0e3c5d6478b8f1620f26f1c7f11bbb200c3414ddb89661a0a428c2f110a1374636786410e0537360ac83e09b970e5c4fd4dc9968a35c45884dc5872e28da616cc2d1869370e1c98af097cf2fbc3208be69b7b0e5c6ddc38f13c930b63208c2c9b730e5c1c789e89b6f0de41ee4db3872e27d26d6c63b0c96325a617c63b0c9630ba6d2c63b0c962d220e3c6bd0db61c44251846507ee0fe40e341859b4a06126d5c4cf22cd36a62768509086216226d2c4a3097a368e17a86929ae3169c6b891789b433bfc7e64d9d96522cd45a88b53099e147c8b38d919eb613b26c5d0532059360e59789c1164236445ac458da1aa20621bec04d082d061617a8184838f1b6c1be418580b611941f583f90ba6016c7d0858d038e0a8c6c181849b130eec8cb4d83889636046c781c91b1211941f5801b04f201e424184c50172366c6c5437d8d760df438a41858546363c23282131f42006c6c0827900f2360c05c8d9b030a362e1c7896321660e6c1cb89db13ce27a444cc5511b8106166c78fa11b02112c6c5844b04e6360441f807904f2119400d80b91b1e008c009812b1b3606146cb8273089614741c989b70b4e22626cdc3bf1281362e4dd8af9166a07346c44d83898a1a5a0e3c05b08ca3e842c6801b1b02) (ReplayFast.packedGroup 6 0x43d4720c0871c813ab6083850c9d4f0bfc3494e678b0a0e5c7334e9f89821672733ce0b1d3e399a751c2d107093a7e2d3845708960e646dc86fd0d5615140bd8e9f0c061fcc750c7a722f13a7e03c88811ea218dc3484e9d96b2192c5a54e9b86023fda462ca3f118a292274cc24f1fe53a5e36d87109d2b0e544ca4e9193220e444d64e898b0a0e5c7444e8f89563a2e31b868e9d1325046dc4e878d921bb2742ce5d135d39fe5448395161539f61ca89a69cf70e541c789949cf307cc2cd4e758a2a266234ac5f304aa1a52739c4971ce3128c3474e6f8b5a192c3014e6b9f420752733c399149536e61c98db89cc70e545444e5d872a265a72dc38f1caf0e545354e518732290a727c395134539367229045072a1fcc4d4899d103642aa722c395133d38ce25180b89c5f1b942864e0b8732293a6e1c39514ed36ee1c88a4e9b730e645204db3899a27626c9c38f1369239e86a88e690a70fe44294d8d871e27826c1c4e502fa15124a0c3ad128132d62aa8b1698eb0eec613c6e30e29212e17a86968f9f32442888c588eff36ec5a947238d720e1a33ac179117d161602d87250257432c09544eb84620ab20fbc6750e2904ae02d8585016201e409584c10b3a1bf427586ad070a309c391412b80b61614155883f00b631d42c28d9b1f420aac22581f7025513ae0da81b7071107de1c78cb512c504ae2c28c75016a1194011801302560fac6cd8fa100b60aac22581f7073606dc0de83b907161ab43bf89471096360c6b38dc3072613ac4d541f79b3602d423283eb1f420aac225838507120c1c356831903ee1dfc6c989471b1a169c6b38dc30f9e1b1c2678f571b5536365928b43168a13ac5714c7580b631d46b8d0b1071531d62c2817f0046119425e84a318e932d61cb8db913ce38344ed4c7585ea1a52425c84b15fd0aae17c82ad055e35f415584650d5a008c1c58385037a05fa3bfc46b0d1a0aba391c2fb0efe0b5c349458580f2016c22d84570e4631d40bd817d0b0a32d265dc08f055d32d617d82ad055e023c110802698eb0be4157846b0d2d1dfe17d877f0171194632888d8984f128c6d14c0b892e16625fbc51b0dd5262636e85f8926b36cc6b3492d88ca125c2414903816a0f1245bc58b1e7e1baa0fbc1b503ee05fc052802308c921462aa8c40907b104484748378966163a0e3c7c7211506160488df680b7061402d8273089622dc496883d038e214449a883712a60e3c7038bb2906f24d442881c7107a22dc139844b106e3864481838f175239145ad4953871e2eba49ac851038e20f445b827904e6393486580910162112c65d8e33208a24d485c8d8c926b112c8228bf718ea1b1c71f850f03ce398a470c51f0de121460e3883d04f20244058827308961604728893510a202441398953131223843b790b91cb6305a470cc2b0b4e41143f987a711c126261398c27183a41143fb87cd1de230124a9cc11182a39746054935812202c472889890122112c49a8e33208a31d485c8c930a3e07944a94c75991e38b465a4935812224d463a86c721721fcc3f8881b1006395c7b38c6898eb31e463885a70a3e18243f987f710361ecc3ec86eb0d36419a49acc8918ea35c463641c7907a22dc13c80910162071c49a838f1f422ec249ac44b0b023e847288c3f1876304c3b78c1e838f240c49a883d116e09e4139844b038e32ec7198e4f21720e3c8228be09b1b0e3c5f24bf7871e2fda65dc38f179a2f1c72e8bd0838f09e4139844b038e32ec71986090b4e256e1c78be2926b20f413c809104e61604428893492a7133c0489047033a03f40b584ef1eb6410a49acfa1089624d471986090b4e32cc85c8cb6926b3e842258c77190e3974645483d916e256c4a9883d116e256c4a98279012202c403c844b1c163934717893503ce06746c6859c9c5f38b47114e0b916e256c710895384f2024405885811ca2254c61a8c0f18723f6460d4953812221444a94989812221424a9c09112a6382c71789889cc701e40ce8d8d0b3d240e13e8091120602c600d80b09c5f024422581e5033a05ac82187c9103614847bd4989931239446504e0b899e37de28f8e370de1254e048895318e6321472886c718d6147c37588191c6e1f7c34f88e18b96084c470495b916e256c6fb8e0b1f4230da705c2791c163e844ab4e23871e2fca705c4cf0122112c7d08985198e39447058c9e9bef3e84641495b838e16044abc38f17e124b602d8185116e09e404882730896432c6fb8e23125a361c4ab895b1cc6399c717838f175138be13985a70c120e3c3fb87cd1cd638bc5d34e6b9de22e8a733c6c70122112c2908e3e9ccb13042cc4e3f899e38fa731ce63071e2eca731c44b1c66393e1c786090b4e2f924adcd871f42256c727838f1761393e711844b1c6641147d0844b1c9e38bc6484e4f899e382e2a88dab0f921f1c3d987d50a3a398a4adc38f17f1255e13c8d871c46432c4ab895b1c160e3c5d24e0b8d8e382c139844b071e2f145e3851f1c87169c82f4d879c460be46c38d7d003611924adc95b1b0e38e61c78bd092af3e844ab8d8719770e3c5e7492d80b6061413c8e23012237dc45b8e39197624b46c3883c9977388c86580911e66112c2678cbb1b1e130422a89430b320ff428784ed082e1ebc02587c5033e05ac8214cbb899e02442258e4f1976))))) (q (q (q (ReplayFast.packedGroup 6 0x39c47ab84c102563c7c85a862d072a016c53550b5871e3c7a850c3c5070917de36385f71cdd3d5e0958f1f05323d5a83dc31907193e1687f91769eaf112c1c78ba517662ec45d386c7174612b628c84ac9e3f04ac5768d671e2b0e445214d678c5e3c7a095c12b1d1e359c6bd8d8b1b8604ac6bd8d671d1e36e61c78d8b908e293a6bdc2991d1e36e26b3c2991ace1304095862d1d1e16746c58d7a9d2b100c748d179229a1f92739c4cd188d359e6b38e718c56432a6b3c62d1f42359a6cdce731d21359e6b3829902563a3c7388db90162119401283eb20f6198c1438d9b1ce70e3c1cb8e949c8b0e5c7224d9b8c5a1bf40fb86ad1b3643d42628f849ce318b47394d67853204ac7478d671b730eb438b81f70946198c78a84649acf0a640958e710b4e3a3c316917f016201e42258f5708ca00941f590a10c6e198c30182871b721fcc0fb881b077e02e42628f851ace26d428f8d6722f6384a850c12b20f718b483d4f578256362e3168d8a9d2336e47484e8f8c5a0a6405880791eae366c6c582fa9ce345fc2258b3116862c9459e851f0d9212b458b412b8c5a04aa727c3951c7f0e5c4d14e23871e29da4abc38f14dd239e57b8391149923260f281a082573e8447388c91ce204ac26089571c4616547274e2389821e2c710c1e70b39255e4dd8a4f0b2a211a095c29911ce232473884c11c463884260812b16a228d42ca89568257130422586c7025602442cc850f1c7d38865948a110b2a3882711cb53146e16547114e7191920a6478f844b214a42ac7388e8f2142327a747d0b30d8e36ac2a8851f0f9a1f1c41a87d50e063a3c2c44e719ce242aa859c395156542ae5538395165142965a9839515a142867069037872a2b3a738cb511c1a2cd2464cfa1119139ae26085951cd5368e1c790369193368c4648299098216747388d7b816201e42328fc70026034437e918f01261ab41c5838703b635ea6d1c8c9053213046d184a31f8e0244095405b80b604ac04889430562423e1f5837c9193432c464508b872a26727f3c39513353ece1ca89c09dab20d46c24ea19f662bca6c2c64b0d9e1c0a464c8e70532112c78f8fe71d4236144648f3f20ce133c84583951da9422e2d387cb0f9a1fbc822839504e6193453383090da61a92833c39515553cfe1ca8ac09193112c3638f3f20ce133c83283951192145454948c98b4e232452f908986122602833d06720e70e5455050678a3e1b1c82fccf10ddd3cfe7178e0d072a2aba717c395154538b61278e2e9b0b3a842258e2d16862cb459c8d850b4e133c6d5855104e61f243e6864d106a2ba47bb86d307363cfc3f04e2d889638b482f90651492148480e5065899e169c3638dab0aa21f243e587cd0fc21fbc41a8307208a43147c1505f9646291c28f901d8b4e3dec40c87df0fe2172c14890449c5b1b1c22589b7164a2cc46d585511c5a1f34235883521861a3a750d01d1d4240f282ec39515ad3a86225904b1d42413e1ca8ab89d430e547508ef1153d412e1ca8ac2a07b0e54556501d968a2cec80e8ea19d421f2280ecb2f08963bc45904fe79e3e0a642258f5b203a3f9a81bc39514f53f9e7bc8fe715fa3834579501d9ffe0e3c1ca8a711c1a29ea7ffc38f1fef0e545374fe79f6638347e4c39114a53ece1c88a489ef32bc41c88a469eb73d6c7b3c38f072a29f27adca5507222bfa7acc2f91ead361e8b182791b0d3d5e095805b22c53cfe18383849e3f04ac02d82f522c537b62258aa71bda2aca78ac025050d239e1cb88e69dc305ac1c44e6b80f2130473586fd0b3a02dc05a8d7d0d5a0f547a9838502fe00841434ed5955636ac55b4e6b88ca004c6c7918b012517be35386a90bdd239e4738181025639aa473c18102563b541cc8a55080614844734edd860e0e2a76ac18102560e648658a4a853318b414c4ecb94860e644d74ec787222bf2761c39115e93af61d681f686c30c6432683a70dbe0d84083834c9d1715543814e89873226e273dc399136d25060bd83bf200215122c2c7d1102d0a6614c85851d1219d44a08e7b1d213a2674482989d0b16943648f0c9b530c2436b878c86030c0434b42999b520a642c286751d09399e2ed85d5082642826d4c3971b51394617f83da9b53161414c8e508cfb19f434b4da18fb21f0c3db86d1099a15546d44299a1960a6473385850cea3682726ca7b072a2bf26d0cda1072a3e844d34da19f4226fa4cac39516a121061c789b687af038c1eb42999cce161414c88410cea393a420c2991cce115c2c280791b423934260859d0cea0e54420899503c23d4434b4e4d9b420a6473385850cea115c03c844b072a21044ca86fd0d561ab42a2817b1ea23934139838507523f9c34b48c991921932721c39514e536861c782989a731bc4678c819118b1f7c8bc42999cce0a6433a89ba908f0e4457c42999cce161446286751c86115c03c844b1322211c4d686fd0d5615140bd8f511b42119c235840319e20a6469c4e438cea26da464c2731c85231673384570b0a112c4648eb9118a13046d0ce8b22f123161c88a55147e2314524839d102e36845224eb98722292a464c8c907223ae2745c5a70fba1f9c74586029d730c644408a55132205e43928387148a09cc167839b0772411487a87ef1e9e20cc7e68a4891930c644db88c902f21c941c382cf0772) (ReplayFast.packedGroup 6 0x3e0c0b5839b02d149ae1fe847aa4d32adc1c88bd8a4cf0e445e752659e720caa931ca8f07222eca930c391154d497e2ae87c50a6d49765eb839115652fce5f9839115a1496e5d28391150149665da83911521495e3e487b3002d49561bb909ca4a715546e85251808e067a927c37b0de920461c58811070d3b563e68ed4a49b0eec8a647d18fa22002925c63919354926052857aa48f18ec3698702a3af0eb48eb5245878a3d4a921c2730c0949068d590eb22f548fe40f87ed0bc948f60b58e62a4770c3491cc30b1e533ca4082523783fa1c7c3c08274a46b08148ed4edd84e63b72919c3ad0ec5176e31585daa3db14d48f6853a8ec70dd4894416d82da1d8c004523186ba0e9c894522f8c761a0a916c6610ae9436635f85b121b144ae267912aa45708dc2ed50efa1de1bb2914cda32231489e72d92259e2a2bb2911c3951505488618486cd0679487e2918ba6802b0e1c1c48015063647ca90ec6c91699486e90d8b390a3a2c3a90dc5230a422c1290ccfcd1eee2dea90bc0a72325482e24d845708f5005603a801523dd2ff65fe851d0a46482a906d1e30709084600c8211050202e25fecbfd0a4248320b1c1e50336127c0b151f3a3e647a25fecbfd0a36307a90ac39523c9484e03a801d21a54846440920f872222c2906c51318a1482e28b8c0697331b1c36686c9173148262db82250bb1481e5a98551165148162918517163d480e59685191625476636d83ad239a3d7c2548575014e47620e3cfdb0a9e071a8f6c16b23d948062d686390c0947fe36686cb15b936561c88a3e8a7316246ca8538a3fb29141c88aeea3f72ca42a78b1aa3f312842bd51f7a3ea2cbc2a78b20a3eb15542a88b12a3e702bc14351f194a20e4457d51ef870e0e2403b91e2a3db15342b151eb80ea01dc1c451e9a3c6009c8f3c17521a53ab61dd86e323a60e140a08eaca3cb2aac7ed8a9ca3c70c6c18e8026a3c301d4039819e9fe70eec3718ff30709477e36686cb16b9475e1c4838700ee1acc8eb45638ac647328eec3ad07b924b64968480892f125c23251db858a0a1a8ecc1bf2325475e1d68f53071247561688712a3a70c641dd86e321ca0d528e8c4a90e25473e1c286150d7547361d68714a3971b343cb51c98c7613528e3c395156d471629487f8a38746b438151159b5e3dea866c5ad0c96433488a4ee18d360e6c302853704e63b828e0c5550a3246b426a51bf83d20f7a8dec6c70c823d12464c11b119146ee372824f0b6217c28dcc395155146de2aa8bb49d331b9474c44f78d6213dc37951b5874e0d7c28651b3899613ea8d8d0ed1fa946ae3208682a15b0c6485651a18bea17c42538426a32702cc0e28f52a13f12cc6d78fd498bb0e3c53c45af84e6427a2afc2ab1f9a464c62e41618c761b4c7ea8f031032207c40b839f07421fc43938eff2172180c34286830abe16bc0668160a3330e541c78a70a32f05ac29d514d8dbe0c641c28107229946563688704a32718ec30186990e0911b685b919308d9460607e8e638392066a6f6c16b1b11228e139872586320eec1c2446d88da42cc73183951b86228c6f681790e4a115c2a28f4b0d720e1c1d590e29bdb0e545688dc3089646045678fa11bda11c407e88c8a0ff41fc7e64ce18dba05e4392845b08ae151408385870d6a33828c0c39515122a9c7068ad088db460423647ad8c9a0e9c756446da32a11b43d68fa1206d46563d6919509f614a481b51958d620e546e18757159d464e2c08dc29fd3142475ec7bf0f911eb685b90b3231e370c2c087ad07fa3af47ecc3951fb13af65538c73190a148c7f48f7a8f5b1eb485945818b023af2429c6c70d9a2e7a3d6c7ad09fe0e5c1ca811b13451eb622586b10d72137c23284a30e220e545538ad10f5a214a7eccacd1fb22b428c7c63120653fce0838ff29b870e3c6e1518992861e2a7f4cfe91031460e7278e0b137546060988e4ea2cf0e5454848518aa221428a6c3670a1945261ce8fcca28316b4655511b84ba17ca88ccfc915f9445e2ae855118a13a267448a4ca2270e644e050ff968a0aac59e50e7823613fa872c10707093b0e7618a4aa1bf02342088482a1a70e2c1c382cf050d43161ca8a74a187148c73585caa16f016c85ac62d2065427e1cd8388a0df1574625501d8d6e0e127acc1d5137d3d5e1fe8f849cdf0e544d04e6b9e161baa6f9c5b7044a17526d8c62b1b6123ae06488ea9b0f0e5c4ef4d7b8d82369a6b3c4dd009a012427f48538aa21f24418909f025737cc7c1405b8256016c5858d671cc5016e3168fa100b517de1bb82ff04d50aae3258e6f1f32445214cc395151d02c6315868e80b70a6402d80b10c56214c23282ff1af902c602d812b053239ac1558f1f053218b415580b100f217dc2518465004a3d5c6bd84c52162361a7abc3a905a23cce85883849af718b48a445f7853218b41558d7b025602c479980790896360424b84c508ca1bf401283f90d5a1a9c6c383a9070a041c2fc85f69b0f02e414383ab070936063168ea6855718b46c38d810555361e17c862d1b0d39ae316805b1af604ac14c844b161e2c445838f571cd6290c582852320393d5e3168f589e3f0e545464a8789a629fa2fbc395151e17dc5434e8f8c5e41ba02dc12b1e3e016c85a8bb11ce204ac63a8b5b22fe2eac2d686cd17523a3c8a08a6a80b7)) (q (ReplayFast.packedGroup 6 0x2de620d8c7e90c70c2436c87e08eaf05ac0cd449189221c263d5845084d30c243ab405b80b60d84476909704d23dd415588630e122144563837903ca0f741cd8707105e1ec43e38b79072a2af454a8a6109a60c2440685ad08362aea5bccb171fb605ac0cd80fd023625d45834ac79c5e2c92384c05b11da4af4358916a85572b0c1ca8b4484d338ac7ba88ed00b60d8413490a50aa20de40f283dd073643fc41787c705560e5454c8a630da2134c184880d0b4a106c56242ab96363f6c0b58f6b1fed09a685d82ab1c563dd4476857300b60d84134855106f207941ee839b0e122b1c1ca8e5e958f3a3438388330e4e2de4528829108362b1a5bcc63b1bb51c261bc81e507ba0e6c2a885a706c23dbc1ca8709153629945bc86d109a60c2489147098c76455c3844f6f86f207941ee839b0aa20d8474685cf0e0d397e20d809f08da3ad23abd123248d173e7e0913c84d30aac7158f7511da15cc02d91710b9e1d5c35882688b9f42ec7b785a706c207942e78e5f072a0c84192914a9cbf2c8458885112325173e1bc83e106c2397c13186f50df21acc2878f39093e057c07e9193072a173c5475193a33e2c428a5ca9f151e29a44ba84d30db2452a8b8c54f23ee0e5454f50ff9f9a3ddc5bb4b799f9a3ddc5bc4e2b91da0aac7ba90ab1c5642ec88e50699f9a3ddc5b84e2ba0d243fc31d8e2b22af20cc3938dda9c57491c715511da3722caa87fc77d072a47d2834caad1a070e5459742ab80b623b40bc92bd09961ad435c84dd24260e2c1c390d300320eac1cd810704e605e493283611e9642ec87184570e66153480984a51312340c5638ff7072a2a6453182ab158a1b44184882f0b4a20327fbcb1b161636964a8918111e92b1e7da863b0c9636941ca8ac69f6b157c7cc87089a073dbc68190a49edf2d5c72cc39515a9340e2d38e59072a2b2c53486d70c720c24681855e9cb329545a68639027e39642af4f67a0d218121e5cfcd0796162a770c3911fed308e07e82130661233e7218a4a8e9f200c417868507921c221a8c5510b4e18ec3848ee10e050a360b58536827f169c342828d052a233c2af405b827e05ac85d805b1eea0d44611874f1dbb0e3c8f8474f9eea0e443be92970e9e4a6a715ce2b18862dc431d914d07361c22715c6d11f9a1c0c1cd863b229a2e02611cc2319c34acc57d4c23984638ac5368a6f19c229da715cc2314f20e548fe8d8b19c31b447ed863b1c5529e61ca8af08e9f1b447ed87cd106a1d3c7e68703073618ec8a68a62827f04fc7ba929c90c71b443698b728ffb0e3c5a2413f80b642ec35e813f11da016c2b983510ffa42ec431839b070e0c1c1c78c23072a295c5368a7914de29dc3698edc90c723b402d857306a21ff485d838f10c51df62a8877c90c74acc6e18c230b4e18ec384882f10621fc42af827307160c1c1ca8a5714da29bc36984d30fc11ff635e87fd06321b7c1b3915725151ff67ba91f7217633841cd838707120c1c18d8287058a0b447b3877f0ffa0e744314f679d1a2bc457c8ad915f62bbc76ec5a7248e134c8914ce19eea47dc85d8d8b19c20e443fe4e8d8da21b4c56e47fd8b4e291c51f8a51148a1b4c3fe874e99c3169c5788ad915f62bbc3698f770ffb18ec269882f0fe2203476e855e86a33dd43fe4269823614a427e413f86321b7c1b3914d07163ce494583b7020e046c7b7830506a2066c09f826898570c4c75c4c238aa246da431cae70c760b7474647fd91da3d6a3c9c8630abf169c302446d8c963ed2155cfcd153625ac54b42459b4a18e45a6413da23a434a02dc17911da425c95e86b10d72137427190d307160044083841700b6485c2bd881124160d9c3c98351028604f40cd405b82f223b495e86b921a613747ba8e41070e0e6c1c582730032132c84b85470896016c6708457048a13248b8819b01fa11b43fe855f0a3a0aaa3fec1790a8e03f422590450fe61ecc3fe851d09dd1ff672d91928abf43fc15584ef0f6a1ebc3f78eff0abe3d9a155cc2b0556308a236cf2308da1ff23c9c6b90d621e4c0eb52c188b6478a95fc117011a067a95dca5511ea29128c9cb1116160aac58441d782f2484c40881d723264aea95ec1790a921d9c22b92170af54aee2a392b988e2067295bc38f17c14ad628e8403002d4ace1ca8a78a5630e44542519f8966467a957d16f1bb94ab620184cf1d214aae7af84a910254aa6954921321a60e2c1c38019059e0efc72080b8a55315bc22b8546a54f153c7ed8ebd9d7a142a952c4a10ae94a8e5e3839115454a865dc83911529094682182510c054a7e1de8f5f05a241c292bc4f31c2e45da880d25722014a7684b8eb89c870e3c721529b871e291275cd29b071e3ae294dce4315e94a666e18d8aa52f0e3c5234ff79fee2bc294acdc315f14a4e28e8e94a5230e3c7bc528f9cae2bb2946c54f0b154a2e869838b00420094273911ea5130c4c79c83711e4d4996189836d24c94a1e36a84cd229d4a068fc854897f34a045fc528587224a0e56b88f515394a0647a8bc0a4ff1b2c8284f9187fa3e4293ec3ad20e2241c143527b88423b62483c0b705a2241a93cc171095215d2483c5750e2d224e4498391120d49de1ac832ca4eb0c4c154527386d61da248cc919072222a2938c31306e24182937c63b236149b62a886c70a3e41343e488312256) (ReplayFast.packedGroup 6 0x1ae402d8bf9072a016c5a88ae90b4e1b4c95e8b2d099e1f843e487f310620d4480c8b54932b0dd484e412f8f3e31043d3805b119e43ec4ca805b17f2169c097864d020e0e54702816b0c9a09cc596912b0f961fbc3028e9d0dca46d2097c05b17f20e5402d818115d22cb4881816b025d440e2a8838707363ddc41787b1256943ee5fc89950b4e0e540bc838b020e434c79c921302f23814574838b041e09cc1c383ab1e96084422b85490e661aac2a690191f322d525fcc39516b11e7e02d87a717f21e7a7e9c8cf1d8f1ae495e4bf980b61e9c6d18ec68f4f113402d87a724d12f3e31684828f4f113439b87a6914f0d6479347a786263104467805b17f21e9c56b8aab14f6299c1ce8fd302d63ce492547a780b6233c62087a707222d9a3d3d10317f20c4c8fa816902d643ec1c88bcf22561f243d381190662084c45351f597f20c4c1cd92571e7205ac87d92671fa715448958fd31eed2fe6189817902d23ce41cd833101fa4a145fc4c4180b62a347e4844d18813e6631d92471b5b3e643024d5d9e723cc2620c05b21f12dce2a684cb0ecd233e84b807f119e2abc6358313156749cc84b8ab2919f48e403f9097119e475c0b5817902e235746208dad0a3e2dcc5518a610d9a414454a4dad895a233a5bfc6611b592dce28f91f516fe49fc5b951f58d9a2b1c82891e7872a2c5a620c51f075a0c4c838927d040a3c9c198835701fa31043db88210dde413636586cd16e531062778975099e31026aed09700fe2a146ae8f91872a2c1a6aec44d119f48e403f9097247a357446790971f22147c5308efb10321ec43e3904d154647d454a504d862605e479c91e71529357691c909700fe48f46ae8391209949661c78ae2a09b0e5457a4d5d8722425c7c883130a3e2d843668d5d178e41343e492571e7205ac7ed8bb8a4af0c4c925c11906613576189851f02f23ce45dc833101fa357291ed2b117513e461dd86e31f2148e603f805b212e482e560920b245b0e545a1520b862649cc84b805b15820e445f151f5862625d47ed80fd02d63ce419851e7866203f44ba51d98abe1a0c34291b9819a0b828dbca7714de295c2d384cf11bd3ca628f8a47149e220c43f8a3f099e169c3668efb10321ec4406801709de0c2c1868401080e3ca28cfc39114f145fe1ca8b2c8f3f368c529465d8cba45fc34890150d1d1ce63cf87389a9f1f8c6a751998f9a44ca8c9c28b0abd45c680c8c86a297048c1198330a28708642d39142827f04fc40187df0fe244f4148c2910abd44061c8928e9e173c2c37850898a9a18dc38c4fc9872a2c3a7c8c35906c101fe919807e9ed72adc726c395167139061ca8b0491bf1b3484448b1872a2a72227c44f0b4e40da227c39523ca113c533412f963e2cb447188df16a22ba428e84cd0a9e3f6c2d386d922020db43e48401080e04bc3d987e1247225d2256c3ad0dc60d7c1b0444f90c61f22226c31324e501fe93a8ddb00fe0e3c93a914b00fe113410d91ff089e147c1c88a47147e291477d854f1ed6206441080fd0f8e1f647ed923d0b15113e1c7851f1b1605e46c491ff0b4e0e4451f8a451df613348c9444d80fe49d402d8da31f9101fe8cc914b1c9a147c93a909700fe45c48cf851f116247fc5778af1095a112c31681c702d611320e3c54f038e3e44880444da0321ab4316838b070e434c1df8011004a390487184bd082e11ea03fc07f04370eec371836306c101fe28f807f072a29b453b86cb1ed60c94839407f8a3e29044578af915f647fc5778af1099a153c25690730dd6113422782910436085414a8819103e205c3e387f10e4e1eec29b855f0d12142c31f84b700fd46668a58e4d24ea05e46c4851f2332467e1ca8a6d14ee295c36584cd0b4e42228ccc1791b122be48ff8aef0b4e133437591939032203418390e49c9b49d402d8e4ca2e30eec3718d8918ea1c4c0b8922ca2af1b2c786514ba4ea489a87fc38f244943960bc92a8a0e71bac785cf0b2279308e3ef87b1227a308c2774fb587222a727b5c51f0dde20643d8897509de133c92c4ebd8722298a746d25709de0ff43da847d0fde112c8224e2b8db20c243524dad8cc63d4449fd1bf01710db675e853684d305e426e92a90a9220f4960405b9b5a09a402d9097155e31ac134805b212e31a4746831306da499462591d9065a05ac6498191127e3a826d6c05b212e09a47468aaf02f24994635c39516612ace557839117a526268a3880084d3016c1348ab313120e5459a498984d2016c189898906da4994627832d02d605e40c88c6b23b20f74650839b1d412626134805b24b914361ca8b3686c30c64872850c84d3262474691d906c2016c85d8f751ed6169c7b7826914922c5459b8fb50aba18ec1488e2b1b5909a61ca8a9314be09a455a4fb5962a15746d6882f0fbe106c4bc8b329edf41cc5914f6b95720e5459d4ea18da2134c2ae83430e0d3a3602d8f751bb5397e01091e684d31b44269855d04d138be3c687dd2279376e8cc8ea09b5b2b8459d9247166d32960bc845b257e478a4c4c1790b4e016c6ed836123ae499485d92bd09961ad435c8f4b24260e1c1c590d307360eac1d48273020e006405c84570e66153425484a5131232947da855f171a314c59d88630fe532966d6924b1949376e6ed805b233138ae7cc855e9bb705e402d92891d41))) (q (q (ReplayFast.packedGroup 6 0x1bba3c0c38f0aa20e5453684d302563dea13ac5a70c06411413982bf070a0e6c91081ff04ea1e043bd871f1baa08744bc4299853203ac227813d0552046c6fd81e5033605ac1ca923316e22a7a6fdc5a7072a374c7f98f5a9ba7362c26988df071e295a6c5c38f14d936164ca8b0c8e5b18ec09f40eb81d60aa402d920481d703ac227813d05521cb46c2412b9032205c3e38eff025614da6c2c52f03022c6c8fd8b5916a607947bd8d8510322c2c3e3811b0eae3f6a6c2c4d31ef6206441087b10f8e43543ec84ef1fb6101c2c580e5020a374c0d14b598d962d625fdd01914a11cb6075844f027a0aa4396811b03ca066c0b58bfb0aa235844ca8d5596e22c725fdc1e50236066c0b58bfb1a9f0eb41ba83dc9a5f1d943774bfb96e22c825acc7211e69231613987f10abd1d9640b88211dfe1f647c1858b073607247d1472d81d607942278299027a0aa44ca85511ac21b1c3968b1c8e4305ac82840eb827a03ac154821b8a3247f2075c2a901d6362a0e3c8c515d903ae227813d0552071c10d83350b4e14bc8fb8f5b0d8e47f45fd84d303023a847e6816b105e20c4869880d0f7e07e4075850b0e421d9480d41c7889e04f415481c716b22da2396c72d1f9a2fee1cd838702d62dc25b4ca45147e153c77d8b71104205ac3ec8f6d0b152d6636091ff07222bbc2a790190f2e2bea0e3c44f0a5e04f41548181119e0a6491291f720ca35848f8862d1e52112c8ff839115de071c396816b20fd2c0e6a785ca954b0ae40668786927b0e6c49e86fb10f63e4c88e8637217924f643d90192239241e80c8b2a889f113c09e82a900b624f40988b59120e1df428c91668f5b0d743d647eb86ba39423bed0ab0d8e0e543be8a911ac22aa437782ff102e208477f87d91f9a1fac2c54907827a148c02d82a9027a113c49e813116b240f402d82a9027a113c49e813116b23cd41d684ad02e20e145b48907050e42ac13986c10b4e0e5452e88df0dde132c40c911f0fe21b842af8aa50c72017c5818aa896b3480c5ac91f7165e2ca45fd91c9216a2caa5fdc831103635525accb290b4e3cd41d684ad070a2b7c1398efb10321f7c3f8855f0c6e1c4c35886e1164e18e42e48b2b16070ff417f84ff03220f7a49ec44f027a0aa44678299127a15cc5818d2f0c9a041c8da86e521562fec1ca877d16b22a92697d0ab17f6169c1ca8d0d950229745488cf1899a237a581cbfb23ee2ca4581864d020e46d43728b2716b3192c0054b0396522fec3638adf1606127c3969069248e0e6c5958385020e406469783391a192c0e5818b13070e0e6c6d2493d827a0a641548179070e0e2c49e8b59072a31025acc39b072a2d6454c8bc19f9a37ec4184b5984e60e6c0bc892b92563dea49ec17904e6148c1cd86c71fee1bbc495c819102e1fc477f90451f06112c2a68546889f24f409e8bc10d8e113c098892b0efa2a9c54885190dde206440b87f11dfe43347c18aa507363a62227cbc1089e2d647ff4bfb8a32147c5fd4b59827a05e41c3839b072a2d64620c5190a3e29fa5acc6c7071e21d4536492b872a113e154844f16b20aa47bc86ff027a0aa40bc8387073631045228a430a3224ac8c092ba988305e41c3839b072247f46d28aec927b31045e086ff055224f44ab4c4197821bfc1548f79127b05e495e838710221aac90b81b70a8e24f40ce4bc196b20a64154813112af467c4ab4b5985320aa4227c1311ef104f609e852f00b60aa45e0844f095a1934702810702d646d43728c410aa22d6467887cd242933c641a8395159e36145644b598aa22d4458f8b4b1daa3f6a227c13d025e016c1548b591c9a05ac2278551163e3a841cd838504e633c2726c551070e0e2c1cd8273243220c46788395159e299c54e85a709a63a72678cb5115d2169c7cc90b516a92d665e0813d00b60aa46788b5902d6113e458852f09a6113a5acd23316b133c679a8c41a0ba2d625e0c05b0552368c5b9c05b223104f6097805b055204c48bf8aaa826305e41c386c109ba04c495e870d02792dc628c927e96d31b2c3668b70914f3ed45e0436d844608cc01343518d8e05e41c38f3907360cc407e86ef1032205c3d88eff09de2dcc7c14299825e233c1a88299114e2da46208e0502d6193408383a70a3e0db455684cf11de46d454f812d0d8a4a9a1b6cc411c0a05ac3268107074e147c1ca8b2f099e23bc8da91f7164204b4362836c9883429428f85a717f20e5459784cf25252fe655684cf15ad2da645388cf0532429446792bd09964a4a56bca5511be29a2453d27306a11f2e3d38f0c85330d44467927305322c423d3c2131e610d4609788cf1eb6498c1a88bf324c6147c45382131e150d465f9851f06a20e44534879f99e23bea1a8c5a716d21b349258213218504be02d9097025e2b041a8831324590d4684b805b025e2b041a88be324e648b21a8c391158104be02d812f156e1e9c726412f8f4e016c62088cf0f3e04bc56b8a53159e169c3e586b90d5a0c6453392bd1556133c74e87c90fe620c41a8901915a51f2e02d8acf15ae2fe455584cf0aa2398c0b5912b0f921f2c3e687ef106a43345648e9d14ce0e9c1af86e506c13a7618486d30fc1398e702838714ce0e6c18486d322463dda5fcc05b02f20e1c1cd8ad725062a7407e8e6312a104be62087a7119e04bc18c86ad060e) (ReplayFast.packedGroup 6 0x4f43b284cd0d8e1bbc7068819102e1fc44068eff043718042fe8f6682631c8484b821b01fe04c4075807f0efa14643b2477d958e1d943658b590a9e134c6ea82aa8ecb479c54a421b80fe425c10d80eb119e16bc39082ab10a22b1c3b286c7160e2c5c2668dd48ecb1b1c1ca86ef150a2a54266812a8e4349cc07f421ba12e01fc07585af119e05e41c3839b04360aac3638721072a21d454a4721960e369458b421b82f2357407fc07f212e30ac07f413d9f222a1207fc07f212e3ae407f813c835b049c93b413d827a03ac03f9097035a3ae410d92a307222a149368ac2835b425c03f81ad1d7103fe09880eb00fe425c09383311e7205ac07f45af8a4214645ff421b97522f949368bc6835b04f4075807f212e4a840d68519150a0d4456141ad80fe425c95083910a322ea41a88be4827b04f484b807f185504f684b807f1c8601fc84b8ec3027a233a07fd2a316e24a82075d09700fe016c905407f80fe0c4c07580ff21662cd2097c3ad23ae1c4c0b88b7e81ff01fc35c812f02da03fc2d781ad025e03ac03f831904360e5444b8a5f15422ae40b090b5156905862d388df1ac214c40b0421b81fe16bc10d81ac81ff03fc2d7c07f062603ac2d786b3171a376a2d7c0eb00fe0c4c0bc91d71bb506b602d80eb00fe0c4c7b5412f835a04bc46780eb00fe0c6418385af0b4e0e545418a5f15422ae436684cf101a143640c8fd4843703ac03f83190d7205e43b385490a9a112c1ca8a5f15721b3410d41ad919e03fe075807f06261ab45248b3b0e5a406428640eb80fe1ae407f80eb02db143c84240eb80fe03ac0b681ad0e420c643be88531b860e545538ad10aa21bbc3b28fd88efb01fc075816d0e421acc5c68dc28e431ae40bc92bd23ae370a0d6c16d01d6016c81b416d81fe03ac03f831300b62d44527816d07222be41898b2906322b943668b1b02360794390819a82db01fc76380eb00fe0c4c52786b302da0e445c68af882db293c0bc91d7108d03fe075807f062604bc07f851f1cfd03fe03f8319025e03ac4678853030206b42d78395154e2b4445288a11512298c267855111be1bbc2d485ab1032205c3d887c71dfe005c277912b1f06101c07f816c835b01fc18c812f01d6233c4298313060e060446c88d516a62c2c2d78b29240e133c3ce8819102e1ec43e3880d21aa3bfc277912b0b5216ac2038f8301ca05b60d6816c8b5f3f4c03f426985fa02e210dc6ef1032205c3f88eff208a16bc7c140eb81d601fc18c83130d661ae410d8163171a09a448383950efa148c2d3892b0aa2358453390b514c9299e2a886c711be1bbc2698765153524ae54f84d315ad1df65488aad0a321df2483c26900fe1acc10d86b902c62e3407585a706320c4c1ca8c411a1a12b42a88d6103ca37ec7268cf11cc512b65fc8a8e84d301fc18986b90436058c3598b8d23ee09a418c80eb23fe169c183805b120e48144958d611a5e12b46aa492ba3fe24ac5904907a3ee47fc9018b2f1ac234bc595482783ca2652134c07f0d72086c0b180eb06320c4c3568307119e148c8fb826914aa35845fd42698b4e09a4483872d2032209a4abc4cf1301209e8ff8d55161a2c740b584cf03ca066c35280fd104d241e8ff8b2116221f86266898084d32cbc39689068437086c13480eb0b4e01fc18c831312ad086e03f8313063203ac13487e114ce47fc2d38307233e086c8fe84d31301255e4ab83950a46374a533ca47148a14645b447e18fc209a407585a700fe0c641898957072a31046e947e1919e09a407585a700fe0c6418983070302148c9128f5b1e5247fc8cf8391099e2bbc6d086a484d301fc7e986b9257a1f8489a8395071e221413447e180fe1ae495e807f06263f4c89a921104d103ae09785a700fe0c6418386b900b603ac0b18b7314ce2a7455586d909a61f843e484ad23c92dce02d807f060e0c4c18c85a7025e03ac35c8163072a2dca5c6c3ad23ae473493c871296e72ba458f86d9165a24ae26987e10f923f6c256c16b02363f5a0b1c17923ae4af2075c05b1b4601fc1898b7280ff03ac03f90b3171a169c075892b1d4204c403f81630c9a12b41398107236a1b143728e9d15262a8455c8ab10aba192c6d687029d3b0e5403f41638b4e0e545498aa114be134c46f850f02360dd40b14b8d80fe03ac02d91c6821316ec084492b80fe03ac859892b00b62ff2495c92b025e01fc0758b8d24461b1c377831f072a3dbc74e8a92971b233c03f80eb209d24ae4678ea1257a132c09780eb02f238141c58273070e0e6c2d3807f11be24ac5c6407f81d601fc59a927301d6497403fc07f01d60aa45248ea103ca1cb44ca8b369dab05e41c34ea181d60aa46ed4e9d899e32862ae812a85330ff48d9407f80fe0a6407582a9089f146c58a407f81d6113c59a8ca1027a01fa227c0eb089e3a740c792331675063e093818e9d3b113c075813d1bb51e0677b840909fd113e2d3829901d6233c59d8ab907222f6c798821316050a66075805b05322ce2152cfd10a150a66097813d824e0a92075c13d0a4603ac227813d05321e042a886c7072a2a642698dd48f030a64075844f027a370c1ca8ad116b22a6214cc0eb089e04f43c082989cc7265454547818b4e15446b0878103ca0e5472684d311be37ec728c3a7230939364ca8a9a9bf726545324dd58256)) (q (ReplayFast.packedGroup 6 0x139e02d84e704d307b4134837f1b6d139e356805b20320c64189830709e2170c2fe92ad0b4e16f41ca8a9114ba006c5548aad099a139a2fecfa108e31ae40bc854908e244922e1c05b06320c4c18386b90a5e4ab42d38ee1152216bc52e45bd8b4e2c4c56f85af899a1b647cf91788a5f159c3b344f18626489a273c8630c7620c46ce44658c7235aa10dcfc9151908063ef8ddc80374ab453740098036016c004821b03da039c10084c10b3a0fe42be84a900b613046c043f982e2485a100c21b04022b3c1ca927316a1080610d835107f2065c1008e95180d08063689273040218ec569839516a90fe60738aab24e645fa1a8cc6706a230fa10dd105043618b48609228859f18b402d817907f20064869421ba1fa086c87891070c76229c3688200843743e402d8179070e0e2c13982cf043615a40ed87670e66066c265844b01fa41143f987b3080613c2203c6d10da62dea1fcc1790cea0e1c1c58f4f0aca15a4871413f876e0ee410d400980b60024297813f03da09a40b883438eda14ac187c57d09761682134c05b03da3e840ce84770a561682128c5a704320c24717413f801204fc85d90f304a21b1436e8bf304d22b3453b8a99158a100c2ae864121aa1d3a134c4cf04d2100c0b584ed070e0e443d7839b17ce451a128d0f3099e14bc35e928b02d62fcc1348251153109a6267840309da0e443d7925f177909462ae82098806364429b413f80124ab485d8ef9027e1b1436e82090c76080453f813d180108062ae82010e0605ac41788c507150826547813d186504fe29786bd251605ac931863b040204fc53f42018da2157426983430e05002685d800901ce45ac36286dd0402310c6428c0f190231ec20184210b4a190486a87e90bc50806100820906a23112104c2090e5a0d445484209955a04f45bc42019502304409e841b1819039e0bc838707520eac10d4009a17608241348335229a0e6c1db83b90436094493085a70722224444a8aad15222aa431d86d1099a1c1441787b10fe2203427684ef0abe0e3c203840101ce0804187800886a3133474a4269a1763e840eb8251071e42ec12883911eea291a128cbd1179a2f2c3968a6e84133e84104914d076e0ee492d821ba426016c0bc90d31e9e006405c84570aca1cca104c1d724b507e61df8171070d058e824816280ff130403f856b0172021c8c3418f877a198c389416d80b6484c8e9872507763ab48c882d106c203ac0b1c1490b4103fe2b5871680ff4254388401b80b6484c03f801b01fe07b48eb83ad07be05c41c282c5050e0064091c0eb0b2a15ac13440ff8db6368a00dd0e500b6397c909820900fe03fc6d1839500360e3c442401b80b642ec35e924d2426397c872928b00361aec2d1817102da0ef41ca819318ba063c0b185c31c4607e40914193899e2a1a091c38f14ae29d453688630c721fcc40291d881ff01fc8728ffe80ff439402d8e5f242601fc091819301fe08260f691d7075a47341ef8171070a1c4c2b58107058a18541438019004a081410880eb09ce1194043816d0df611fa0c9c6a70db61b8480c8b5114a62d2c09e8b5481ff01fc091911921ca016c72f92130d7a42ec945816b02e2006c0b686bb077a168c0c98a4f1486220452884cf031e058c52686391d2203fc128419380b61af49098e5f21ca4a2c00d816d077a1aec85d920f032647c207fc3fd089603fa0c9c17100b61af48729213031e058c1c88af9027a2bda0b1c05b02e203ac2de91e9011a058c2b5908d1c76068402580fe82c71c442ce866f2119048e02d812303da0eb41b483dc82471b0c80c81230db61b840cb8163130a22a44c5813d12ed058e0c9817102d61b8436d805b0d8640649098163151a2b3c5698ac90b4e18e4748825107fa112c07f83bd070a09cc168855f0e2e46643fb4197899e134c60341638dc21b6c361901902c5064e37086db00b61b0c80c92131e720e1c869838b06620ef41df870d003209cc07e80eb0b3a065c0b18a8d159e133c74641638722058c5fa412380b61b0c8728e5f24264a2c00d81231232016c36192131cbe4394945801b02da0ef48a586bb02e2063c8f482092495063e1f683f901fd058e5f8813d17d5048e001812280ff439402d8e5f242601fc59686bd0db64a2c00d818f1ef101fe872805b1cbe484c3618163251601fc00d818f875a05b68e7871280ff43943618163112601fa0b1c6db0dc2320c8b88aab18fa04f631c813e80ff016c9098e5f21ca1b0c03f801b21e2048e36186bb02e24394909805b253e21a407586c3024606442ce856b1c76403407f401b82e21ac4273801b07da0fdc07f8131877a47541c240ff81d611f40c980870b3a15ac05c40eb898612ec05c407f8d864a2c36d90f080b701fc84b805b155e03ac1898c6a81d701fc02d9097155e31ac03f8ab300b701fc02d909701d632bc07f851918ad03fe84b807f01d62af407f807f212e03ac0988abd0626063c8844131a12e016c03f80eb195e233c6588c25157a04c484b805b00fe03ac65788cf1962309455e80ff06260d42098cc7324da03fe1ca8b3e81d7425c07f813106261acc18386b901d601fc0b1813d171a05b456382ab0eca1b1c42886ef09a6206440b87c70fe2203477f821b1de104f603f909702621ae407f816301d61acc5c68313055621442d78ac7060e) (q (ReplayFast.packedGroup 6 0x143c00c807e81cf18ec7a2401980b607b42cd83f90b4212ec26184c101ce016c89c81ed075a00641ef86b30d6e3fb438982cb0cee1ffc2fa40e78afa05e4073819d0d5a36fa03fc0090a1e016c03f84c103ce168203fc00900fe063c273873706860e54238418f8012143c03f84d9031e139c0d682751f1a1b1c287830e89cf0024287807f09ce1ee4914427584ea0e5428d8b1c84eb0e54396827489cf136403f81ad863206b226dc39b12bd136603f87372532002403f87370a1e063c26c81d709b614541ca8b210e5a2c7226dc4db0a36301226dc5a70e5a2c44604821922ad1366004807f0e6e48a428787b8831f0c64909805b0e4a0eec8c881f905a2063a256c47f1f8e115479044718a362a621a1c51b16350c3e08d8f570a0109d628d8b2080ff01fc004850f00b60b3c36086fd0236079c13a8500859f075c2908391015d08261c78b0083af148428d8a7e838f148428d8c02815f146c5d1407fa4ea48a403f805b015e1db40f383f9068502be02d8fa108e2075a03fd275245200242878d42802b41ac838400980b6002400a852700b61b0437e81ed0b42166c239847707f213ec0ce86b909ba01fc1d681c6802b005405780090412046c28086f107fa20643ef917725310826004852700b5076e1398208825f05e42a44015815e0054914407f861e01fa00ac12f002a0024360805b1f42076c35c831b063a13f427d883d0812443c2398f250b3216841fc81910a9215f20edc12f0f72076a13ac4730b41076e02d80091f4204bc360801503b601fc0bc81710afa12ec2d0819109fa13dc2804209889618220edc05b1022485c0ed8208802b04bc02d80090d821bf413a81c70d7213f427d883d081211cc00a81910b41071e02d921303f20e140c7828105a21c4c35884fb107a10248f9418f838e063a03fc07f0322166a13ac009025e09d435c908484eb0efc1de805b2426000c0c7c0eb02db16642d0856b211905861f4842a827712fc26390f4825f02bc004805b0a4a48a2091c5a70c0502be0048313024e0cc472f92132296000c111878106d901fe28084730b31006e0f689948013006c918807f001202bc0918e7f10a604ae70186ea8247002403f80af1cfe006c8eb816b02f2006435991cd0a9a42ac26785370f92206c378401980b607b41d683df23ae05c41c282c5050e006489c8122815f113400d407f82561ab480c805b003604ac35686fd06320c4c35983070d72169c0f680090b7a04bc0b0807f095a02bc363895680ff07b4956807e825f169c1d683df0e260b6431b86f11032207c3938685027620340978c1109a63012097c4cf099a3112095c5a700b6006c0f680090256039c0c7812f02da0b3c25686c720be1b1c2d38a81111222345218a5911be136426d86ef05fe206440b83df0fbe1fc477f8795073609d42988706859f016c073812f059e4ab468181ed05fe24f41ef416d80b607b40b642cf8cfe07b41ca8d8484230e54588416d874e3e8a097c05b227207b41d6816d070a0f7c35382ef025e071e00c8286831f006c09580e700b607b4004818f246205840e392ad015d071e073923102c21e7c0e3872d072a2b9a0e3c39515d501fe1ca8b2b00fe2cba0b0c5a7038e2a045458889148629640b084ac841f07b472841c7872a170c586418f80b6006c89c81ed001207e41d6838507be09cc08382c5050e1bc4107820510321fc42af86370e2e15ac17e821082db016c89c81ed03f20eb41c283df05de1a34143859500323d720b1c369213904ae939801a815f2aa4556807f90f609a41cd86728037006c189929900fe006c18c8313060e00240b180af071e169c1c88a47147e133c09540af80361ae4057805a82c701fc00d831906260c1c35c800900b6058c057c52f015d058e2fe8a79099e0e542d38ad902571b344c0407f89e2006e273801b0c024a6200dc07f09ce00240b1801b02da016c30082cf252e13047ad86c70dde18b4267881902561ec42a68017216e49aa0b6c3910037139c0b182cf00360024273807f0c023d6c36386ef072a071c40c416389ce1804913407f89ce0024300816d2532058c30081f921ca484c2d3818f0c2a0e446e9807f00b518562d383911a1a291a0c7c16321ca063c2fed1b71481063e0fc90e52426016c1ca807fa42201fa0b6c4e70c0217f487284e7001218042d38615150205b4521416383f2016c90991d30dc60eec4338c75031e0d840f381628c2b139c300910080ff406431686a7031e01fa300c6c3203117f672d8b0a8b871cb458844e789ce0aa42e190ff1b720e3c1c892ad148d05b644581f90326237c52c86e302d9170e00484e70552170c94a801b072a4ab457845c395da2eb453582191e15139e154800902f243941c3839b09ce16be76e8ce089cf16bc273838f1b7516be94a84e790f63d6a203c36d06550d4626784cd176909a631d90ed1ef508261a8819c80130024134820886a31bf423b859c84130c6418986b30d5a0c1c35c805b09ce07b437e85af1e3e08242de903700b607b42d38351080e419c0cb878d0d4a1ebc3e684ef01fa06840cd847702d644cc2ca45bd82f24ae42a4420980b614bc8eb91cd0a9a05ac8338197041116be5878b51163e2ba42d385ae89cf0c4c91440af86321ae402d81790ece15242b48079248a02bc652426980b609a427383132531) (ReplayFast.packedGroup 6 0x1be4359814f065917de4bc87e3103e3f521d1c1b309120e8a2f4cd7d0cb2186219fc48903662a92121c7270b921e0c2188682818327745c8881f102e1fb43938eff0182106c1bb8a1b0d9e1a8450c85a50f0a090c50f8641067e25aa121c41b14360bfc2fb8691048618dc2f4842113fd1e165c888190d42286420d8a1b0fbe084c4bc46a186ee1bd435986af1f1e1e142ea40c19442030450c89dd1722205c77f86c70d421c141cd88190fe21f2c5f947858f0a26d23e5c5a30d6e16cc1c2924314391e16118908a8d4318dc85e8a1f173a18ec50e85b30ba903064ee8a210d8e2e4440b8eff103e1c9c5fc8a1f17f626741ca89b506d20304382833f8d0a0b7e1cd8a628537118c2a140c194421b1c5fc8a1f133a0e544da86a106d22e4440b87951dfe207c39388190f8e1e143ef885d0c6e18ec32386490c82287450d85b90f36186c13989291e4e0a1402482130b961a7c2d587cb0e0e217c1d389cb067a0cfc0d8880b05be1a24060829a90bf0da474947cb8896217c001839b0e0205a40b580ef0a7a009c2318a0a8d431a8418387ca97f727745fc8a1f14422e4440b8eff103e1c9c40c87df05e230146068bfa89ab205c77f881f0e4e1a0c26a8a790d09303631d87ee980b0a2436389dd10ba216410985cb227a168c50e827f14ba193431b89cb0d0613543828c018d0a06cc1cf8a7897f7026450e492b86d224aa5fcc2ff14421b1c5c888171dfe1a4431b87050736160e17f858297e717545cec231173708d45f3899c97232e6c4ce8b9d17220ddc37a86b30d5e3cc42ea89b5143208647304bf184322f3679389b4973b2e6c5ce8a1b17e2287c5e68e8714412f3617f8213133a2f345f94bf1973a286c1098b9b133a19047ea8a2106ee2fc450c8bf592f22f2c3ef839b1006457a5f9ca1917e308d45f3c39513692f661c483df036a164a5cec41b17212e6e1788b9d14322e6c1098b91179b217c001841b06ee286c1ed83e1073606dc5e58a1f0d2e1a4416b8592979725ac7e0897897370bc45cd4b9d85e208c45cdc2ad171a2e467ea8a20971b106c1bb88f31de609aa5c0c35f03ca0f625bfc3571efd2de61ab902a94f3033424487868fdf169c3f187ef14f2172a3a7c63b0e9e0f7c16c91b096e70be41ef4b699bc6180a396c04d0e592d662f08ea496270e1c356838900ee1bf431386351ea52ba6141827900b5140e0da807501ba3eb2099c1b10a0604ca2c3c6170b0d2b9e2d9861a95bf195c30d4ad789664aba3d1c7b10f452b0e2dc8a5c8e4705e43914ab98d661ac482a44d781c6135c2854ab78c5a1602559c4cd0a112aae21a8ec4954f147c45b4a9b86ea059a54cd0eb0dd92a1e183878c94f3157c10982730559299e32b873c94cb18bc17c869094c70b641ed4a5f94ba09fc80e4a5d8c5241da52cc62d1b1d262e048903a91f318c47c4414d838a053236fc62722d10d9e36f836711f126160d2813285ef0bdc17380b892af0eb41ef82f723ad24f636d871105ae204a29ac6e10ce21c4a1e9c95716ca0f4c1c7836f15c90f4e1e991dd127a2e745b285351d5e146c5bb4981a02a1a424bbc65d1f1514d629a84ab0a1e16445bb86cb0dd6207c39384c117363bd453186350dfa1a9c38888f78c6e1a0a29ac3d316ee23dc2ce85a10ace149c2958b8116da2e7426986cb0a6a42624abc37507a6477249ec6db11f314ac37b4317826e0c5c19648f787a6143c2d0453587a61ec43e3859d0a9a159c5c080170a6a0ff4201844b1f562e42454c56d0b39164e06e8fca87a722a41e98715036e1c4416b88f911ee164c0f8815b017212742cc45938b262d941c7839115ca298c495c22d1e4d164e45491cd07a722a447c88f70ad60f4c2c98b6503ea225a2c9c39303ce273a1e9c593173a2ddc2b38b8109a615ac2a688f911ee0f4c5b2892b10320e4c3e38391139e298c846853702d60ef413c838892572ddc483c6cb17ed0f4e2b3856b0ada22a447c88f707a5164e2b385930ad615b445488f911ee1bdc4838b6507a707d40f683d30172246638982d102620e2407c817e920f15ac47c88f70726273c846838f253e2b92467c1f51115231629384fc915307cc5b286a70dfa0e4431a8a62914f198484948a1939e0e4c5b2489791161c4c38a83dd11270f6c448c2cb2219222e1da83b3017122260fa83de910b149c73c48818ace167233ec67d0d1d21d62908523183520ae4158f7a90cf02146bb48638146029433c4853816602d433c484780e601e4240483d80ea01e42a448058ee237923ffc62b082648aa3dcc15502a609ba3cfd21b09ef0e3c27b45fda22e17f46374343804e05d48f741d383a60d0a3cec31121b51e0632d861a815f1484057477d881a137c27f476d80ea01dc1c5472d80f21cb2238c1c5070d05de0bb84708ecb15ec2a3474f87363c0a396c3eb004d04ce0718132832f065c7398c1282e705cc2a242c7858e17c2390c5d50d6e0caa18ac315062e009a30acab70a3a2a322fec555188d170e28e8517160116f677b8027022613f2298c09108fd14be08c833289ef13c45d8851d17b113c6290921e89cf079c2cf40f382e61522078c0f101e61aea26cc1e31c3d130e042819c88e313942a243f995e2157457743438d92317a187c6ed1faa487213ace0f09a906b635f90a2831f0ea480b407f810a0bdc15740198012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134c6504d7d87fa112c4c54d778ece04bc23891f89ad707142bd4d618c5209fc30f423988be409a094c23902520cc26aec6270c6a016a6abc0d5012514c631a85309aab18cc11889309aa70b5c8884d4385961a2c1824d3d813e19ec251861e9a5f189c3cd4d1d8006164a242c0df05963f2a229c1c1026d035e24283e508a5016602c80d7017109261f690dc800f001c12441d1815a09c2061c0c303a134462b5902c9a1b35a46ac85e11a6131be63782b0808f011c6024d0b871606f41c245798af21d9405c4d0388e215ea678c36d065d33a621c84311b9d339e295857299c30bfc1384cdf824e4782658c35b06224182652c07900ee3f8a63dc4cd0a2a13ba639c631081e211a637c00d003a31ba15ec0cd057931be17a82408ecb02ac053807900ea1d92635ceff2329317e039807503ca067262ed0110c39311605480a700ee01d461983c50711310e37c81530dea1acc4344c4180ee01d41dd907a98670c643b644f989f2105a1a6c6e5049e17d435b834c985701dc03a90d0984b1b749274c0f8c62399a4cac6310ba509ae1b1826a8a5f08b429744b5881e12d447c49859cd645da4c0c29f05920e2c0de80b8927f120c23f83fd089641e23adc75904fa48323acc02702fa47ba2b2c4570aca150a3a8c63321951076319841508391cee2b2859c83f733940fd8d5e8e63128c7cb44439fba1d02032c439087e01921ebc4590c31092e35e86c103e614b2032c0651ab107ee21c8d58818f031c0628d3c83bf05e4702414585ee24fa0a0c3251d0904ce0f6859a81b309fc32640c18182288a032cd51009a3012014c02900ca036460286c10d7e105c1f58d4704ce055c12f81451ab2356c6a08d211a62343c038848d056e0f5a06cc02903be143c6a3826702ae097c13281451aa235046908d311a5a343c219843d056e07ec4c28d591abe1d6406c8f9b0b36092c2ee9006805333946a38029006711046a8402983be00a41fe84430e62050478d902900661cbc21d87511a1604cc6ab473188ea0ff421d90290066347467987310e761d6a221c443130210ec6a949818df630140238f2308fd00ce0318443087602ec6a98d4d08ea33ca014c6bf0d8200a4016803300723364665881508ea336c21b8cde8f0b16946d447818d7e1af43618b43020228a2104c209174513de0f98994897f1aa437d878083bf26045f9850f0d5a0e1c25f81df037e166a25fc50f17e61ab41c38003181e0e143b684f70df61e142cd85990b2612fc7f786908f0b1aa437d86ab184a02e48248785094212a40bf86190d2600848cd4c258df60bb441c4c0f8d5a1db435381e702f205c42cd85a1097e4124098857c9813148460449818a1e2fcc6078c1100062602608c6ad0ed9303e0ef81c50b35260627b86fb181e404c34786fb1301303e5f984f70a1e1bec2cd8599097e02e43af82d70d212fce35e86c117f913de28784f7098e2fca606c6c30d7a1b0490d86bf0c2a08643e7c7cf1851302e2908c0a89ef1b0c35e86c1243613dc0f789949817148c60b4c058d7e1b0440a4bfb871e2d2a5b3c38f16cd2fe6331869097eb22443474bf383e216821aac6e506a9173e2e7895e97e318a42dc861a97cf39a471483391d252f362d6863921dd06e60dc81b50ac5224e1d692ab1026224c7af4bcb86ee4162449c89323b92f0616c87ee973b0eb41ed4b9b8c6e0dca5c8c66506e52b9e11886330ba92a9620784fa912312a44484a9988be1cca238c1bf08e1298e365854f1e810a9626686d11f9a155428882a49443149c2804a1ba2f214847354a0b809613ea4e5cf3b099a3d52445c63b0c0903e615e855e812b18a413f8389070a1adc07c80950c3d1dce254877290bf130423d459380ee0b442c9485d813e19dc254871490b31264216418791161c520c1c1831a22062c6734183830e060c67446798cf23f9433d480b95321a223b9c2d70cf117de1e38f4c881b0134013840d0bed0b86037806d1bdd0af60fe828b05c1001615e800489171254245858886831894573405580a601541a040058ee600123e5c45f0a911e762b385448c8f191c2ac87028f0b159460585428d43063c8388fef07b5196616c86888bef013412043ef86de0fba2bbc5191781143618a8027021a0cb21a7c35b0dc60c445bf83b1069e136e09c83dc87df18ac11a8df30aee175419783ef0096043401344d58d861e721d0c64117e90b36341915d0b9103064ee80c10bee19641d08a2109aa0b3450f44d586ee0bfc26a9254859b0ddc50d864109b60b64178899d0c62189c50c8a1d0d420b3226dc37707c2135637c815904e10e8632c8a1b13ba03042fb850d143e190442e885909b60d7478187cb1d0e272c1d0839f09a9136e28684db143d1436317862b0c46267450c8a1d0f961a842864659818217dc4ee841b1442196431782ff0c56188c4ce8a19143a1f2c135824f13963c9c8a189b48cb3277406085f70cb10b7e16f895e8d431f7c5f8913c8cb319641b489b5072a18d44ce4659943e106c51084db8d8e3f5440b8eff0cb22674178862907b6136c50e4659872a2f322fbc9dd04261a8450c85f71436106c51086c71e1a169c3138a1c8bef1e1450f862f133a1f2c2fb8a210cb22f9a3e5c36917cd1e162d286cf0c8225e45e587df07363c344018a210d0a0ddc53146a18c662e6a32cc1630dea) (ReplayFast.packedGroup 6 0x2c2c28f917b103e1c9c57281cd1376396c1e7877f128500b63798b5103622cd41a98af90f122c2c28f917b10321ec46bc84ed09a220843ec881f0f4a12cc224858f005a07340824ae583622cd41a98af90de62d443c48b0b0a3e45ec41087d90b1e12ac1c89189149d191616d86450d09236e31b91ba8f131e2458d48d790421f6441b47898de62d4436581b1166a14643c489bb0de62d4437588210fb2207c39381b1166a0d4c57c88931dea163c52781c90236411a449c1b109662cd23c4c3530f111f5e16c877f89561a22379c1b106a61e2c35e850a8db315548d7450b9e0e016a202c77f16350d4e2858b4f080a2d4c1a98b5103622cd458d85550da21e5a1a9cb1b080a2d4c0d88b350aaa142c1a98b4e880b10145a888d711b60de444945938d721ac48e6853f1e6914961ae8e28880b10142858b4f03622cd458d86cb0f2e15342928710880b2c6c36581b1166a14642858b4f0c6e12cc20245258d4e14921c1c635070632ec8f1450b8362396c36c8b7316362cd446b850b0a9a15545a985630e2e07dc0da85931b71142e0d88e5b0db236445b981c916361dfc59a858b0fae206c4b9850a8db32c6c3bf81b11cb62cd41d383ad15ca2d4c36c85550de523462b7902c8a170de45a844d7a2da234201cc4cd0d96147c3778aa71032205c41087b10f761f6463d8f3b0a16135c2c48039034a0414065874d201525fe0d88da71cb51dfe0d8851716690d4e0d88b3509660de41a9883524a6454c5a3435383622cd428b83528de729946dc86370956470a125ce5b03632c6c0d8877f16a214ac37941b18efe2d440d8824b169e1b6c36e8b53013e2d1c803864108423b7a3e0c7c11a1125c64bf9090927b149c84248ef8dc6362418c83bb03751dfe58d86cb0a4a1b0435f8b0b167e1454377875790321ec468445258dfa1494318863500322cfa343d0ed0dd9196626791370a6e03f43ab462b849e23ba256c6351dea293a180c7051e861a1a0d8cb1b0602092c5a781b116a618ac32c8af90efe12b4287852b16a220ac123855d05ba2ca452786350cea1e2a256c65909591c1e29584e88cb306c45a986d1060207cc2cd850f0a562d44375881f0e4e0dd41258659169d18ae180824b169e0d9c5a8893d103e1c9c3158af903e60d7c32cc65907c118ae1b38b51127a205c77f81b116a61b44180824b078e18ac2ae8b290f1635bc94c462b96a61c1c1b1862a927b06c45a986d117ed18ae5a98b4f073638b48de8b46895b12b42cd452593760e6437e8635149d06c646b88db03622d44409893d0a4a0efc07545258c5606c45a88b1b1d2e18dc2928b0b12e216740d88b51127a2fd440949718d7a380c5a386d50842402459f85a50806398c4b885c897eb235c46d88cf128a1e2a0d8c1b1060312ac2ce81e7060106c60d88c7515c906c631581b10c6e2fd26d7cd55149d2fd6366824b169e143c202cdaf0dd506c6366824b169e18ac28788d511b245f458d8b4722f6207c40b87a50e4e1eec2938b0b08423bb426684470a12080c20281b10d061a2415d8643018a3e52315c59b0c5607cc57c4977893a354a315c59b078e12b60f3878a860307cc3c5424b86023a7c0f3878b060212b47328e9f04961bf2256c62b0c5e2cfc25689bb12ee143c0044977860218bc25689bb0b3607b494c47c19c2e172233ecf0f0a8512b63178e0a86031304316868f095a2d442a686370cfa143c3e0862d11ae236c2b68301114d1f060058b528cfb236c46b862d17e912b6316854d11ae236c58d8e5f0b22149458584ad12ee1a3c5a986370cfa1ebc6848f3d167e0ff46d8467d8da23efa256cb1b1cbe149458584cd0b22143c2a68b470daa10847c087bd0f821ec43f684ad0162342459f44ad968e164431688d711b618dc7318b3f0cfa1a5c2b3856d114e034c2564e638b4a178a33ec0b1095219f272fc62d11ae236c2608bf597ea168272dca4f0732016c4dd4e4d8c660bc42754e43820213d2663ccc7197a192c6614cc78c76190465c40bb9982332431c8cc6805701ac02880bb00551c6624e90388c4302e42b7866b0a8e150c35886b50e320e0431042018c7608048bb42d18c3e1864168867a9313262434142cd8c820b325facbf50d2d13e602584f89c770b4c12941ff837a0f12002c1ff00091bde19586b30ded38ce1098e849c5f0eb4714c8912399388e0f78e0c94ff147428b8a7e9c3f08e435a87ca9c1f3f0c7f14e0d85fa0f822bec1c50e1e067425481790af9380e370856b0cde1c42448c3dd07b622443894a7187320e4c5384dfb87ea109a6f9c021004a303c20b4def809640326f2c63b0abd141e32b83728847124c28384229bc71b8438a4043833a010c0cd4cf186de048427e86b909be13846784ddd8c523e826ead08304763602077c0ef02fd374e07781b502fd373e1fa842a9b870da44944bdb97b60e3c59d4ca78bfa329a161c627058536fe3538f068b83170411c47918c5209fc15843278fbe1e4419385ca9b7708fc8634bf98cae1c4a176c2ed17f1195632a8ac29b7318bc17c86969b6f196c807435b862a0cc2197cb7900922dfa08ec31106b604741974dad874e424201fc049007e059216ac6350565017603c805d05aa38ca6d2c34b04ba0f6a6d1c1bf2549364617c83da859b16941664d8f8c721a0a6c2c3191aed360631985d89943)) (q (ReplayFast.packedGroup 6 0xc8714f53800643d23afc0030ebd124e001849285f7000c17d4f51800642327a7c00320813d160018ffa9e87000c8094f3d80064052794c0031ff93c860018f509e23000c78840b9800602e2013c003004d3bde0018ef68fd31fc43f44f058d7a142a780c1791b113bee73d8a5c9df30dbc4944ef58ace42ba0b6c00302d93b9678388290031140e32b85671cce184c80186b10b1a0e043ce419f8006024482389431316140c0cf4ee184e60b648b145258dc6149276ec119208d3b6636183111bf53b26048898b033e112c8cb452580060ec42924e1d8c6a02441584bc18e4e2f043424e01800634448248e1c9123000c3718890928b000c370917d1c061c5431b82d71c022512467c003112e0bf44674ec78d7e20a2761c0030f9605f4857845f0c460e04707861d20261314041c08308fd3b0613f901d1ac11c8e391812e9d433a841c087ca9d5b12a42bd4ea18c4e117c11c861d0b723f7a74ed0af0d6a3a02746c1790f953a2e07e90c69d03117c11c83810a8d0a6e00184d50536009a309c5670d6a1abc2a186131ccd39fe35d8e7b80063f0a73cc0030ace44ec59f8e669ce704342034e6b8cca2b0a733c5670e21101e00184069cc7000c111836d0b7e139216dc2db0c31397e0428b0a956f473435386b10a862adc37e4e5b86ea0f62724c5670b35042e0ba810a9c8f19948be4e43881213ea232c5ad08c91c8611d86330e4138de1b58e2f83e60f72714c6312181389631390c09c471c9c53c86829c2f07941f04e0b8a9a04ca704c36b1252053c8ee4a638a32298a6f0c127210e1ae427f4dd38aa21962198cdd306611f0620185a50f8137661898ad69ba71ae427e4dcf845a421a6d8c6c90c721a1a16ac09105a9368e6d187b49b5f084c8634da38b4a44ba394c72918f53686255880a9af318bc8604d758b4a48fa6b9c5a50b91130e0f484c28097012c9284d6f8c5242c485f4d439c8a39ec52540fb89ba03ea697d1b5093d33a64d2839714a132ee1d691eb1c5d2fde36586cd14b60e644e34aab86ea388a0d7c1af1bc22aac769463d86d63d920d7c1af19d23762257c63d095e1a0a2ebc6af0bad2fd61dd8bf8979b292428f8a4288733a9475584391b8d239603a88e495cb47dc5728b2296fb1b045fe8d6296e714b45accbfd1d5d24c6318893096a73b2476c84311dc9032e06680ca96a301d478284e501dd032e0658e468eab1b2c3aa4b4f9dee13fa5a3c4d31749139635d84d589ca138c01343f787ee135259fc7150b3603742cc4b358dda20643f8868705161812594c6c917992c6e6b084a314b923862d988e0961709fc80244b980ee12e257cc0a1016a1322572ce4916752b7e8378c9295af0eb41c24aa59df63c046ce4a7fa2f6416c90049779d9a3a042ff8ec08c2b18540ccc52112ed042e0858198949f3adc5ac8e689447159c8be49bb8a26319a4bfc397133125de53f8a828177331c05d48cf87b6233c1f04891a2e60ec41ab889092831304496c69708fe034c040434184fe0d02040c47f010211ea48cc0910c6a24b2222c5131e7a1e8c22248e18462360246cc45f1a5d235e55286b511f1209628b84d30a9e209246ac403229d224e28f913690bf1274264479b8cca1e6a3fdca230a3e27ea3c4c2f50bb63b8c23a82b28443088411780268eff130434b47758b1e3dc4721445381ee114a3b9c4d30aba14223aac6cd0d8e2df23a6c38f00591d1e1fe84fe8e8717f46454733821e047c01340dd81ba25da285c8290a151c662898da08de71b44745465d875a47aa061c1a5018517a631185e88033171400c40098b8a0022202c4051f15072e35481ca8ca7037c38c464581be350a297c36f0a5d190e38787728bc718b442f45878946161a2c6c62315bd074e37481d2832306446e945538c4a4092170c06b05c112c61de8918895b02fc7d844938a4e3822202d1a70cb9074e36381d2879f15c44a043539e4640a423f41d183a209ba16dc5411b45081e0248206849707741ec40078eaa1dec0038774839f06f487141cd8a823c820e5c6af0d6e373a0d8d0b70e6500b60168b0b04962cfc20286f309ae2d42016c02d169e1b044bf402d839e0b6c0d881cd005906c60d88b3506a62be40e584ad09250b6e3798b5103622cd43c48b0b0a3e12c425685890aa62c6a123c3cf1ae9073e3798b5103622cd43c48b0b0a3e0d4c57c84b7039e12b42c741cd83620d4c57c82db0496396c3798b5103622cd43c48b0b0a3e1bc4123881909560732125c6bf2152092a256c6f316a206c459a87891616147c6b9402d91aa23643a387fb0059124e3798b5103622cd43c48b0b0a3e20da0e6cb3f0de62d440d88b350f122c2c28f835321aa38943c5402d912600b45a386f316a206c459a878916160d4c57c81cd167e124c40f87271dea36ba249c6f316a206c459a878911c22c2a0e6c51f22de2b5c40c8f7b0ca504162c686f0805b0d4c57c81b1166a04140e681cb0926073c016449383622cd41a98af90de62d443c48b0b0a3e45ec40f87270c8907360d88b3506a62be43798b510f122c2c28f8105039a26ec8bd88210fb2207c39387ed0d9212c432184ad1dea162452784930122178c34f8e36820b1bcc5a881b1166a1e24585851f11ae45ea016c8d511b21d0c3a68105005911262668e36820b0ff43798b5103622cd41a98af90f12) (ReplayFast.packedGroup 6 0x3c9c4948f8f17ee084c07e86eb10321ec447790730fc923be5428a0118f60e6454a47e58f62278c3f2839922da2a223f2cabd073228922ddc5bb231a3da416745bba31a0dbc3618c2b06263da40e08f2712520aa48308025002616ec10980fd0fea277c89e90730fca1a6c36286cb0d8e1b343db84e513d213bc4778b6a94ef23ac44b4a7193860e6452b49dd94e22772502ca6d07322762475c5a711d5278e4fa8c7b140923ae2668a871845225e535839913ad1fd63fa8a770732278a3fac3910726268a337c63501121fd226ac2d91b41118668590a0867b3f544b8881e867719bc44b430b89aa11847a2854280a7032489e917720c600ec47583ff067a0cec185830d00a63ea2604c51b181140361898def8d8640346f78233218d0b7e31d8803105e0b7c3424f53877e0ef47a94ffb877e11c46f14b47968e2e8a11fc36f062a08fa4cfc3ad1d2d239e4cf90c511cd34561fe8ec8950b2a141cc89f0834744dc68a81a322553a2e5dc8c7b17512a967458c7a880f18ec552423f8a1a00842034127824e378427f823f1ff539ce4c1906312d9233e3708e03119d07061b78e73125103b61b781f31c6e03b40e08a9a9cf31b8473c5017875a378a5e6cbcd073226bc28f89b4a02b2b8428f8adaa0270e5c5034fad85e23cc2500c9f118f62802709c63b2381363670983971b193e367d68bbe95bf2c5c1c78bb890a3214456f48419f1a21022a5c17b0a9540460bd900f0a8e1ae4238500f82f615225bad0b70a8d29f63648b7493d329f44f44a7594ea26841c889e094eb0e4c53a500b85fe02b6138826f015a0b4c1ed5009838a0f72803c395005940160048eb8a0070e440cc4a7d8726400a4f4c9e9073229f2801c391135107fe1898f27200607fc79c500386263c9c83583849cbb0e5c72e4fff873228fa7fec39513252dd636586cd16e93fee1158ef69ff318d481947358dc20eb48eb8ab7239a1c4c0df87349fef08d492b4a6995d60e545344fe38b623f8a7fac23512613f7600b8b2a9b5b33a46d68fdc802b02cc1d580149fe70e5c4c94bff8a3614845ff4fefa4b22d827f6c14f02aa0f723c4c2310c661e22444c0a50609102e205899485ef0bdc44444d989b206821a2c271068a09b21e0c3c10cc646427f1c40f132936b618f839519d126e67f18a4d11ce0e641ae8dad13713f961788fba9fc729341cc805b13713f761cc89bc9fb308dc112802690c70c44090927690bf218c42f4a6f94de0e644ed4fd78a4227ba6c8ca651b7203746c84de7898a12f405c4dcf8dc60f0c6e749df854a277a4cfc38f11cd254631b9190854b0e4c1c8899e825b23d4152895101fa04b46f34fd3871e2d322a5c4d50a953f461c78b1894eb0e6453a47eb874e1faa56fcadf18d104e609c834a9f97149c0f985a09f8f02849244fc384fa0ab27e0c3b7077202e27dfc6fb0d2d250631689409f6b137c77b873308221402505ca0b09f93ec636385511e8129ce85b854293bf277c1cc8a729f5f45cc254837283770c641d381bb1c0900e62aa803892a7254c5864fad871e2c727d5c1f11aa53e8e0f98f9f874e0f727cdcf8d13bd3e661c7884c9f2b12a40a240038226000a7c8c3a706ba38b21b0c6e307760d8447748419082277a7c6c393072e2bd208ec2330239286650c839716613e2626082d50a62423c4a14f83872a486a706c1f51c193e06313903299e307b43638cf10b420e6c2558fcf05b2202a7bac2bd0d05385e1ba8e1687471a0c15c80cd07453d861ba81329e630dd48a84f2186ea124a3bfc62d0efd3c760f98e5a9c1713042d049718c762f02099c1ed227225c40994cf19c163702333c6670cd202e216dc6570c462fe480186b30d5e0b6c1c3430386063d823ccc52719e10e963cc83a4903b0eb440e4e9790ba1c4a731c4d30f090d86731836085cb0b9417980b89c1305c417b41d983d2076478e84b902f20e226ecc56d0cee1c5a6e7c56d0e2905b68f080b91ea23fd40b64b9d8236079c29381a10b4211d428047d78fae250a59fc6c11dc918861898dce8b031b6c59f8e9681ff0c0c07f41ef875a47ac17f83df03ea078445387130d4e406207fcf21114e03fa01fce09007d05a62c985810a8500fe1d691eb062622446ec816906d63cc424f8b9d23ba24a414e803f040a0b140ee81ef021a0644013828708c618827b8d1eb1ecf0bf47b347358e6a05fc18e91ce9edf0dd48484ab78ace2ada5a7c05b1b35000e0018b4e8973000c25c48e5800623925a8c00316a1225e001889689cb000c27244d58006135265dc00319752cfe0018b3e840f000c103422180060882399c0030e651886001862081bb000c06e41cf8006073a4b8c00312e10e0e00183829d37000c74d4e0f8006383a678c00319e10d6e001835a9bab000c6ea4df3800637ca084c003021136de0018db69edb000c7d7424980060922396c0030e59121600184849aa7000c6a94981800626020a2c00302891d6e001875a8eb3000c3ac4f6b8006420a2bcc0030af13d9e0018ff8830f000c0c3440d800610327afc00324190bde00182f687df000c1f746a180061a82286c0030a19229e00188a697b3000c5ec434380060d0a26cc00309b1063e001818e8b7b000c2de431580060c52075c00301d504ee001813a86db000c1b64f5d8006478a7abc00323dd303e0018c0e9eab))) (q (q (ReplayFast.packedGroup 6 0x3ae42578055009e3e6408d85a8895f015429386cd0dda20643ef8817130a0a641fe830709f6140430884df023611be6cd841582361db41adc7990e6501565a78055009e0d6c1f78b3116821b341d243ef871e013a1adc6cd071e0d6c4398d93074b12cc123c24710150d6e366907304261bb440c898507fa169c3f881da80ab01546bd8d9a82533a6c34941278a36148c625409b871e0e4c6c98519136101565ce8ada809f0154714804e80a702740548304809f013c0938d9a809f049c02a804f1aaa1b34376881f0fda04a4543839713ca11944f0404f809e0154029809a862b31ec1fe80fd074a3602029d13f00a5026e02a81270f12366a02ac35b17720c545d481270d9a145437588190f6231ec07e80550136277a1adc5a7062a015409386cd0dda3c3440c821306b618041f78aa514090fbe36685a71e1a2ebc5358b350c7236521add18d00a90d461a88b46862b015402781270a4e048427e85010d9a0ff426f81211f0a243c2088fb513be089c1ad405580aa049c36686ed10321f7c7cd85a7062a0fbc8bc8aec87df1b344cb86ec862b1ec43668a5715de31ec5764055824e015214cc5a70b920a643c640559ff2366a029c3ef046a1adc6eb404f9dde014c09386cd0dd6206440f881710421ec43e387ed0f76015418a8415140a1b0c44b89dd18f630ac1898719009e03f44f48a75218e36ec37085b104563ce4272816b1fb629ba20ad18d00a50e9635b90c8862b048408a87c7140a04544ee8c2b0626431c79c816b1fb629bc0be877d1e2104568ad823b022a43243be8415062901563668eef0dd620643ef83a5095e049c40b805300aa1b340298eef074a1bac40c87df095e207c3f6846f17b211942dd8b6a895f2ee48bc8ba288df35e402943a580a6049c0908eef08de0e944ef446f8242026a1d2c5a71b5e2c0a04dc36f22b1015653b89de80a7049c23780530d9a3bbc375881f0fda01544d681290732355452040558d9a3bbc37588170f2a0c2402a8eef0dd620843ec881f0e4e0e5c4b189d9109e298c4f24053824e11bc777893d0d9a1bac41087d9102e1e5440f87270fda20643f887df15e62bbc45988af15ea2bec259879708ca12bc40586830b1e384c2ab80c90c7e026c1d28052927b1b3437588170f2a0c2402a86eb10421f6440f87271b360e5c4b18395108218d44ec884f13ca2f042598797095e18fc405858f0aae3e72237ce710d9a3bbc375881915b611bc49e8af514362bb256dcd7b169d24f649e8d8688df1ec47cd85a714ae11bc5794a5786120e5c4068db3107d265e40c893d8fbe0c9489e48ef872e275a3ccc31b04fa0e2c68580ee8d47009417a82210c5e3f0a2f3d1270f3116a60f39046824f425c09344f184261f5a273c11b0a4e078e2078500824f1b3437688190f8e1f7c09381e703c6139c27880af208e3be480244f18d9a1bb440c87f10f621f7c07e81191d1631ec2d39177227a23bc52b44e7824e1b3437688190fbe1f1c0f187f1175202bc56d41e383ce24f408d852722c2132c0d0819b0a0205ac1fe9177178e14dc2a6847509cd049e09384f10d9a1bac40c87b10f8e16a42f38ba7176e13347388f3b18f60ff407e805b208e3b244a1898b03c62f1422b84c88bcf16a4366812709e21bac41087d9102e1e5440f87270302367c3188e710bce02446fb86a3099a01544828bbf095e12cc34186890c7e163c06489969b3f06045d188ff11fa39c45318bae8bcf3fdc5a745a98d9a049c2f386cd09e21bac40c87f10fbe16a45e945e789e2016c37588190fe2179c048863517522ee42668df688df2bb44ba8aee824f3bbc08d846f1b3e1df42078127219e24646ed4d9f9b3e2f4a237c11b08de1df42078127219e24645a74a63895e12cc3cb86830d12163c2ab863f1f4d11be36686eb10421f6408d8d9f1772016c6bd8be109661e5c2c78a630a9a07245e381a1219e11bc3074d9f8d9a046c8398f8504260ff48738de1219e137c48c9004938b27145ad49c78726271a6cac5bb1755364e1c98d9299bf1bb440c87f10b4e3e144778f0c94e30e3c58249978b1e3d040d48fa4928b159c4a24113824a044c7b547d78fae0b524c9c99314e124ae57b8d9f15b10cfe4cb892b15b109a631d826910f6472419f868298470ff486a4c0f8966363a5fbc09f1d612a963d88aa4809f1334366804e95b7179c00c49c5872627124cbc38f1b29179e83985a711de261219bc38f15b5080e1c98391132d013e2d6804f0842179c19b820297b3205c40c8baf11d62f825b5c81710322eac5ee88eb1775264e1c9839113252bde1c78a95872626aa544c5ad1b512a1e1cb89d894af29b41ca8aee8ee72ca47708db082532bbc57b846515f5045608a8a571b021adc09441c186260702181c62d060516d6368877280230074008440b8816303a093ccdf024d114e2608bce881716d42054347868e114a542d1eb17b1260603989808d4330ac35044b1816612c2008c0111be51d668f5875894af456c6ea475ba3d61d6a500d1eb1ebd119636a846492570e5452b48ef87fa084c0ed45a98b4e45dc89e83fd042600240edce1d03b6262a1ffc3ff0b521722203cb4515c62d042038af4889b16ec7c8844c8fcb3f5c28f851913d51136226850f0b7618f41b486e917fa3cc407682631e4d11362dd844d0b7618f41b483131256) (ReplayFast.packedGroup 6 0x3c9c1b586e904c645445b940ed86d63c9c1b5803f0dd203b40f98b7281db00fc1b586e902de3abc5fe8f9f01d905be1168223046600fc1b586e90a5a454471b82a702be3cdc194810d02de08ac86084730b3a190c105416f86d61ba42968e3702be04348a882eb1c1a1134361834f075a1b9c04f83eb035e1bf423482df12ee10d40b7434f86d61ba42968e37069e0ebc04f84491eda082a224cfc508fa143422a80b8853b0a7491a44078b5a18e47f843eb87ea3c946fd434786221b0c76c83f51e4908ae39683eb0456105a0afc32d068e057a183c26f1c760f6a16fcddf1b6a17fc6f441ab8ee236620b7cedf1d9e17fc74140598c76262201fc1ab007e0dac8a88e37089201641838e2907360b6423782df0a26316463391790c7605ba183c36b00b211246328c3b199224a426685130da203f427787b50fc60c1a02cc36b22a238dc16481f3069e0ed4076826306561acc61588cf00b215ac2cf903f0e2100fe0d5803f089e143c2248e3706d645442298ff505bf0e6c16c846f073624a407e82df1d2a13bc62c8cb70f5e18ec63542df8d36133462c8c670806101c16f446f980e30fc31d86d1100d114e1b580bb013e3ada227c50f08920dac6328c3b1252133407e84ef0f6a1f8c01f8cc90da20c1e1838e2919650c1e201844f21ee0c1c3d3444986d645441b3852b0dee098c07641ab86d606ac224803f17fa114c60f8c51099a3a547fa8c9088a711bc2968bfd09663aa442f8eb10c763fd461f8c6708a632da237cca31472319461d845319661c841cc8ad288a71334949444f8b4e2352224c36b0a5a2ff401f8448835706ac1b586f88357106c01f836b1ee60c4c793814f02a63fb41f081ab0702027c1058f231f4211a421c444981762fda222cc370a26318a1d2c3a50a3a144c62743a59076306a19fc14b225908ee11d8c4f183632543e08c8c849332746308c3511ea331211dc4b30d12200c40087b11dfe08ec4ba8fcd007e30e211dcc0322de315a0f3ca3507322b3a0edc6dd01d106162108444823f3a6c77141158b0a1bb2027c115009e22840278115030a2d9408f82491d790616027811516ee013c08a8b870a321b2c375811f00b618d4048862108922db208fc04f21d204560f38185022a047c0278993138a076c4e386cb089d076e8ef81db04762d720f3c1851fee047a0c2c11f009e1d4419f4115823e061402784e70229076e5ad851516b9047e08f8185009e076c5b08393072227341248a6083b7047c3618185009e076c783899283b7092400c411f809e3fbc495833f19be477c1c791fe821f31cc25a88f9021e047c7b54185830a013c8c6805b132506160ed846f009e2d3c0f38631030a0e3c8ff83a4830b06145ae43a588a62bdc1c78e710749061656c8b5b072e13340c289c288df013c0ed840f022a2d3c08d898b12861df4867849683b7076c027852303cd076e02786f110321fc43ef8fef169e169c8bb913d07fa084c0ed892a88a7079c80a851f071e2d6a0f3cb5f071e2b8208ac993022a24aa027c1e7009e1fd493a81e7009e4a620f3d18d03cd113e28a823b9f0e08ea203c7df0f62172434f84f283cf013c3c5852f03ce013c3a641e7809e1b345de840717ae079c82380fd02361bb43948bac880f013c36685190dd618d40488449175a013c2038bef0d9a1bac41087d90236411c0e48836880f18bc0278bbd080e079c86580910982114c8238e0b0a620fac27c44078c5e013c3668bd70a321bac0488d7b08922eb2198d137002e03f468a431587fa13c2152caf1072e276a0f1c62f00ee01cc63782ae824f09cc16c84ea80ab133c6d4404f809e0154152850f024e078c8c68ff7080d049e0278055054a049c8c68315080d09260f38edc824f049c28786cd024214041fe8f85089e143c27e84e10d721ac428086c30662089c124851b1275049e28786e9024e2ff40f1c12103c5049e09390030d9a049c60585a71e1a084c7c283fd0dda20643f881db07261f92093c50f0d9a0484093440787260e4473a8202822b048408a42a5854a38a402a42a588de0c542038055054a013a18ad27500a908ee11d8314854b0a9436686ed102e20641c88393040623ac4cc4315862a3cea237d18d00a90afe8318123208a0afc91b444f8bce0a92203cf6900a9091e290824687df148c2274055a12e01521d2c63107de1dcc6aa83a516650fbe59b8b1d161a13340c2409b8d7e42a46cd4055809e015404d838f07de2c5c28a8b0687df1b3437688190fe2169c7c28f0d20c60ff401d8213048e145423781db23f9091e28d8b0081370154027809b071e12ba04dc3ef00aa026c12386cd0dda207c39388190f62401458388cd03ce149c5a08407208e1dcc07e8b3d226e2514592452785ea3e22123c055009e091c1f784af909a1b3437688190fe2169c4c2907320c600ec237c6cd0dda20643d88817072620fc422846f1361091e02a86cd009e1bb440c87b1013612bc1f78b4116622c5c58382471e76394c80244af813601541f78b17160e2cc4266805b0c5e0612237c4cd080231ec91d878c81371b34376881920e6084c4c283fd0fe2169c0ed900480ab013c02a809b173a3e64027805501362e7428786cd0dda20643ef88171f0a0a641fe830709f6140430884df08dd026e04d850f0d9a046c093c50107fa3e140934055895e)) (q (ReplayFast.packedGroup 6 0xe5c4d441fd83fa46e228cc0ed1b5914361cb8a3a89fb0bf4175865d017113e600e86a2800f0ce400341e78b7e079a27bc4df1c8513d635c8b5087a318bc700433b87a23dc20ecc4a903b10bde370833a813b027417b44f381da26e226cd1e109b10a6e8aa829a89e33b0c275cea11d39139635e8b7c896b1b4436c40078582001a1c1c075070512be7808d84892f034c4c0448b87da0e541cb899a86df0dbc1ca911286df0dbc4d4447d87d2350a125c375049507de17b80b8812b09fc04a81f688e729245228b71148d11be28a87e088d318a404c879110ce01cc0458453031e2c6c35b8e7b02ea42fa150d033074e0a8432644639d1e18dc3f744558d82428a229c27f1d820e2452f84a31c11113e314827f14ba342c33380e887d33f5440c83e922da0eca1b8c6e906e101562d28054889b3cb425c444981da2d3a222c6e90f3d110e1dd91911d463a5a21ec0ed107d044e35a811309fd10961ae83a720b10d561d3864d1c0a041c6978354882709cc594436d83da0eb47b891a4815f0db405743fb89663ec21faca8b002e2aa21f9cfdd16190fb6523839913650fae1cb8ffc87d314841d942db875a0b6a01fc1e1007d0ed6586913716550e961d289b48767397476543af8a422c321d2c399072e29221b8cf830c290dbe1cb8a5486db0e3c123436b88be35821b4c56d01710d86221901e82ff117c16182d102fe1274040435981da366a1a7c521002d0d260428e30868f3dac272433f893a126c38b42a185423f3a199c45901710cb6336866b01710cae311912086530ecc29a4317862e27ac26989ec862f133c26689fc8627159c440815b0b31042605980b5076a3762076c10906ca04241b891a301d906162598184855303ac23f410986260aa4084430b810e1202084d18d021104a631686572042379c094430788261762124d0310e2d08d66038421186104260848015049104268c6810882e715c40b94109821232c40848235002a0ad402742df9bce11ea167cdb70c35074e00f8417108d07061858ca4823b009c2318e0e821b13042964109860e3d9400a82cf05be1cdc16f8311060e0054361811d185624a40e0810d062e074c372824f1c5a04241fa839b0bf218dc7c989e883bb12a416841d385be04741838f27002a24a408683170426074c0ee86ea862f3c9c61583110d860d82185c6b510790b7e00a82de860f00541ac82df9c4a013a153c5670c263bd474090008017122c2ac800a849309241c882a6857b0af434241dd9032277c0ee8a74854f279c1cc8a7a81db0dbc0764253816e094a126c6fd0b2211a42a14249934e0e4c53d423ba216216434742338a2627e2076c0ed06261da2101c17909c6118c2a441ff816e240a0edc307185e30b20e3c6b10d5e0fea0bfc0a3014a19ea0b3c2cb060903b600a86c3046630ac189918d1eca070401180ed02ce0fa41f982030c0220a402781ff014602cc049817f08fa150c2c882df10b2076c75781c71d6e08ec4dd863b0a263192101c015231a03b461581c10406059a116cc0b0f9d080e18986c307ea0a9c05981ff017a17ac885416781da30ac0e08023062600541018601045a05fc09b84e30a861594124816701720b7c05e86f904990c1e61e8d6d1871093600a804f1856070418986c3049a1b9c05d83ed1dbe3bac2198ecc849b09342f942df8e9612e41c2416780ce07c40b34249840603b461581c1002a008c189822d02fe138c2a189291c523d948c682330d86164441481ff0146024c23e900d049209342f9824d05961ee2116c015231a08b2101c0ed185607047b2918d002a0a9c10184e916b10a9e011831302fe138c2a1857b016e12a405e81fe840724a428780ed01fa3c9c1098c2b038200947148f65231a0c4c1198015016611c42a581ff017a16fc31b82a70d621b141fd83fd040613d43da87af0fc63bfc4f487030ba22142153cf650dea14b2076cc2b0382008c8c6831304660054076845b03fe02cc0bf42498a561b9a11fcb53047e3b1421b8ebe847f10f42198ed2847730ec31d8c3e846708cc72a42038406225a116c6c3016620a40ff422b816e2222111c0b301420c120bfc17f1021082e05d8eb48247048c8a08602827304e41ec41e788ba409a0eec7df12f106be9408544835717f465387430a9e319a0b7cb990dd9058e2188ecc823306ac40240159b86046431e80148297052c4a5415f9e46442c39e40ed80f2117411f40159c4a0052074cd3d0c35012630d861d00f239ea01fc1f5114d005600a836b007e03b41b5833f125100fe1b5801519c2005401f810d06d601241948f8f09ee160c0b182ff0446053c13786f917fa03a41838349068e37bc40240e98b060dac17f826f05a6058c0ee822315560ca43068049021a30ac1b680b91e72109432f819106161a5201fc36b065a1acc074815f03ba07cc296803e82bf0dac0af83dc829744c46c840ed8666052c84e403f9efe06ba00ac015007e03b41058fad02de079a105c01501da0dac01f83a50a5a3aba076c36b188500561b48f2701da0da471b81f302be45441758e0d1f5a30ac19480151e721a84075873b01dd071e0e3844481db00fc1d2820b0a5a03b2105c369007e23b437c86f522a623cc93886b3065621a411180fd1fda0c1c1cd82d9047609220d7c31702c903b61b48eae807f00fc076816f86d6) (q (ReplayFast.packedGroup 6 0x462c25d818f21223f3c1c38171067504a600586271e1e006c0f687a90dd6206440f87b10f8e1c9c094854d1ede0e6c6e084eb1622196459741298016189c7878f49003607b42ca918b215e12ac25d854b10161a0c16c86371f9e438430c81cf08d6067200dc01b001501fe03f818e82070cb452f40d785e2035a07fcfd5102e3bfc36386471c2219049208dbd03661a1c25b839f0f0d03961098326807700ec1a140d783da4692061c627065a0f5a03ec4fd1e39002e076800b009e01f46cd8e6b012e38cc6c640978c4e09fc3c8808f0112079c0398f5d1402342c7a9832d08b2187203ec00b009e01f4061809681ab09fc04c879103ce01cc0478f5d140207fc24b40c39bea1b34376881f0e4e366c51e827f03ce030c781868507360b6483a83830711030e6cd86370c822b0c6c64097812e0e5c005838f1385025e0058a9515b101f6005804f00fa025c13f809520460efc1de84590251025e005804f00fa09fc6d384bf0d5a118203ec00b1b35017e5218535148d00ee1428a00801703b40058ff900bd002e03e839500161b2c3668a5a801701f401d805f072a002c1b785a70dda3e14786881907fa0e5c190880d012e2664269899a80fb01f402f803b0bf6002c1b791d702d647fc3768f8510320ff43e38097074a149c7ed848a812f0eb48678fed0c2101f602f86c11e0e01f402f86c1007617ec85a8735156e475c53e810901de03ec3a38f8480fb002c1b7405f80be207401d807d0766169c1f586cd06120e5c1ca846f133101f61d9803b00fa025c7ff407d8076025c4d5405f80be00ec005836f00fa372c31a82890b4e002c06186cd072e21e443e87fb1e1a1bb47c288df043a085c40c881f0802133c26882f10fe21c7c15f84910fdd01f6005803b16221ea450d405f80fa0eb455b91eb00be03541d9407d81aa01f40058dca81ab03541d68ab723d6017c06a8ab700fa00ec2d3839503ae0e5c3788f0b1fe60c5c40c83210d9a203206ac07d0076002c1cb89d5012f1b3450d407d8076002c8ff807d16220eb40f78b0d0dda207c1d986351b7e45145e0407d807647fc50d405f9b7e4734258856d0ad607da01dc03b0c6a40cc01d809700fa002c02f8dc501aa0e5c50e89f5139e28cc28f86cd0de2206440f87b10e4e035c1d690170dc215343898aa70c6e0724339868481ab002c02f8dc5075a3e2c06a88190f620e5c06bca2d0282278a02fc635001636fc37e805f0d5a1b343768397103228dc3e391cd156e3cd42a68a11062e0a3206ac8750de1030e1cb89d4812f00ec016807d8c6a09dc37e86ad0d52155a01dc03b1f02460a01dc00b0076025c03e836f23060e5431383970766267428f86f1020a20641fe87b10f8e030c1f684cf112647b40a0844b0f36268203ec0970076002c016807d132229545218a490a3e1bc4082881907fa1ec40618a4711260624239407d812e2f34005803b012e00b41b786270de2206440f87b10f8e1c9c1cc83a51b5a0ecc42489ab108a435436683fd018626cc267889323da112c3cd8e890b4a3a144068215052a0c34344807d0f56035a061c3ad23d60f3c0b48f470dbe20a42b780d50d5a1a9c09880b8812f002c06180e506de0eb48f580971c7d03961ca80c3801600b413b836f012f20a435386ad0c4e0eb479a8ad70262473438981bf0eee185c07581f5055211ec04b83de8077002c01d80c31c9e002c16d851c818700b416d8b111676147c26b403b8186393c89f800b00761472061d13f001600b48ff803b048e04ac588405f87a62e7a01dc4c100760cac0f083d501fd00ee74f84c10cae0cac454856b06060bbc05c400b81da11f47fc805f08fa3f5440f863512e2002c081803b072e2c3201dc05f0d8e286a005c47d0c6a40cc3638fd5102e017c2d3847d103e18d44b888190fbe44f408189d1137a0c243c6821710e23e1401d87f120c60a2441087d90f8e1ec40728a1f13ee147c20080c30016134438f8709057d040e31a82f90fde18dc53240e58d8e017c23e8fd5103e18d44b880e5143627da072c63505f21304231405f81da0fa4016839707d200b44e785591466161402f8a1c81871b1c28f84cf2256224c6d581a3002e1e34072810307ca1d842d5871e80bf0c24437886b1faa207c39388190fbe0f1c1ff909f00be12cc34486490a4612cc7ea88171dfe1b1c32388210fb2207c3d287970b1e156c38080c90e7e1d24395876b0f42030c21184468b0b3eb423e455987d23f5440c8585143a42d42ac89f48b0b11f41f48fd510321ec42608f091d1e18dc13a854d216e399485a85e30a86143c4fa83fd002e284223ec0ed078e11f42c285a91faa20643ef913d0b4e207c39387f10b3e33a22d4c3e9230516161cc85848b071b1c2c14585878e0fa423e80ed1faa207c39388190fe21f7c2c289a3134a169c89e859f8c7649bc7ba888a8b0b3f5440c87df0d8e0e5401689bd0b4e44f42c1c63b166911f6076847c87d303b41f4457b8c6e2b0a2acc52322d911f62e290b508f913c622f8d611d821ad427843ed9fce0fb21f4c627206609dc41486a90d5a0fa42abc27f20ea2c6c86b818e8a972cac29a8b0c8a8b09fc561866908c114d6201834e8a5f1b8c5fa43d18dc6373c32b902107820f44388405f9faa207c39387ed0b4a017c8d584310f0514761ca851c8a4f29141cc89b08a3b) (ReplayFast.packedGroup 6 0x2e5c4bd844b1d821c8c65c8c7d0a6212ac0758c9901ce330419f814481cf1b4c2a880e6844332f40d58153172e0e6c1d483ad19821b4c1108cab047e32e44af882f0fe20974139888b0b462b9a12ece4d035508fe319827f058508861d683a9035625ec11f862904fe03a435b838b044203b40b18b4a847f0eb46608153172e1b4c1cd80ed169606ac65c8cc70f2609cc178916302c501664af88330e4e1e4c2e782bd00b104760be811c83572b241ca817e82a70d7407783a702a603b45a586e31c0a1fac71781ab02f2058a0bfc0ed1695054e212815282c70e5c518415381de1eb20a6cfcf07120b14589414393a604045b740f38aaa46b437940e3871e03b401640378d9235d4743400585fe0bac17e837503ca0ebc1dc825d0506050c00284a9076a053417b86791ece424435880f30ae5001617f82eb05fa0dd40f2817f000a3aac1ba82831d4a10dc1ba8eae800b0dd40f283b907ba0bac17f82fd06ea07940bf82830286098c17883af223603b412e823f07aa102c0a981a1028e15341cd91dd23520e0467381630dfa35646838d5b1a1e34b46988d371ad20f9c2f080e3006e00120b1c50f0df611e43138ee507ae3b7c0b18ee887af02ec41582aa87ab0bac1ba828305fe0bf40f2817f02ea08fe0f2823f02a6066a11fc1e5047e04cc0ce847909ca1bf20a1c1e500ea029c0a143b985060dd417f82eb05fa079421c817f82fe424478c417f838a05fc79e428398be0a0a0a6c14d0af90ede7a180730af90ed67ef9128850707941ba84a505050ebe0f2837500f21284141d0091ecd06ee077805a82ff01d40a1c0ab1e9d03be1d3835d1c5e0d741d383dd03ca0d741d383db01de0bf41d783190eda193414180d9028611c479486270101050e1ae8eb281df0ebc1ae8e05074e23cc2a680ef04aa0d2c07a860f07ba050c5ac40ef8a9a0c643b6852506ba03b47028e51036a05fc0778ae51cc20c9470a417f875e0d7418c876d0a4a3e443f581bb02fd0a361468a5283771ad4357854303750ebe1d3835d07ba38141ed83190eda06d422c8f6683ab07547ac4383870206721b8d1bb009d0dbe35e8ee486db013c4518b2882970ddc0a5423d8ff249540ac900a845308f4114802686d70adc6bf43539ff6214a1a1c009009d081610280ed048105fe313836b02fd0cee85f86b71ac10cce1ba889e8657046c51043279e5a3c62105c49d0cf506ae04f85730356082a18bc5750e210c3635a841d1ded0c0e2a7919c85df127416840fb81f603bc46242cf80b60dba161c5b301d10afe2aa82be8397072c0b085d2857f16244898dd08553379c5e7429b89b60d2a0eac1d51cf90a365468101134d08061008d7d16d109de401850484c30c6417a862f161641d485f827f010a0ee411082ce84970c6483a81d7217e0edc110844f05e6397a110c5bf02ea39ec110808b0f2104967d7857522e5012e092804b09fd091e26e84ae847313dc2de8411024a140210ec4cd0a263a5210bc31920e9085618c81d7088507760ee8c0e842301146ab41f7884215544e541f59e460d4c24041ef97f62faa0eec7d108c9075e18c83bb20e9073e27c8026832342bc16182390f963f1c0df84b8822f189c857845f022d059607a8a9b032205920d1c68d08fd062632b832b17f21c440e28de682834334016412b907a159405c41058c4e437c01d80e18c4e102422e847a80930024027800b0092024407040498092002407681050a42489a082c00b020a024400480e1009d0416004804f0c4e40cc0824129848208144164105801203b4082411783ba1862085c45d004d03861448b0b0f22098413180e0820b1bc440c916d244d03fe0ad8155208d03963138f0f1d1903866e383611bfd0026076800881af05dc14d405f87fa041202ac62708b2127423d4009801201263608ee50015006e31a882320a63c1c35683ad03f204c48e68f950e25002600581e51a9e002c0f2800b001202440ce801b07020bc48b1401b80360022021c4531615006e1788e5a8013006c004805b0015006e00581e50c4e3d2400d8009001603fc02483ab02e2092c0cd80431eae0b6407e80bd0c6e0dc400586f11032207c3d887c70e4e1a141da8e59072a2a2c55a8dd315510126004837106ea002c00480ff00361bc440c87b10092015405180a5010e0bf403384d901fa09c4072805e80ab006c02480090de2207c39388190f62205c0058c5f06ea03fc1e381290c6e199c06b80e107b20e6c7818a69155a2b2c02a8a8e81c318dc31382d91e2e1214342845908f60ff41fa404980121bc440f872710321ec40058c5f06ea03fc31383950f5204ac05180a5010e3d2c17e806709b2042c1ec80e101fa045c1c084ab076a23dc024412b872a1bc440c87b101fe189c09486370cce04ac1ec839b031e1cc4781849d0422308c23d412b8c6e189c16c8f17090a1a1c22c847b07fa0fca094c62721c21864574833281ff117c1618a9920223ab206bca55149a2924528888310fe03fc51f401b904e002a004c00b0012035c005801910521a9c00d856b0ada0db200dd1390b2a462c25d818680133eb400d800b0012143c2908129072a2a2c6788a8e8253143c1d78cf11621002600580090036002c0f6862710523c3c35681290de220643d887c7072a04ac2a68f6f073613ac6e08a8f0cb22ab2095d1390b2a))))) (q (q (q (ReplayFast.packedGroup 6 0x85208ecddb0233047459c8377023e2ccc08e8b3902322c5421091c5006e1f04598862503963a9208fcddb023a106c59c411d874a425c5988ddb0376002208cc05b074903ae6b987df10061f7477f864112d60b346e88cd51801034632091b080bb091434240598ace01747238ab700b2034407680eb156e24d2075c0eb00ba1b8489d8e03047e46a2075c56700ba288c3388de31cf244ec0a78881023203ac2a3411980ba39e40a7888102321aac488411980ba288c33885671bc644ec3ce80eb837a03aa02ec2a700ba220472485671d3e12ec08c86b10d4e093208cc2210cee399a079cce501b7356421a8d5081a3159c89d852b0b0101762b38c7500ba034406d80f300b9034607685030ace034473340f3a27619847d540db81da017428185670e2a03463588a7280bb425c55b913b0ace034440987150e2e1ac431b85430f3a112c24f81b503e20cb402e80db01e612ac02780bb17ce013c1e98ba10d3a2da2079c4670b2e0fc40ab811881b7159c4098ab70e2e1c54358879d036a44ec196804f0a86017424f844b0c6e166406d815b17cd036e05d83d317422dec23287e90245034606d80f3014602940f580d1023a399c8298635156e0d6208ecab701da19dc5858d9a81e744ec2b380f31aa6037425385990626056421c40f3836e0ef409540db956e44ec2b380db023a03cc0db875f0592047c095ce670d6204aa08fc56709463c242a140f381b6159c38a87170d620b2c2a184a301e504760b3824881e744ec2b388e51aa640043ce40e78c7603ca069c32d1df5023e414802c810709cc326408181de002202ccc75009d00861d583de801f003c316802100b205e407280d280b3008431690c1001e020c22f80811d8e081404c8d6700b1020e010862d2182003c73880990106023c0e680d38dfa1ab479c408f801e39c4010862d2182026481980598c5a01641be847a810718b486090b70cf90166316837d04221202010c00f0c5a003435f8ec71bae176c3ff86b50d6e1abc2db8059107a0d1c0be8d830a920e3422b8467038a047a006c021001a0206316845f0382387c2e0861d023a05ec32d8db71bce020a006c021001e18b4040808f01a60bb41e780e71bce003489a81d281cf18b449640d3801e18b4010808f218202044a087651b3618b437e82ff20221ab434b83850752379a047c1791ae10206010862d218242dc2a08d70804318b4010845f0102150437e86c3216d0206316800f0042117c02c8281041a115c03b88bf011e02042b48e9b0efd023e31685711bce1a3c38783868103003c010845f0c5a22fc02c8457041a340a02cc28723b620e2010c62d0dfa01dc31686ab0d5a1a9c80785430042016423f40218d56150c80786a70d5a01dc01080598982379c098903480431aac097800f0c5a02040698696801f18b4047800f202239c48c681e305ea008415982ad011209e425c8de70d250086007862d0dfa1aac0978e71231a078c2789011011e42ec0108279054606aa010c2f50d5a078c31682af070a02247a18693097a3f040c7804f1269003e047862d0a82115c00786fd0d5a0bd4238838707163d5404484c50691003e047845b08ae150403c862d0042003c18e875908e20e2c7aa82fb04f2022415982a91ce20162047d155067e360c8aa85430d56138c073808f039d039e808862d08fe068c0738de6869318b415782b3179e09f4396433f89e203b485b43398c5e05e46d38d8915721ab417a88d10cea3b547a9874b06921a4a0d7c63b0c6a06ba198c39701810c7e1c182ae85fb03b456e419d88ee067217bc3fd0aa50b0e84b82c285d709e41d48388827f04fc49042c396822c741618b0d0a2a1d5c4b942e79f0a00b216fc0ef00590b0e84b8b41167e1b047838dac857b18ec88a42838782464431683c305bd09761cd90ac848315745e34145899e0cc208ac6c9022a179200ec01d00ee003403c82410c52187a04cc0250026090202cd0b506f900de0a28059174e106c1bb80991506052c8d186f5006e1abc5738c16828b307c0a28283182e002412e428381321d445414145828a097602c8ba6828b307c04c8a8301b21fac60d83c7066a247c4918c1d028a30847ea926f0c76207c13a8f030e4e0e8a0a2c09915062494448837307623ebc3718b05072e27bc18c8131133e0d4c0a2405981da29c201bc3c71832308448f8923183a190404c8a8300b2307c7818e111faa46c401b81b3103e0adc711409981da390202ccc190c820f1c3678bcb06ee0bc41cd83a10426016404c8c1a847f3d44110c5671cce0b5c38a42018e7211420f7c29706c1070e68386fc835f169c048893f0956080208bd081022d06ae6f3847e82ff084c15a416382f235ba0a9c0ed160d0536289895c820711643a2873c81d3137427b8a0b0eb502ee0bf831f03de03b45a58163104e02ea073c279055d02ee0768b4b02c606ac05d827905ce458a05dc221197a06ac07380b502e20e1c0a683890d66326457c827f096619dc38981ab044205c41c4827f02a63bcc0a68c99070e1ae45cb8cc1017639dc75d83391c6a070c3b38ee70aa231f2073c2210356040c0738cb90c5241d413f86b701d1039e08180e7047e33041108cbd19321dbc63e8ed502f21ae40d7423f844215840d54103844206ac4bd8145014a040c6df8e9681cf088465e81ab02a6) (ReplayFast.packedGroup 6 0x24439183890b0e37c2022c0ed11c6046443b8069040605e41ca88ab04fe11a485f82e1008a3d720b9c0ed11c604be1ca88aa82330e5c082c0ed11c5028620f80ed075a164c082887702f204bc55c876702e60e2438984b90142185c4ab4105872e238a046c909123a01644854077a26201da02fc38f033d012e1448049011a06ec02f804b051203b47ad408d8096017c1cc839501da2702025c0ed020a012c046839901023f5440c87df072a1b1c17381a3005a171c2c190b5137904160258009051206ea025c1d301da017c0468c450512016c025839515ca37041cd8105070e0c640244105851202341ca805d00be311402d804b02d647f45b88f788097137410181791aee012c7ae408d81da017c04682891eb602341cc839500ba0a241c891fd0072489a046c39905120f1c00480ed011a0e5408c81bb136200e44d7408d81da002402f8399051206ec7d9405f872a076409881cf039a03b41448b4f01da0e4445a82890de220843ec881f0e4e1ba402486e30a5e0eec3928d8902660a140ba810b09560414046805f244d042e34190890b110236313847b0906023408541d9839a074e07682891b35073e2918130839b04c40e685230de107363748009072a03b40e6813306e618dc40c881f0fbe1fc43938685039e2e440e98e8511a614920e9c0ed00120dcc31b83950dd20734099881f0e4e0a5434241cf805a464c0d141cd801204c41ca83730c6e03b4283802d0b4e148c3788b0310321fc4148413181da04c2055c5ad0f1e303a03bc07700f202a40558c5c833324d40058840821701e4085416d87620d741a64131872a0172090c0a31fc1046e215842d004a094a07dc0ed163103a61cb8a02815f03ec1ba80af01d203ec4428fcb03e6477424980a7226a3faa07dc0af01d2143c027812100b21b8c6e7831918ea3624098856b01f6046c0b641218a3602bc027886301d2143c09086c71faa206440b87df039a425c56f8f85053244f41fe83210c2213ec1958501118247f426f835a824302bc5e1838f02422c82057c51b01da066405741cd805a0e3c5de419981d206642878f60833307040748fad0a4220fa0b2c0ed058503a607480ed0dd2486c0b28c0b0ea20e540cc416582ca03a4076844482cb0d0c07480ed0dd2486c1ca8425033103a628d80e9068603b4287852300ba312c49b8395072e2a4c4ff816521090706293839512fd059627084df0452235a074c50f038203a432683a702ca016c464829f170105961d38e051a260d7c07a8da502c903a60e0835f0c9a0e9c0748107053503a60e0850f09ee0e9c18c80e90829070607683ef071e3bba090c1210c7a45d402741bf81da350a0dec6e31b120eec3928c75037e113438941b781da04ca0daca5908fd06be317884a83570e3c02e41a3a27a00b20cfc0ed161105f60c4896a82cf0bd43bf41458aaa14441e5414189660afa081c625020504ce1618b5482571aac27a41278ea23e22050c1ed03b10276050809c82470de42958132823b2e1464d839d17a901760958b3900ba036459b811d0f122cc43f5800881b3050402e8b3901b200240918b3081b3049c016805d01b204720a0c127005a377408e412780ba049c0a088f3167105060a08b31024e047402e88c70c6a0cf42928b3a828304746aa8b33024e017408e8e4d11e609cc5948b38824f017408e81411662049c59c8d551c9a104c5994127823a0504598805d01ab0bc472682311719025e3d887c7028901760b3805d06ca2ce202ec12701aa05f42878b37012e2cc402e8b3315e604746c986f1103e1c9c40c87df1cd600b48bb83151e1505f606a8167012e2cc4579805d16660474735802d1b260474392827d118e3c0411c8b23006e133c1f78e9482cf025c59881418256012459c412ba14e047206ac12b16762bcc0938b3700ba2ccc08e88c71b261d4459881af005a16e42a2827f158603546b086b90d5a1acc18e831b03ce19a43968207033d04ae59d8af3024e2cdc08e812b005a364c3a881af166104ae0938af3023a231c1258d92824f047402e8b330caa00b485d8b3902ce00dc90d8d391ce22cc204bc05d1666355408e405d8bba2bcc04b8b3b00ba2ce418788171dfe049c5708d9d0c6e0474027834100922cc2093c11d024e2cdc31785dd00ba025c59c830f10321fc459d8af3025600b40be8f030c6e0474463831904fe0d0452e90bf16621ad435486af1d0a084c1588d9302ea022c73f412b8b5a192c302825d1e05049e2ee805d012e2ce418788171dfe20643f88b3b12d605f418c814080bb025c59d85dd15e604ac59b812719aa25ac570817d063200b486687f110060f2402e4127812e2cec0958b37024e0624598412790661c9c41787f1012e2cec0958b370c82177408e8633034600b42d68605024e01720d1c1ad023906262d28641105e20c441987df0fb6090a0bec11d0736085a095c11d0d7a369a04bc12b012e42ec59b412b96721b2437688190fbe025c59b811d0c5e231c4a3875101222cc417a82b30b4a0124109812a82cf35ec08e412b87821b8c2e6913d07fa00b432b8bf903120a0c1e1845905f5025e579811d02462cc404b802d025645e47fc80368257025c016811d0fba1f7c3f3880322ca363c22584ab0a62365a04bc11d012e084c4bc87e3103e3a1c8538b3882471d4408e411f8db6)) (q (ReplayFast.packedGroup 6 0x23464580e308360222071cc7f01da2cbc71c808d19161fe42948c490f823052056c0ed165e0e5c50b88271c7102360768b2f1c7202b40468827191203b459780eb0012038a075c64d1f2203bc075408d81da023459740eb84e631fc53f8c8481c70e5463c8751155902260448bd0815b143c05684e9191502b628d8c48811b0e5c50b4089871e03b4597407f80fe0a4c14b8d3280ff348c1478d2480e3061c33c406f913e1fe40ac88f322a60bc4056406d8e161862035c6db01da2ae40ea40698e2e12142ce404581660eac0b88b128087003c0754027898e18bc04481b4801f009c1c880450086206437686cb111e01a400781d7008a010c40c86ed0d963f544a6406980d6009c076806880d7010c40c8e4b008901a61c788ac808703b403f804308aa003a02ac62708b2015430c4043811a038c3e3800f00da01c4035806f208601a40768043072e09fc42b80911bf101a6007806909e1038e0718027072207c4038806d0f8e410c44a800f072e039442140e3911a0e540ec408d804e0e3c0ec400f801e0114071808d20c5038e0718026801f009c1e3800f12d2067c3a888a4801f0114007808d8fe6206c106400f811a011401383c7009e03c4088800f020a41f446d896e801f003c84b896c801f011404680f1022201c4037812b0d321bb440c87c7001e046431b8606801f01b4038896f001e253c3ae8938825701c403786088233011401383c706e103c6038806f0231023607886bf011a044410888190fe20114013806f02560e44594817e825739c4038806f130604662d6860881e30234088821110321fc40228027078e013c038806f12d216b41dd89510c1502361088819004e03b40978045004e0f1c027808d1b12011401383c7009e0c6486c84cb0f8e03b4036807101e2153429f853d039d03c60228027078e309c027408d808a009c1e383bb009d01fe0e68027808a01fc0468009004e03c4483893881e303b435f82e30df90236013807f008a1bb43648f910221009e03f88190fe2009c04680f1001e20643e3804500da01c485a87eb001205e44a740f1808a25b40408e72811b03b473888dd0ea214ca021c06d00e20232013c81900fe0114013800901e2046402187510512193c4b483ad04fe3cca021c81901e204640228009102e3bfc034812b11e225a44b786cd04fe074c0ca839b0122010a0cac70512d606520e9c86501da0e5c46541958c6e2fc4088412b8ea203c208cc04500121fc4038806f2172480483e81110c6e0f8c3a8896e81e3011400488190fe201c403780f12172480483e81110c6e425c1f1896e81e303c445280ed200d03c6022800901e23b1c44e40f1872a03b40228009212e232a046c8b92086230a013c8190fe201fc0469063004e0e5407682de804f20643f8807f011a418c3e3806d00e2046401380ef03be2554821892f05421c6c4b0402780fe20643ef808d0fe2418c08c802701de1942013c06900da01c403586c3065e0d5c1888b7916fe089c10989790b9604442d186e50d76009c71e8dfd032a04aa013c6e50d8603c41fb80268233011404088a4811b03b440c808d02320b7c40c808d0d7e0e540bfc64f0df904663f8804500de2ca483e88db022102363f880ef12d2041483e8b9b12dd01fe03f871d011a074a082c04500e201bc703408d8232023448b804500e201bc0bf8819102e1fc477f8205123a42e448a821707363c0c4b58104840b05fc40c87f10f8e04640468917008a01a403680710632075c3928f01122a0db413e890920c60444821890d11fe0c3486c417f808a1bb43658904823301fc38e8045009e04640d6890c8233011447486cd009e01b4038800b0dda20643e38163121214ec2698904811b0114738890d009203b44598119109e01a40468623072a221c85190b10d520bd42f48b0b20ea02147e0408d81da22cc0bf8e71121a15fc022806d00e224541ca9063110e1fcc3fb8d7b10361f3447f8fd5208602320bfc045040a081c0bf890d0092012c4438119109e01a41304207922a084440c87f120c60852102c205122a081c10ac90d0232213c3a8805a84230114106c0af0de1081e89e905720c508164858119109e0114102890d0092012c44383190a5e058c83a891d12120e6c44c420580fe06b438e41f181da220a0f5c54f1de2134c36a84210a2e3fa20ecc0ed1171074e4278119872e01fa082c57b0221011608c8105008a04641c7891a839f0e3c46141cd871e0e44441419f872224520bcd043124d05ce85f827f063a0e241df80d2825f0e3c465407f81da22ca022c04500fe028629587f880ff028403f8877072e4304471407f80d204bc0b98179130e428c3548b1b0c5209fc03f417982e604bc1cd804503da01c403783ad07560e9c1d4898f11f61b4c436898d1b4e18bc17c86ad063e04ec042859d076e1a4a097c105008a3f3c178812e808b046402280ed075a238c1cb876310ed011608c898f129205e40228119039a01c40368959033e24cc82187c90f7e1ecc2888f3b0a7210c42da41cd808a05e408c89590a9e25220cfc63d05c640ca0bcc11912c9011602281199f42028607682e2808b01144c380ed023221dc050898f00da01c402d817903be0bac26188fb0da6067c4c68da716ea1ab468c8471094215e20cfc179131e01b4038806b00de19fc31d886d0736) (q (ReplayFast.packedGroup 6 0x1acc04b8b6f170601a419189750f5e1f147ed816b1e6a2d9a034c6db0dc202ec00f806d0152025c3718b6f1706153c0cb807d008a03b4362880d0d4a453c81787bd0f6e0ff4225850912ea10640a181c7123201a2054c5a50b5a32ba04bc07d061201b436d81970dc202ec71587b7104a304c6848c7680db007c31886db0a5a065c03e86e10176011437186c50d5e025c0368dd712fa08ec0bf83fd09da1ebc93d8b7b1512318a04bc197012e31445c58c9f08420c242034097832e025c5bd8c63061202aa04bc4b303ba30dc1818c8280db330c6518ba118ca321c2d683091049007e36d86e101760114313801f012e14b40af80b118ca321c65184210d5e153c0f5844b00da3b5a04bc01f0db601f437080bb0dc6025c6518ba118ca32cc0548c86812f030c31386db032e01f437080bb008a1b8c36286af0cae163429686191de6112c1f88097084203ec7368edb171603ac648409796f6025c62c40fb884207ac7b18e6d18ee2e0c075c5df08060c248a740c380fa1b6c37080bb0dc600dc6038b6f182630a4054c3090185007e36d807d0dc202ec02286e3003e00dc6038b6f18260c240548c290187169441240a9806e301c609854f0cfe14b411a815f09663b5c1938ed0803f1b6c0cb807d0dc202ec02286e30d8a007c5bd8097212e316204bc3090b4a36a44b387af064a13ba00fc6db00fa1b8405d87c1003e425c79f401f8db61b8405d87c1003e1d44648401f8db61b8405d87c1003e31dc06188e0803f01f402281ad0db61b8405d86e301da007c94681c90666256a00fc7d50fa61ec404b8d17003d01f636d86e1017603b4353807d026602a45a18dbf14a604f404740e99b463cea054c6af15ce02a2061c3fd030902a636d80a90c4a414a054c0ed00d101f607686db00fa01a416d922880fb1b6c0768b0f163e1abc5738b4300fa025610e802c80fb1abc32b8a5c80d3016c0ea40458db62ff200fca29137e282473189d2803716742b5807c801b425c00f804500d2007c00d805b003e20a435386271e9201a400683ad23d6025407481e9065a030c18b409d98d2025c01b4095a3a21c5200dc01b003d01a600f8045003e0eb40f691391f9e03a42b58068803f003400f809d01520eb404a8dbf0962267a071ca27072e0b0a054c09d1b720be4532862f01c60eb454291a501d6347204ec0ed013a029e0048d42813b149404e800d014e049204ec3b10dc6007c2928079015225040778e96803f027407d8e03022a007c213816c822b149404ec009037e03ec7018329075a405c8f5809d06d103ee1d680fb001200340df86e10e26378c25482f101d615d207dc00d22e60ec43158f2b02d900160028e1681d33dc41ef400da12e03a4006816881d3207407d805900b602bc08a9097075a47ac2928009209a03b42a6856f1ece0f7c0e480e881f720741d691eb0a4a002484b80ed01f6425c1d691eb0a4a0024076881d0cd604547b3832d237e350a08ac57102f6158a07dc7131572350a074c8b7143101be0da816e8097012c5dd80ed1fa1012e076804b16320ddc0378395152d012e07d80bb022a3154004804b189a0e5454b835d1fca03a208ac0ed022a2c62025c0fb0096315408ac3950ea22a5a025c0bb0afe012c54b84250091024607681cf023e06e40e68bb1036a20643ef81cf107e024408a83fd0ba245dc1098791175904560938baf037207345d881b5103e1c9c40c87df039e04545d589430fae12ac1098683227a059a0c4cfd9126104560769227022a047e3a88ba8822b06e419a8127175e16940768aed023e2ec40da8e85072a207c3938189022a1a1434180cd06d60adc797418983122ecc0768aed024e2ebc0dc839514d618e40eb8bac823f06245d980ed024e17740dc811f244d034632086ff0b4a0cd40cf81151c2203447428f03103e0dac3f687270ef61e0c8d58487019a04c20c4c127175e190437f85a511fa03b40c4817d15da37441cd81b303b2074c5d8819f022a03441ca881f05821c9c0bc91aa83b306e407680370aa220fc4908ba483a70d9c0dcc1b903b22ea40e9836f176107663a880f083a7013c0788049035a2ea20b3c63715862eb2093ce711752049c0768aed043229ac17a821305aa20fa093c12702ce01245d880ed1e0a20fa0b3c16706ca2ec20b3c1671d0a2eaa093c0ed15da073c17a812711dd073e076928e82cf03b45768e5702ce03b448081cf080a18bc91341cf95da073c5d686551cad073e91385fb176635545d485a703a62ec40e7804f0426093c17a826a83a72bb435e83970a16275a0e7c85b1761073607690a7244d06e607688ef15d902c632b8a670b6625f423380b0827f06e4072813e8373366c37280ef06a906d60cf86f1015e1bb436581b5072a0e3c07781d714d906d6376819f01da1bc405786c90d962c645c880ed03ae47f20cfc6f11faa30240768fd50dda1b2c5908395153e1bc422a80ae832b148c01b418781da086a0bfc0ed161e08c478f400f801e09a20bcc00f14f104c60078778825f003c39f412b801e202208cc00f0f0d04461208be4820b07fc6b54103878e03b494840f181da489a075c1b92349038e33182e90d2102b60988aa0811b0e3c1524089811a322c0448c79015a1c1c6248c8918e212cc6128c7f0842077464286250b66154c0af8ed308ea119c08182d08113) (ReplayFast.packedGroup 6 0x12740088d411a5a09b401980db08ea07bc67a40338bda1d4c012842e805f00ac00086bd0d821b0c0198051005e007c6b2849b0b221324555866f24510146015800100220b4c1364033800200441a2402f806a00bc6b281c506ea0f12017c01107c235140e283c480573394019802b00020044138815b002235046a5802f0df634840d383cd02aa3d340c681c2806b1af436085970a5900ce0008d2c805700ac00080331ac600440268cd319ae336c15c805708663364233847519ba332c2468035017e0a5c40781a70366333478d8ce2809b0044220843b1a9a34ec23a81ef19e500ce6678d29087634aa018c6c1012a3032015cce51ac6007624c8fb90065004e10c8afc8003004435f86a90d4e1af437d86c31a8e00040268c0508ce095c2fa80130176343424e8031003a04a430f82d1051209ec6ac8d5b19ca35046988057091a031415b802b0e2a352c7a28d21034e0f3408c402b9a8e000412b86a70d52013460285f500261af405d8d0d0d861afc018801d08ce1bec094861f19ca0a8c67a8d310022350415b8d591ab612347ef80dd1aca34840d4802a8063351c00082570d4e1aa40268c050bea1af400980bb1a1a027c24e867705ae1c540518d5919ca132421d85911ac5004e6a3800104ae1a9c354804d180a17d423383fd0d7e1b04361801f0026027c6ac8d5b19ca35a424683e703b61484037837d103211d404c87b119ea0a2400b82010e81004e35486fb05de1862000c0f31a8e354467280331ac6126435486a704ae00042f8842c800300c40a48d0f0022350469882b7018a01441b1815b06ea00040318d211a961cbc0d2874b025e35942478f231ab500460358ce500221bec79181f5008e11ec0098c1109320b94356829f1a15004e00886fb1e4607d4023847b1e2601ec35f86c30132004a008c0610022036c0fd847506c233d2008c6bf0d521a9c36086c30512004404c826306fa09548d0842b01e50046144801100e201ac672801380e63c4c00988592052037c35e86c100ea00cc6b1852d0b22165c67a8d651a42024c26081a9030217dc0294075806200bc693407380d633d423a80f280e3004467a806b03f61bec791804708f500460398289002201ec37d81f51ab1004620c807100c210d40fd80111aa101c6672806b84ce351a008c0df058a304435486a70d5a1b0437d801108ce0a1c30c806b090a1a2c3228653031e078423883dd04b601c2039cd2d052634da035c0b5014a02dc35486fb090a01aa029c22300a61aa435380df090a0b1c182406b9eda186202ccd5f19ca07ec214843f1aa101161c78090804f106c1bb823c800723e42078237044a000c7ec401f804e011400f805900d606d440c87df001a03b48bc878a80b3009c006843c803f009c00680ed10820034738802701da28f4022801f004e0034076878b06da3632022c6e9001a009c022800d004e03b40d68d9a803f006c02c801f0cca1cf47918dc880db08dc183401f80b2007c00680ed1aaa2d3a02cc027001a03b44208027001a03b441f805900d606d440c801f012a45b202cc027001a1ba4022c0ed0332075c6cd403f8c4e0cb430b830a804f009c024804500d609fc314805905622c2c179822f007e0cec03c8172807f09fc3148059056208bc58582f300ea00fa02cc073010a022c0b9803f82ea05c40694027807e14bc013403f804e075c00680ed244e009c1dd81d71e02007c0da88210fb2207c393801b01da00fc056911d0a3e01f201fc02703ae36240b58627063207e4620801f001a06d440c80ed00b2133c2a68ddb1c3200fc6fb40598f8e14dc2679226804f01643a8802680b303b4006801f00b23c041dd81b510421f6440f872710321ec40368095010e025c4a987b10fbe4ad48bc8c80812f00dc29a8c6c812b14840ca4087803645b403e803680db03b4006801f004e016478083bb036a20843ec881f0e4e2064374801b045a0274036807d8966042a036d2b705850166013801f001a0ce40de4027801a112400fc02700b2007c013806b21461d446a3804901fe2ffc6b1405986c6351c7834027804e012402c4069a3fa0e546c54059804e01160358ec7001a03b475c403f810e0cb2013c3bb0632362463a854d00b206d440c87b10f8e05ac013816b036a205c3dd88190f8e0164006839101220d4429b8bb5029a3a645e44027804e2a045488d09212e2a8a013c1930a6d007e00680ed1b36007c0eb8027003e016400d83bb063212c43898e9910b9009e0768e7103c6007c1e0801b1a220f446e78059004e02e200fc00b0ea203b400688408037011403e806d0db61b8c03586e10176425c00f8059032e01a43628dbf003621641d68095007e164438b903f1e3902565bd8c6318b2094454e403f8a2649ea00dc01f00da1b8401f810919a21c340f9801a807f01b400f84c10c5a44fc753870b007e3a7a03ec6db0dc601ac84b806901da01f2036c6a71e0e01b203ecb1f012a2d0a036c6db01da1b8c914806b801a013a034cdbf0db6061c371800d009e1a9c85180f0803f007c371800d009e01163538828803f007c3538f0700d5007e36d807d0dc202ec02286e30d8a007c03680a9012e01a401b8c91043a327a04bc197180e2dec62383091b521a948a787af0f9a0ff427780fd0202282476488b080d31b6c37080bb003e01b4054807d0dc6)))) (q (q (ReplayFast.packedGroup 6 0x44076804900b90076015801f0012004402b801d01de008200ec0ed0012004402b88cd15ea3ae4125801c80af03b41618009005a18ec9378f0305b20e6c7e783c915e900ae01580091ce203b475c80558fd60082024caf50a3e3dec40b88211dfe1f640a28ade807b03bc4204035869e13b400584cb032100a60778d9a801b48c47ad4009803600a400487eb005200247c88035005200240da8819007a01240068ad50fe211b4041855e807b0124014803501022b3201ac0490052002400685c500aa00f47c88034807b00a40068049001206d440f872700aa00f402b86831f223eda01ec029001a012400481b510321f7c1e385c50bba25e401e803480b3150c0054057805200241ae8fa3009200a400484b31f222ac202ac081005101260148009001a0e54024805501da03bc016863b0c723e445a64055872a0592024c3950dd206dc01480ed001206d440f87270d0a1a0c0668819072a1fc43ef83c701de00b407c81a2805303b42e280211b3600640da88190f62012400f8f5b244e00a42d780d111ce015429a800a80ab0c6409f4049809203b45ce8d9a809301240768d9b00d20154123800a80ab03b46ed804900aa37b45b840559eb63f542e2806919420c6401040538c6218d46ae8d4280a3006c56080ed2459013655d85531589011e0768aef072a006c5364001800220a2020c0010a1500fe0009018807b06d440f87271652363c0fe8db0806b2b145668abd01a22b42019d18f0041000e2078c7302260154318800301c2117405e81e715f200fc1684031a12e0082017c4b305790086024801580020054076804f21463ae200ec01501da3ae400a80ed108203b492c8755002a03b4027801d01da0e743fe401d8dda205c77f838f15be058c5a2800b0aba3dda00ac0150012006c6a1801b0012003400a82ab00360084363882700120f1c1ca889b157e001400e8aae80430054010802f1f5a00245a080d9001a00245a28cb501b200248e58ae2805f002400a8ae30d9a00845a0802f0dd6207c393800d168a00c406c84b3057a4904341802d167a18dc46c8fbd001500c60008015004200245a0800d168a00c40f6874f011d00c600a80a6805f2334291852100ba3c845834021802a00240158a4b005e000417f8015001a2d141cc89b70dfa07b47e7802107360ea46e0854d0b3a04ec1bf819c805f292c014839900b626da015c0011b4d00a6000906c8017425c000802b00522f1c772800a8057000400580151e0e3b9484b8ac6805300047838102803b1b1c7ea88171dfe191c41087d90a4612cc84f87971016163c324855b01920462002c3751f76001426a8e20803700047834013803632ea005c0ed00260e5c245800b0ea22c92005c013072e002c59690a70915002e2e2801d0015004e24589b3011a004c50a80d5141a00a420d8a0e805323b4044814b1796284c1cd817c8027004c245800b141a00a40d68a108053122c009800b141a1e2450989b3011a003404489c90d9a0e3c42a828924de18ec13a8f030dda06cc1cf881f0e4e05e491740139366023407788f31422285400e800d0026022200ec1b5102e3bfc40c87f1063200744d98a0d011a00340408089142243347c88a0e803b122c0da88190fe21ba41cb8393164a2bc400680810c9a022401682730abe379431b8a650265004e24581b5102e3bfc40c87f1063243346aa8a0f072e2c9a008c0ed16890006015801100021afc35e86c11a8e004c0208417102a02f42f7825f015e343405d40139a8e0004009802b00221aa43538d510866356401488588027351c00880010d521a9c00e80130053097c2f8401d8056356421b8d5e802700bc37d83f108f500466a38001003a1bec008801305660ab4067815d00a21ab46b18bf30b3611c425c401d84ca0002009c0011a8e05440ae8051006a1afc35e86c1003a004c5608a8d080600a40238d62805333e46828d01006211d42d0401380a200046a38151003a00f40cd8375006a00440148cf919fa33dc009828b079a33ec1c08cfe805301440008d4702a2007401e819b06ea057401a86bd0d821b0c69680130052011c7e44029802234fc026828b070234d200ec0011a8e05440ae8051006a1af436081a100a6007402b80331a3633ac695818b046600a2019c0011a8e054402881a1006a00cc0ae80530d7a1b04361821906ea2c3c4df8afd03060e04023804c80af004467c8cfd052e37aa029c6bd0d821b0c546828d1a0a144c54e40519a8e055c000404d8022352469f83cd1a3d00d601a802b0a3600a201acd4700021bec0a881c28057351c000815d1ac50006000802b006a130427240478a2600a201ac02b0d82000435e810c805700040088fbe800333940008d5f00ca00ac008826c805f1bec01740338d7e1af43608781185100be02381f4805700046af8033005600bc1b18ef2805f00bc008800119ca031c0158d411a5a34dc0fd805907e235a410f8d5a806700bc008827080271afc35e86c300262f8a017c06519c900ae015800119ca00bc2f68d5f1ad200cc69682571a8d00ce34082bb087e354402384ad19e900be00081fa805700446a0401d802201fc6778ceb051633b2000c001005633946968d63003a0132015c02b005e339401a8001002235046968d2104e235a40a482bb092a04ac687402b805633940008011068a) (ReplayFast.packedGroup 6 0xba018c50f006600c4010802f009100f606f803c80db426c79d406b80a2013a02fc05f0091019601a8065096632fc1ce8b9480d301741c78035806a12cc026401180223bf202ec05d09662d22007c54f0aba003a001c00302090196001811c80c7000c0ff406180062d3a02dc00315bd015e0018f8c80ab000c4a9400186ca0002029c00323f901462958000809f1be4000404d80062f52023c003008d01260018090808b000c5f0404180062f4a01ec003060900ee0018afe8073000c5ee403580062fa2019c00316c500c60018b6080571bd4000402780062f92012c00317d900862948000803f000c115401d86f6000200dc003008900660018810802f2c042e184b48027468c000400f81da000c5ed40058412000e0008377002e001400d8003006e0e5c01a40038002000c01280ed003203540e040038002003c00c80d50b8a004c010801b0ff2143c01884b30282000c073839507fa0132007c00100320354012800f0a3100660078025003600748098001003a004c01381c9001e009400d87f90a1e133400c85550b161f543d88f3b1a2e100c513401980020064002802100361fe4287802b191e2e2464b84ef0f0a1eba00ec031000200748538002803b000420190a70079004e00087f9000a004c287801f0066010400e803907fa100c853803a803b00140098c53003a316a01ccf3b00721ed2020c0050042004c64d801d195900e63d287e31ae63bb42598c928067003c00980250a1a006a00fc00f0026009400d850d0002008400f816107fa03543fc8027029e001400980030056326c62984211c35000e00080270392006c3fc850f09661dd40014027801e227c01380250a31009e019803908060ff4018889f004212cc01d8029007a009c1f083dd05b20e6c180812d0c82012a01ec0251c8a006a01dc0130036007c8254039913e005c0768025076500ce00b889f01da009401983b2806b000400780170042004c01287f90a1e27dc4fd89f3028227aa019c0010062227c0078021002600943fc850f0dea1b140198003145e281c0fb8a3a8007009407684b303820004010802500361fe428780031cdd00ce1cb801a801f003c00040318036004c01283c7000a0cc2013d12d004d00be20180e88057001400980250036005c1e3803702020302009c017002500a636786d10095009e00085d70de900960128000801f1fe417f8dcd001d009605080408043106c000401f800245ac3578994803703b4002805d0002006c076857f00a63e8200dc00100360d94013401b80021fe428780ed002e0de4050805d003612cc00e8b012346454c58882bf1611007600084b30ff2143c20190d50faa09da00dc00101da0de4050805d002e2c342018001002e03b45868b1d0ff2143c8d191530dea2d5c5a486c503ed003e0008365001d00664798000801f000420d800e802f47140004015a2a60002008c0b31ef9000600d800080073cec3d18eec800303b40008002800b028400280ed1f5a000a002c1230003006c0008004801f0ddc805400d81da3f4a005c45f001500261ce84b48007000c0ea40058006006484b80508007000c00680ed0012026c4204003801a03b4004800300363ae2001c005001a03b43a88fe31ce2003c0018b4e801f139c002400d800a003c008875100190046007800501da00cc619835d084a03bc1d3864d1c0a041c087834b044a0a7409a80f5081a04e4867400f803600240768d43000a0036019820f037500160068751002200341448005003e03b40048397071e005c515886110821b1c7d680c10a3e1bbc40f88170e4e3bfc00a8a25001e01540714015801203b400a4017801a007c00b8629004201dc00e4021802e00141c7800d0012243c00ec02104c2092a00bc005071e007c0768009002e2f945ef804f06321b1c7ea83631032205c3f88eff219a2f74716839b177237044af854d022206c45f04017801a0bc41ba8016802300340028009072e0e3c04882f106ea00444f8801783ca0f641d3802080231d44006d0970042003400880ed0012083c75c401180420034076800903763ae2006c00500123912002c0ed0012001400680111a85005601e80208023001400680090022109400a401181da0024420400d8ea2001401880ed1b3600a47c887eb0c9a00b427984131b59001600b80ed00560b0c00f80110ea200740068f5b15d61b34002401781da007c00e8b1100221d4416780ed00ba147c3a88f5b01de2bac36686ef10321ec4072800b05ee005a00ec01101da00ac3a8801d0586009402d86250b6601b402e88bb005e00ec1cd8577160100be076805d0406002c1f783fa804b03b40088751003a290c01582c3006a00b431d926f1e060b6416e839b1f9e024200ec025003a00440158ec701da0b0c01680af10f649bc01783c907360b647e783f8804b007400880ed00560b0c00f80250a9a00bc01680359d8e0042017c63b04e9009607682c3004a00b4290802e804b05dc8aa86250b6601b406b80250312045a017cf7b102e3bfc36385fb24de257c16c839b1f9e2484027401d8022007c076802b0586017428f8f7b10321ec400e800b0072153401a802f005900d631285b300da035c90483fd006900e607682c300ba1b1c3cb401d8a3e0fea008c01f01da060400481530022007402e8049078e00e458b40498012)) (q (ReplayFast.packedGroup 4 0x1ac0028e7101da01a2008c00d0016096403580051ce2004c07680631f2e293c0344003802601ac00880031d650046002800d001609640098e7100d63acc0088a4f00ca3a4a007ce71002603b457c8f6d04161cf4030400b801e10e4002800d046239c403581210015003e002800d046239c408d842d003e09ba006c005001a1754357802a801b001415a806b01da18cc03040098012011a005c03d03a1002600280ed071e1d44029400581da00540058005007e0024023804b00ae016c1c7839108060bf445e8042801301ac005803f000a005401480ed001a06ac006804f0a1e155400481410842272c55984030f862e4c41a91488013013c287800f19522e3c2598008801f013c28780ed080601b41c7805c801b013c287800f001a00d401c840300d900362aa814108420034022400f809a00bc020400d8806272a002c06b001a002c01b8005001e01240768336801f0124076839d0036005c25581af1e290016005800d00d600dc00a804f01da143c002805f02820152006c021009d002e0098025071e0034035804f0a1e03b45a28aeb0dae00845888b21099a100c2108e91139600b42a6800f001600ac3588058801b004c0128015001900960238015009e143c07680310026009401d802706121694010804908064a1a017c04f0a1e) (q (ReplayFast.packedGroup 2 0xc00a80050872000c0a3804e800b10ac2168023016a04da001c015000a00340048e7100d6013c005826304b2056400b800f02423aac0088e690006122400340178c62072a007c00b00ce013c002800d02b209641318231001201ac734800f1d56000c2448011000f005c2108e931c4e032c0038130802f) (ReplayFast.packedGroup 0 0x1d000200fc001804f00a2001457c813701ee004c24f8018800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32035 : (runProg 6 (evenMask 217) (s32035,get4 s32035 0) p32035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h76 h84 h93 h100 h102 h107 h110 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32035 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z828 1),(R Z5023 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1720,(R Z5756 u107 107),Z1720,Z1720⟩,⟨Z2738,(R (R Z7014 u52 52) u116 116),Z2738,Z2738⟩⟩,⟨⟨(R Z270 u38 38),Z4190,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1060 93),Z5269,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5832,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2888,(R (R Z7665 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z459,Z4432,Z459,Z459⟩,⟨(R u84 Z1227 84),(R Z5373 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2188 u110 110),Z6138,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3231⟩,⟨⟨Z652,Z4710,Z652,Z652⟩,⟨(R u93 Z1487 93),Z5484,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2459,Z6741,Z2459,Z2459⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z891 84),Z5040,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1773 36),Z5773,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2771 u125 125),(R (R Z7168 u52 52) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4237,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1106,Z5285,Z1106,Z1106⟩,⟨(R u71 Z2018 71),Z5849,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),(R Z7750 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4562,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u30 Z1293 30),(R Z5389 u107 107),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u36 Z2256 36),(R (R Z6342 u52 52) u116 116),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3323⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4932,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1572,Z5506,Z1572,Z1572⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z6791 u52 52) u116 116),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4054,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z915,Z5195,Z915,Z915⟩,⟨(R u36 Z1833 36),(R Z5790 u107 107),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2830,(R (R Z7409 u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z338 7),(R Z4280 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),Z5301,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z2070 102),Z5868,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7806 u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4607 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1365 u28 28),Z5405,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2336,(R (R Z6526 u52 52) u116 116),Z2336,Z2336⟩,Z3384⟩,⟨⟨(R u71 Z748 71),Z4951,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1597,(R Z5623 u107 107),Z1597,Z1597⟩,⟨(R u121 Z2551 121),(R Z6843 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3721⟩⟩,⟨⟨⟨Z141,Z4097,Z141,Z141⟩,⟨(R u84 Z1007 84),Z5216,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1908,(R Z5811 u107 107),Z1908,Z1908⟩,⟨Z2859,(R (R (R Z7529 u28 28) u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z386,Z4306,Z386,Z386⟩,⟨(R Z1203 u20 20),Z5320,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2119 121),Z6014,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3055 121),(R (R Z7835 u52 52) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4659,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1427,Z5437,Z1427,Z1427⟩,⟨Z2423,Z6690,Z2423,Z2423⟩,Z3445⟩,⟨⟨Z794,Z4986,Z794,Z794⟩,⟨(R (R Z1658 u94 94) u128 128),Z5640,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2632,(R (R Z6876 u52 52) u116 116),Z2632,Z2632⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z5027 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1743 102),(R Z5760 u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7031,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z289 102),Z4213,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1076,Z5273,Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z5836,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7716 u52 52) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z465,Z4439,Z465,Z465⟩,⟨(R u57 Z1239 57),Z5377,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,Z6202,Z2210,Z2210⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u30 Z658 30),Z4718,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5491,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6764,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z897,Z5045,Z897,Z897⟩,⟨(R Z1814 u100 100),Z5777,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2807 126),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4246,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1115,Z5289,Z1115,Z1115⟩,⟨(R u71 Z2023 71),Z5854,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),(R Z7759 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z486,Z4570,Z486,Z486⟩,⟨Z1322,Z5393,Z1322,Z1322⟩,⟨(R u76 Z2284 76),Z6374,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3337⟩,⟨⟨(R u7 Z714 7),Z4936,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1581 93),Z5611,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2515 57),Z6812,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4059,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z938 u20 20),Z5201,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5795 u107 107),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2834,(R (R Z7442 u52 52) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z342 7),Z4290,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),Z5305,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2081 u100 100),Z5872,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3020 57),(R (R Z7813 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4615 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1385,Z5409,Z1385,Z1385⟩,⟨(R (R Z2346 u110 110) u125 125),Z6586,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3390⟩,⟨⟨Z758,Z4958,Z758,Z758⟩,⟨(R u30 Z1608 30),Z5627,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6849,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3737⟩⟩,⟨⟨⟨Z194,Z4103,Z194,Z194⟩,⟨(R u84 Z1017 84),Z5221,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1953 102),Z5817,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2864,(R (R (R Z7595 u28 28) u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u1 Z398 1),Z4319,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,Z5325,Z1212,Z1212⟩,⟨Z2136,Z6042,Z2136,Z2136⟩,⟨Z3071,(R (R Z7848 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z598 76),Z4679,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u84 Z1431 84),Z5442,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2431,(R (R Z6710 u52 52) u116 116),Z2431,Z2431⟩,Z3458⟩,⟨⟨Z798,Z4990,Z798,Z798⟩,⟨(R u65 Z1689 65),Z5644,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,(R (R Z6883 u52 52) u116 116),Z2639,Z2639⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3839,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,Z5032,Z859,Z859⟩,⟨(R u102 Z1756 102),Z5765,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2755,(R Z7130 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u102 Z293 102),Z4221,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u30 Z1081 30),(R Z5277 u107 107),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1993 7),Z5841,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7738 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z472,Z4450,Z472,Z472⟩,⟨(R u121 Z1265 121),Z5381,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2243,Z6234,Z2243,Z2243⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z679,Z4921,Z679,Z679⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5495,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2485,Z6780,Z2485,Z2485⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z903 84),Z5049,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z1819 36),Z5781,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z7276 u52 52) u116 116),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4262,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1127 u94 94),Z5293,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2038,Z5859,Z2038,Z2038⟩,⟨(R u121 Z2956 121),(R Z7765 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4582,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1339 u94 94),Z5397,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2306,(R (R Z6442 u52 52) u116 116),Z2306,Z2306⟩,Z3352⟩,⟨⟨(R u7 Z723 7),(R Z4943 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1586,Z5615,Z1586,Z1586⟩,⟨(R u121 Z2535 121),Z6822,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4082,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z5205,Z958,Z958⟩,⟨(R Z1893 u38 38),(R Z5800 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2850,Z7463,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z362 71),Z4295,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),Z5309,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2093 57),Z5978,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3030 57),Z7823,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4631,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1391,Z5413,Z1391,Z1391⟩,⟨Z2404,(R (R Z6622 u52 52) u116 116),Z2404,Z2404⟩,Z3422⟩,⟨⟨(R Z779 u12 12),Z4963,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1637,Z5631,Z1637,Z1637⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6863,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4109,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5240,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u102 Z1960 102),Z5822,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2869,(R (R Z7616 u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z421 65),Z4347,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),Z5344,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2160 u58 58),Z6070,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u93 Z628 93),Z4695,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1435 84),(R Z5473 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2443,Z6720,Z2443,Z2443⟩,Z3472⟩,⟨⟨(R u76 Z802 76),Z5015,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1698 65),Z5648,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),Z6931,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z5036,Z882,Z882⟩,⟨Z1765,Z5769,Z1765,Z1765⟩,⟨(R Z2766 u125 125),Z7153,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4227,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 Z1090 30),(R Z5281 u107 107),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2010 71),Z5845,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),(R Z7745 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z478 76),Z4462,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5385 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2248,Z6270,Z2248,Z2248⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z699 u94 94),(R Z4928 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5502,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6786,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3939 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z907,Z5054,Z907,Z907⟩,⟨(R u36 Z1825 36),Z5785,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2826,(R (R Z7305 u52 52) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z333 71),Z4275,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),Z5297,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2054 u38 38),Z5864,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u121 Z2963 121),(R (R Z7780 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4599 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1358,Z5401,Z1358,Z1358⟩,⟨(R (R Z2319 u46 46) u61 61),Z6502,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3372⟩,⟨⟨(R u71 Z740 71),Z4947,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1591 93),(R Z5619 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2544 121),Z6833,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4093,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z999 84),Z5212,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1900 102),(R Z5805 u107 107),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2854,Z7471,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z367 71),Z4299,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,Z5314,Z1182,Z1182⟩,⟨(R u57 Z2100 57),Z5998,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3034 57),(R (R Z7828 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4643,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u84 Z1422 84),Z5417,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2409,(R (R Z6646 u52 52) u116 116),Z2409,Z2409⟩,Z3428⟩,⟨⟨Z787,(R Z4982 u107 107),Z787,Z787⟩,⟨(R Z1653 u94 94),Z5636,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2611,(R (R Z6867 u52 52) u116 116),Z2611,Z2611⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4117,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1051 93),Z5244,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u102 Z1969 102),Z5827,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2875,(R (R Z7630 u52 52) u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z430 65),Z4356,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1223,Z5348,Z1223,Z1223⟩,⟨Z2177,Z6114,Z2177,Z2177⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u93 Z635 93),Z4703,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u76 Z1439 76),(R Z5478 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2451,Z6727,Z2451,Z2451⟩,Z3500⟩,⟨⟨Z811,Z5019,Z811,Z811⟩,⟨(R u65 Z1704 65),Z5652,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,(R (R Z6980 u52 52) u116 116),Z2665,Z2665⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z5024 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1726 36),(R Z5757 u107 107),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7019,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z286 102),Z4191,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1064 93),Z5270,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5833,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7671 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z460,(R Z4434 u107 107),Z460,Z460⟩,⟨Z1228,Z5374,Z1228,Z1228⟩,⟨Z2196,Z6142,Z2196,Z2196⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z653,Z4711,Z653,Z653⟩,⟨(R u93 Z1490 93),Z5486,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2461,(R (R Z6746 u52 52) u116 116),Z2461,Z2461⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z892 84),Z5041,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1791,Z5774,Z1791,Z1791⟩,⟨(R u126 Z2800 126),(R (R Z7170 u52 52) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4238,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,Z5286,Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z5850,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),(R Z7751 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z483,Z4563,Z483,Z483⟩,⟨(R u30 Z1294 30),Z5390,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u36 Z2259 36),Z6354,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3325⟩,⟨⟨(R u7 Z707 7),Z4933,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1574 u29 29),(R Z5608 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2507,(R (R Z6804 u52 52) u116 116),Z2507,Z2507⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4055,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,Z5198,Z917,Z917⟩,⟨(R u36 Z1836 36),(R Z5792 u107 107),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2831,(R (R Z7421 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z339 7),Z4283,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z5302,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z2071 102),Z5869,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7809,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4610 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1366 u28 28),Z5406,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6554 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3385⟩,⟨⟨(R u71 Z749 71),Z4953,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1598,(R Z5624 u107 107),Z1598,Z1598⟩,⟨Z2556,(R Z6844 u28 28),Z2556,Z2556⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4098,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1008 84),Z5218,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1914,(R Z5812 u107 107),Z1914,Z1914⟩,⟨Z2860,Z7549,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z389 1),Z4307,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),Z5321,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2126 121),Z6018,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3057 121),Z7837,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z595 76),Z4666,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5438,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2426,(R (R Z6694 u52 52) u116 116),Z2426,Z2426⟩,Z3446⟩,⟨⟨(R u76 Z795 76),Z4987,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u1 Z1663 1),Z5641,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),Z6878,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z5029,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1744 102),Z5762,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2745 u61 61),(R (R Z7034 u52 52) u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z290,Z4214,Z290,Z290⟩,⟨Z1077,Z5274,Z1077,Z1077⟩,⟨(R u7 Z1987 7),Z5837,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2914,(R (R Z7725 u52 52) u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z467 76),Z4443,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1250 57),Z5378,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2212,Z6206,Z2212,Z2212⟩,Z3254⟩,⟨⟨Z663,Z4722,Z663,Z663⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5492,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6772,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z899,Z5046,Z899,Z899⟩,⟨(R (R Z1815 u100 100) u107 107),Z5778,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u126 Z2809 126),Z7269,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4247,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1121,Z5290,Z1121,Z1121⟩,⟨Z2030,Z5855,Z2030,Z2030⟩,⟨(R u121 Z2952 121),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z491,Z4571,Z491,Z491⟩,⟨(R Z1336 u94 94),Z5394,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u76 Z2287 76),Z6386,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3339⟩,⟨⟨(R u7 Z716 7),Z4937,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1582 93),Z5612,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2516 57),Z6813,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4062,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),Z5202,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,(R Z5796 u107 107),Z1871,Z1871⟩,⟨Z2836,(R Z7446 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z343 7),Z4291,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),Z5306,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨(R u57 Z3021 57),(R (R Z7815 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4618 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1388,Z5410,Z1388,Z1388⟩,⟨(R Z2347 u125 125),(R (R Z6594 u52 52) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3413⟩,⟨⟨Z768,Z4959,Z768,Z768⟩,⟨(R u30 Z1609 30),Z5628,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6854 u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4105,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5237,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1954 102),Z5819,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2865,Z7607,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z404 1),Z4330,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1213 84),Z5326,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2151,Z6046,Z2151,Z2151⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7851 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z599,Z4682,Z599,Z599⟩,⟨(R u76 Z1432 76),(R Z5464 u107 107),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2435,Z6715,Z2435,Z2435⟩,Z3469⟩,⟨⟨Z799,(R Z5012 u107 107),Z799,Z799⟩,⟨(R u65 Z1692 65),Z5645,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,(R (R Z6899 u52 52) u116 116),Z2656,Z2656⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z5033,Z864,Z864⟩,⟨(R u102 Z1757 102),Z5766,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2757,(R Z7132 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z294,Z4222,Z294,Z294⟩,⟨Z1082,(R Z5278 u107 107),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z5842,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2928 u128 128),(R (R (R Z7739 u28 28) u52 52) u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z473,Z4451,Z473,Z473⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5382 u107 107),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u36 Z2244 36),Z6246,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z680,Z4922,Z680,Z680⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5496,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2487,Z6781,Z2487,Z2487⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z904 84),Z5051,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1820 36),Z5782,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u126 Z2816 126),(R (R Z7285 u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4263,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1128 u94 94),Z5294,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u36 Z2047 36),Z5860,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2957 121),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4583,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1340 u94 94),Z5398,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2310,Z6450,Z2310,Z2310⟩,Z3353⟩,⟨⟨(R u7 Z725 7),Z4944,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1588,Z5616,Z1588,Z1588⟩,⟨(R u121 Z2538 121),Z6823,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4086 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z5206,Z969,Z969⟩,⟨(R Z1894 u38 38),(R Z5801 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2851,Z7464,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z363 71),Z4296,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),Z5310,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z5986,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),(R (R Z7825 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4634,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1392,Z5414,Z1392,Z1392⟩,⟨Z2406,Z6634,Z2406,Z2406⟩,Z3424⟩,⟨⟨(R Z780 u12 12),Z4964,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1638,Z5632,Z1638,Z1638⟩,⟨(R Z2607 u116 116),Z6864,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4110,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,Z5241,Z1023,Z1023⟩,⟨(R u102 Z1962 102),Z5824,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2872,Z7618,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z422 65),Z4350,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),Z5345,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6074,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨Z629,Z4698,Z629,Z629⟩,⟨(R u76 Z1436 76),(R Z5475 u107 107),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2448 u107 107),Z6723,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3475⟩,⟨⟨(R u76 Z803 76),Z5016,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1700 65),Z5649,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),Z6935,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,Z5037,Z883,Z883⟩,⟨(R u36 Z1767 36),Z5770,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R Z2767 u125 125),(R (R Z7156 u52 52) u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4229,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1099 u54 54),(R Z5282 u107 107),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2012 71),Z5846,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2940 57),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4463,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5386 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u36 Z2250 36),Z6294,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3317⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4929,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1553,Z5503,Z1553,Z1553⟩,⟨(R (R Z2503 u110 110) u128 128),Z6787,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3947,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,Z5055,Z908,Z908⟩,⟨(R u36 Z1827 36),Z5786,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2827,(R Z7355 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z335 7),Z4276,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z5298,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z2058 102),Z5865,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7790,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4600 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1362 u28 28),Z5402,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6506,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3373⟩,⟨⟨(R u71 Z742 71),Z4948,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1592 93),(R Z5620 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2547 121),(R (R Z6837 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4094,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1001 84),(R Z5213 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1902 102),(R Z5806 u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2855,(R (R Z7472 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z368 71),Z4300,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1191,Z5317,Z1191,Z1191⟩,⟨(R u57 Z2102 57),Z6002,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3045 121),Z7829,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4646,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u76 Z1423 76),Z5433,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2411,(R (R Z6666 u52 52) u116 116),Z2411,Z2411⟩,Z3430⟩,⟨⟨Z788,Z4983,Z788,Z788⟩,⟨(R (R Z1654 u94 94) u128 128),Z5637,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2612 u116 116),Z6868,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3763⟩⟩,⟨⟨⟨Z247,Z4118,Z247,Z247⟩,⟨Z1053,Z5245,Z1053,Z1053⟩,⟨(R (R u102 Z1971 102) u110 110),Z5828,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2876,(R (R Z7641 u52 52) u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z431 65),Z4363,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1224,Z5349,Z1224,Z1224⟩,⟨(R Z2183 u110 110),Z6122,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u93 Z641 93),Z4704,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5479 u107 107),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2452 u107 107),Z6728,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3501⟩,⟨⟨(R u1 Z814 1),Z5020,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R Z5753 u107 107),Z1706,Z1706⟩,⟨Z2719,(R Z6994 u28 28),Z2719,Z2719⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3828,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z5025 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1727 36),(R Z5758 u107 107),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7020 u52 52) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z287,Z4202,Z287,Z287⟩,⟨(R u93 Z1067 93),Z5271,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1981 7),Z5834,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7690 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4435 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1232,Z5375,Z1232,Z1232⟩,⟨Z2198,Z6154,Z2198,Z2198⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u30 Z655 30),Z4714,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5489,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2463,Z6757,Z2463,Z2463⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z894 84),Z5043,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1803,Z5775,Z1803,Z1803⟩,⟨(R u126 Z2803 126),Z7194,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4239,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1112,Z5287,Z1112,Z1112⟩,⟨(R u71 Z2021 71),Z5851,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7752 u28 28) u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z484,Z4564,Z484,Z484⟩,⟨(R u30 Z1305 30),Z5391,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2280,Z6358,Z2280,Z2280⟩,Z3326⟩,⟨⟨(R u7 Z710 7),Z4934,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1577 u29 29),Z5609,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u57 Z2509 57),Z6810,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4057,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z928,(R Z5199 u107 107),Z928,Z928⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5793 u107 107),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2832,(R (R Z7432 u52 52) u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z340 7),Z4286,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),Z5303,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z2072 102),Z5870,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3018,(R (R Z7810 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z580 76),(R Z4612 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1372,Z5407,Z1372,Z1372⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6558 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3386⟩,⟨⟨(R u71 Z751 71),Z4956,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1604,Z5625,Z1604,Z1604⟩,⟨Z2560,(R Z6845 u28 28),Z2560,Z2560⟩,Z3733⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4099,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1010 84),Z5219,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1923,(R Z5814 u107 107),Z1923,Z1923⟩,⟨Z2862,(R (R Z7559 u52 52) u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u1 Z392 1),Z4310,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),Z5323,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2128 121),(R (R Z6022 u52 52) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),(R (R Z7844 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z596 76),Z4667,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u84 Z1429 84),Z5439,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2429,(R (R Z6702 u52 52) u116 116),Z2429,Z2429⟩,Z3447⟩,⟨⟨(R u76 Z796 76),Z4988,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1666 1),Z5642,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),(R (R Z6879 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z5030,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,Z5763,Z1746,Z1746⟩,⟨Z2748,Z7077,Z2748,Z2748⟩⟩,⟨⟨(R u102 Z291 102),Z4215,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u30 Z1078 30),Z5275,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1990 7),Z5839,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2920,Z7731,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z469 76),Z4447,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1251 57),Z5379,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2213,Z6222,Z2213,Z2213⟩,Z3256⟩,⟨⟨(R u30 Z664 30),Z4723,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5493,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6773,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z901 84),Z5047,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5779,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7273,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4255,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1124 u94 94),Z5291,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u36 Z2035 36),Z5856,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2953 121),(R Z7763 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z493,Z4574,Z493,Z493⟩,⟨(R Z1337 u94 94),Z5395,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z6394 u52 52) u116 116),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3341⟩,⟨⟨(R u7 Z719 7),Z4939,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1583 93),Z5613,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u57 Z2518 57),(R (R Z6816 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z950 84),Z5203,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1885,(R Z5797 u107 107),Z1885,Z1885⟩,⟨Z2839,Z7458,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z344 7),Z4292,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),Z5307,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z5970,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),(R (R Z7817 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4619 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1389,Z5411,Z1389,Z1389⟩,⟨Z2401,Z6602,Z2401,Z2401⟩,Z3415⟩,⟨⟨Z774,Z4960,Z774,Z774⟩,⟨Z1614,Z5629,Z1614,Z1614⟩,⟨(R (R Z2584 u52 52) u58 58),Z6857,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4106,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5238 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1956 102),Z5820,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2866,Z7614,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z415 65),(R Z4334 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1215 84),Z5342,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6054,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z620 u29 29),Z4683,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1433,Z5469,Z1433,Z1433⟩,⟨Z2437,Z6716,Z2437,Z2437⟩,Z3470⟩,⟨⟨Z800,Z5013,Z800,Z800⟩,⟨(R u65 Z1694 65),Z5646,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6909,Z2658,Z2658⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z871,Z5034,Z871,Z871⟩,⟨Z1758,Z5767,Z1758,Z1758⟩,⟨Z2758,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z306 7),Z4223,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 Z1087 30),(R Z5279 u107 107),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1997 7),Z5843,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7741 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z476,Z4455,Z476,Z476⟩,⟨(R u121 Z1270 121),(R Z5383 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,Z6258,Z2245,Z2245⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z683,Z4924,Z683,Z683⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5500,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2489,Z6782,Z2489,Z2489⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),Z5052,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1822 36),Z5783,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7286,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4264,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),Z5295,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2048 36),Z5861,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2961 121),(R Z7767 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4594 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1341,Z5399,Z1341,Z1341⟩,⟨(R (R Z2316 u46 46) u61 61),Z6478,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3355⟩,⟨⟨(R u71 Z733 71),Z4945,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1589,(R Z5617 u107 107),Z1589,Z1589⟩,⟨(R u121 Z2541 121),(R (R Z6827 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4089,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),Z5207,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1898 102),(R Z5802 u107 107),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2852,Z7465,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z364 71),Z4297,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),Z5311,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),(R Z5990 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3032 57),Z7826,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4635,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1393,Z5415,Z1393,Z1393⟩,⟨Z2407,Z6638,Z2407,Z2407⟩,Z3425⟩,⟨⟨(R Z783 u12 12),Z4965,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1640,Z5633,Z1640,Z1640⟩,⟨(R Z2608 u116 116),Z6865,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4114,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1044 u29 29),Z5242,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z1963 102),Z5825,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2873,Z7624,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z424 65),Z4351,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1221 84),Z5346,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6094 u52 52) u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u93 Z631 93),Z4699,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5476 u107 107),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2449 u107 107),Z6724,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3491⟩,⟨⟨Z804,Z5017,Z804,Z804⟩,⟨(R u65 Z1701 65),Z5650,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),Z6943,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z884,Z5038,Z884,Z884⟩,⟨(R u36 Z1768 36),Z5771,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R Z2769 u125 125),Z7164,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4231,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,(R Z5283 u107 107),Z1103,Z1103⟩,⟨(R u71 Z2013 71),Z5847,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2941 57),(R Z7748 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z480 76),Z4467,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5387 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u36 Z2253 36),Z6322,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3319⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4930,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1560,Z5504,Z1560,Z1560⟩,⟨(R (R Z2504 u110 110) u128 128),Z6788,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3955,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,Z5056,Z909,Z909⟩,⟨(R u36 Z1829 36),Z5787,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2828,(R Z7356 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z336 7),(R Z4277 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z5299,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2059 102),Z5866,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7800,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4602 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1363 u28 28),Z5403,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2321 u61 61),Z6514,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3375⟩,⟨⟨(R u71 Z745 71),Z4949,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1594 93),(R Z5621 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2548 121),(R Z6840 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4095,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),Z5214,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1903 102),(R Z5808 u107 107),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2856,(R (R Z7481 u52 52) u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z369 71),Z4303,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1197,(R Z5318 u107 107),Z1197,Z1197⟩,⟨(R u121 Z2115 121),Z6006,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),(R (R Z7830 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4654,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u84 Z1425 84),(R Z5434 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2413,Z6674,Z2413,Z2413⟩,Z3441⟩,⟨⟨(R u76 Z790 76),Z4984,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5638,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2613,Z6870,Z2613,Z2613⟩,Z3775⟩⟩,⟨⟨⟨Z268,Z4119,Z268,Z268⟩,⟨(R u93 Z1054 93),Z5246,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5830,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2877,(R Z7645 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z440,Z4429,Z440,Z440⟩,⟨(R u84 Z1225 84),Z5350,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2185 u110 110),Z6126,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u93 Z644 93),Z4706,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1484 93),(R Z5480 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2453 u107 107),(R (R Z6729 u52 52) u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3505⟩,⟨⟨(R u1 Z817 1),(R Z5021 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R Z5754 u107 107),Z1712,Z1712⟩,⟨Z2731,(R Z6995 u28 28),Z2731,Z2731⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z5026 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1732,(R Z5759 u107 107),Z1732,Z1732⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7029 u52 52) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z288 102),Z4203,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1072,Z5272,Z1072,Z1072⟩,⟨(R u7 Z1984 7),Z5835,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7715,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4438,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1235,Z5376,Z1235,Z1235⟩,⟨Z2207,(R (R Z6162 u52 52) u116 116),Z2207,Z2207⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z657,Z4715,Z657,Z657⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5490,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2472,(R (R Z6762 u52 52) u116 116),Z2472,Z2472⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z895,Z5044,Z895,Z895⟩,⟨(R (R Z1813 u100 100) u107 107),Z5776,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7250 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4243,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,Z5288,Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z5852,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z485,Z4567,Z485,Z485⟩,⟨(R (R Z1312 u28 28) u58 58),Z5392,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u76 Z2281 76),Z6370,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3335⟩,⟨⟨(R u7 Z713 7),Z4935,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1580 93),Z5610,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2512 57),Z6811,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4058,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z932,Z5200,Z932,Z932⟩,⟨(R (R u36 Z1843 36) u52 52),(R Z5794 u107 107),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨Z2833,Z7437,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z341 7),Z4288,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),Z5304,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2076,Z5871,Z2076,Z2076⟩,⟨(R u57 Z3019 57),Z7812,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4614 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1379,Z5408,Z1379,Z1379⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R (R Z6562 u28 28) u52 52) u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3388⟩,⟨⟨Z754,(R Z4957 u107 107),Z754,Z754⟩,⟨Z1606,Z5626,Z1606,Z1606⟩,⟨Z2570,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2570,Z2570⟩,Z3735⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4102,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1013 84),Z5220,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1951 102),(R Z5816 u107 107),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2863,(R Z7590 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z395 1),Z4311,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1210,Z5324,Z1210,Z1210⟩,⟨(R Z2131 u107 107),Z6038,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3069 u107 107),Z7847,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u76 Z597 76),Z4675,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u76 Z1430 76),Z5441,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2430,Z6706,Z2430,Z2430⟩,Z3452⟩,⟨⟨(R u76 Z797 76),Z4989,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1672 1),Z5643,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2637 u52 52),(R (R Z6881 u52 52) u116 116),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z5031,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1755 102),Z5764,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2749,Z7079,Z2749,Z2749⟩⟩,⟨⟨(R u102 Z292 102),(R Z4219 u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1079,Z5276,Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z5840,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7734 u28 28),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),Z4448,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1256 u29 29),Z5380,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2242,(R (R Z6226 u52 52) u116 116),Z2242,Z2242⟩,Z3257⟩,⟨⟨(R Z674 u46 46),Z4731,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5494,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6775,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z902 84),Z5048,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1817 u107 107),Z5780,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2813 126),Z7275,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4261,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1126 u94 94),Z5292,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u36 Z2036 36),Z5858,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2955 121),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z509,Z4575,Z509,Z509⟩,⟨Z1338,Z5396,Z1338,Z1338⟩,⟨Z2295,Z6438,Z2295,Z2295⟩,Z3351⟩,⟨⟨(R u7 Z722 7),Z4942,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1585,Z5614,Z1585,Z1585⟩,⟨(R u57 Z2525 57),Z6818,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3707⟩⟩,⟨⟨⟨Z88,Z4071,Z88,Z88⟩,⟨(R u84 Z952 84),Z5204,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1888,(R Z5798 u107 107),Z1888,Z1888⟩,⟨Z2849,(R (R Z7459 u52 52) u116 116),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z361 71),Z4294,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),Z5308,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z5974,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),(R (R Z7821 u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4627,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1390,Z5412,Z1390,Z1390⟩,⟨Z2402,Z6614,Z2402,Z2402⟩,Z3417⟩,⟨⟨Z778,Z4962,Z778,Z778⟩,⟨(R u30 Z1620 30),Z5630,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6861 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4107,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5239,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u102 Z1957 102),Z5821,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2868,Z7615,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z418 65),Z4342,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1217,(R Z5343 u107 107),Z1217,Z1217⟩,⟨(R (R Z2159 u46 46) u58 58),Z6058,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z621,Z4691,Z621,Z621⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5471,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2441,Z6718,Z2441,Z2441⟩,Z3471⟩,⟨⟨(R u76 Z801 76),Z5014,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1695 65),Z5647,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),Z6920,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z5035,Z873,Z873⟩,⟨(R Z1762 u100 100),Z5768,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2761,(R (R Z7150 u52 52) u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z314 7),Z4225,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R Z5280 u107 107),Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z5844,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7743 u28 28),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z477 76),Z4459,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1271 121),(R Z5384 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2247 36),Z6266,(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z689,Z4927,Z689,Z689⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5501,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2498,Z6784,Z2498,Z2498⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3911,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z906 84),Z5053,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1823 36),Z5784,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2825,(R (R Z7288 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),Z4274,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z5296,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2050,Z5862,Z2050,Z2050⟩,⟨(R u121 Z2962 121),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4596 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1355,Z5400,Z1355,Z1355⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6486 u52 52) u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3357⟩,⟨⟨(R u71 Z739 71),Z4946,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1590 93),(R Z5618 u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2542 121),Z6831,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4091,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z998 84),Z5209,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1899 102),(R Z5803 u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2853,(R (R Z7466 u52 52) u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z366 71),Z4298,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z5312,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),Z5994,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3033 57),Z7827,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4642,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1421,Z5416,Z1421,Z1421⟩,⟨Z2408,Z6642,Z2408,Z2408⟩,Z3427⟩,⟨⟨(R u76 Z785 76),Z4981,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1649,Z5634,Z1649,Z1649⟩,⟨(R Z2610 u116 116),Z6866,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4115,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,Z5243,Z1046,Z1046⟩,⟨(R u102 Z1966 102),Z5826,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2874,Z7626,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z427 65),Z4354,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1222,Z5347,Z1222,Z1222⟩,⟨Z2164,Z6110,Z2164,Z2164⟩,(R Z3120 u128 128)⟩,⟨⟨Z632,Z4702,Z632,Z632⟩,⟨(R u84 Z1438 84),(R Z5477 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2450 u107 107),Z6725,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3498⟩,⟨⟨Z808,Z5018,Z808,Z808⟩,⟨(R u65 Z1703 65),Z5651,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u116 116),(R (R Z6944 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z888 u20 20),Z5039,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1770 36),Z5772,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2770 u125 125),(R (R Z7165 u52 52) u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4235,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,(R Z5284 u107 107),Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z5848,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),(R Z7749 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4561,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1288,(R Z5388 u107 107),Z1288,Z1288⟩,⟨Z2254,Z6334,Z2254,Z2254⟩,Z3321⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4931,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1571,Z5505,Z1571,Z1571⟩,⟨(R Z2505 u128 128),Z6790,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3963,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z910,Z5193,Z910,Z910⟩,⟨(R u36 Z1831 36),Z5788,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2829,Z7380,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z337 7),(R Z4278 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z5300,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2064,Z5867,Z2064,Z2064⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7801 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4603 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1364 u28 28),Z5404,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,Z6518,Z2334,Z2334⟩,Z3382⟩,⟨⟨(R u71 Z746 71),Z4950,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1595 93),(R Z5622 u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2550 121),(R Z6841 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4096,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1004 84),Z5215,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1905 102),(R Z5810 u107 107),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2857,(R Z7528 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z370 71),Z4305,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1198,Z5319,Z1198,Z1198⟩,⟨(R u121 Z2117 121),Z6010,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),(R (R Z7832 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4655,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1426 76),Z5436,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2415,(R (R Z6682 u52 52) u116 116),Z2415,Z2415⟩,Z3443⟩,⟨⟨(R u76 Z791 76),Z4985,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5639,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2626,(R (R Z6872 u52 52) u116 116),Z2626,Z2626⟩,Z3776⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4189,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u93 Z1058 93),(R Z5268 u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5831,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2878,(R (R (R Z7650 u28 28) u52 52) u116 116),Z2878,Z2878⟩⟩,⟨⟨Z450,Z4431,Z450,Z450⟩,⟨(R u84 Z1226 84),Z5351,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2187 u110 110),Z6134,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3211⟩,⟨⟨Z647,Z4707,Z647,Z647⟩,⟨(R u93 Z1485 93),Z5482,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2454,(R Z6738 u28 28),Z2454,Z2454⟩,Z3519⟩,⟨⟨(R u1 Z823 1),(R Z5022 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1715 36),(R Z5755 u107 107),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2735,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2735,Z2735⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32035 ok32035)
