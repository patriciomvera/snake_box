import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s29905 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139650057429044) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 1117004869317263404) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314768067) (lf 1130491477466808342) (lf 129207314768067) (lf 129207314768067)) (node (lf 2056427) (lf 6493992586751244533782) (lf 2056427) (lf 2056427))) (node (node (lf 221195) (lf 136353669611531) (lf 221195) (lf 221195)) (node (lf 1351106279510458380) (lf 1117018063993864244) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1761367) (lf 76974940848136) (lf 1761367) (lf 1761367)) (node (lf 3375389) (lf 10335420442) (lf 3375389) (lf 3375389))) (node (node (lf 12013707411) (lf 139650056749080) (lf 12013707411) (lf 12013707411)) (node (lf 11363446580124630417428) (lf 1144031965579231290) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 15504023779) (lf 6272559594774731063308) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 7010528451209908797478) (lf 3391829) (lf 3391829))) (node (node (lf 837755303000948874) (lf 954848888547098652) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4228325409) (lf 8043744303011894837332) (lf 4228325409) (lf 4228325409)) (node (lf 1648378493627121710) (lf 8781559983183671934988) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 112159246352408) (lf 1071957873766760504) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 1204363) (lf 900822189384204346) (lf 1204363) (lf 1204363)) (node (lf 56628540137507) (lf 1144039661221216300) (lf 56628540137507) (lf 56628540137507)) (node (lf 1062970472097464516) (lf 1130496975696117792) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773386943) (lf 828744801788035094) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 95118293049477) (lf 1053967666190827620) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 1053952271081603126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1794139) (lf 7453160220494521352200) (lf 1794139) (lf 1794139)) (node (lf 3326247) (lf 101165807632416) (lf 3326247) (lf 3326247))) (node (node (lf 99516339626131) (lf 963880277192015896) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638441930791) (lf 1117004871196311624) (lf 34638441930791) (lf 34638441930791)) (node (lf 125909316706469) (lf 675616915288408076) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539291) (lf 91266445082662) (lf 3539291) (lf 3539291))) (node (node (lf 88521223397517) (lf 8043735265026314502172) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734143692867) (lf 1144042962440503380) (lf 46734143692867) (lf 46734143692867)) (node (lf 9372022478413690945710) (lf 7010483405318030360596) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 774704907143184412) (lf 13154189380) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 4630683653) (lf 954873081494143048) (lf 4630683653) (lf 4630683653)) (node (lf 12416491657) (lf 7822320306140008218676) (lf 12416491657) (lf 12416491657)) (node (lf 1513254010252525584) (lf 16845717546) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3211529) (lf 8191264178321450680342) (lf 3211529) (lf 3211529))) (node (node (lf 1433745) (lf 17047683079) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 1053959967663112246) (lf 11745452199) (lf 11745452199)) (node (lf 1810651) (lf 90169080578056) (lf 1810651) (lf 1810651)) (node (lf 3506485) (lf 999887085186564128) (lf 3506485) (lf 3506485))) (node (node (lf 47832447000599) (lf 136353669611544) (lf 47832447000599) (lf 47832447000599)) (node (lf 32439015923739) (lf 8486484168583169130568) (lf 32439015923739) (lf 32439015923739)) (node (lf 135255904018598) (lf 90169349013516) (lf 135255904018598) (lf 135255904018598)) (node (lf 3506539) (lf 130853293113386) (lf 3506539) (lf 3506539))) (node (node (lf 8117414155484147122316) (lf 1144042958682406940) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111478853765) (lf 139654621511770) (lf 117111478853765) (lf 117111478853765)) (node (lf 2007267) (lf 7453313349478921994260) (lf 2007267) (lf 2007267)) (lf 837764092583575563))) (node (node (node (lf 1122439) (lf 1026932874287022156) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 8043735278220454035508) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698569923) (lf 138001460625470) (lf 14698569923) (lf 14698569923)) (node (lf 3195157) (lf 6494019610548032061466) (lf 3195157) (lf 3195157))) (node (node (lf 3288604689) (lf 954857684640038936) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 139653681070134) (lf 3691421747) (lf 3691421747)) (node (lf 17114587355) (lf 107761266884616) (lf 17114587355) (lf 17114587355)) (node (lf 3522881) (lf 828752496758816804) (lf 3522881) (lf 3522881))) (node (node (lf 31338296188937) (lf 7379472334386467536924) (lf 31338296188937) (lf 31338296188937)) (node (lf 12685107381) (lf 8634031101774372962380) (lf 12685107381) (lf 12685107381)) (node (lf 9224444023324234498250) (lf 101164465455116) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3383707) (lf 7453340390867895566392) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 136350985011244) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 1130514566271811592) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007253) (lf 909808495569223700) (lf 2007253) (lf 2007253)) (lf 900818886352863243)))) (node (node (node (node (lf 286731) (lf 112159514787894) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 8634031084182186917932) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058123378647646346) (lf 16845553686) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2056413) (lf 91269531746326) (lf 2056413) (lf 2056413))) (node (node (lf 1269899) (lf 1035945571368353878) (lf 1269899) (lf 1269899)) (node (lf 103915728511147) (lf 1117021362528796724) (lf 103915728511147) (lf 103915728511147)) (node (lf 14967038103) (lf 5903624711100845686792) (lf 14967038103) (lf 14967038103)) (node (lf 3522845) (lf 909811794104107034) (lf 3522845) (lf 3522845))) (node (node (lf 14161207443) (lf 126450682740760) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 1144039662160740410) (lf 101716973740181) (lf 101716973740181)) (node (lf 15772475619) (lf 81373255860236) (lf 15772475619) (lf 15772475619)) (node (lf 3539285) (lf 101166210285606) (lf 3539285) (lf 3539285))) (node (node (lf 981886983751221386) (lf 139648446152732) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 3825606689) (lf 1144031967324061780) (lf 3825606689) (lf 3825606689)) (node (lf 16040943791) (lf 6789077440436839301140) (lf 16040943791) (lf 16040943791)) (node (lf 116557561364504) (lf 882809987549134910) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 1597587) (lf 981886982677020730) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 139654621134892) (lf 11745419427) (lf 11745419427)) (node (lf 1062970472097415308) (lf 137999447359520) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1148555359906676926) (lf 855766397941694486) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7527046280383705464964) (lf 136354743804004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 963882476215304246) (lf 3288719403) (lf 3288719403)) (node (lf 1558297154224209946) (lf 7231817306008113594376) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260715) (lf 855771895499833376) (lf 3260715) (lf 3260715))) (node (node (lf 117108525670533) (lf 1053952271081603096) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 8412670170690432434248) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003074083391570215076) (lf 7010456379322219577356) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3514795) (lf 7453277332776530870314) (lf 3514795) (lf 3514795))) (node (node (lf 103914386186381) (lf 1117009266290098204) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042054213) (lf 1144034166481567830) (lf 55531042054213) (lf 55531042054213)) (node (lf 15973843120) (lf 720657311219318804) (lf 15973843120) (lf 15973843120)) (node (lf 954848888546885643) (lf 999906876395864132) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 11074084997) (lf 1026930672914726923) (lf 11074084997) (lf 11074084997)) (node (lf 96768164659336) (lf 8486403092794760036404) (lf 96768164659336) (lf 96768164659336)) (node (lf 5839167571) (lf 1130507971886301232) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 999881587628425238) (lf 3178765) (lf 3178765))) (node (node (lf 1433735) (lf 774704900767711256) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 1035947767908483126) (lf 16040452263) (lf 16040452263)) (node (lf 1810645) (lf 93467615510536) (lf 1810645) (lf 1810645)) (node (lf 3424567) (lf 7010528450110397169700) (lf 3424567) (lf 3424567))) (node (node (lf 10134634630) (lf 136353803845656) (lf 10134634630) (lf 10134634630)) (node (lf 1414162721943142426) (lf 8634103157169387765832) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1925227) (lf 6789167508031340363788) (lf 1925227) (lf 1925227)) (node (lf 3482023) (lf 101166881374256) (lf 3482023) (lf 3482023))) (node (node (lf 6375612447) (lf 7527082324569524437036) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 1144042963514245220) (lf 125907840311429) (lf 125907840311429)) (node (lf 2023651) (lf 7231979442191768993812) (lf 2023651) (lf 2023651)) (lf 963864887586111532))) (node (node (node (lf 40133852209157) (lf 1053954470104891403) (lf 40133852209157) (lf 40133852209157)) (node (lf 129205167022243) (lf 1117009267900710964) (lf 129205167022243) (lf 129205167022243)) (node (lf 46734814781461) (lf 16845979722) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227927) (lf 7453277323980437848090) (lf 3227927) (lf 3227927))) (node (node (lf 10805715085) (lf 1053936877918584856) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 7896107285733515526202) (lf 3959873587) (lf 3959873587)) (node (lf 140202699612375) (lf 111059801817096) (lf 140202699612375) (lf 140202699612375)) (node (lf 3342667) (lf 7453340379872779288612) (lf 3342667) (lf 3342667))) (node (node (lf 1269787) (lf 1116987276057215004) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 1144031966787190860) (lf 12685058205) (lf 12685058205)) (node (lf 9224444022773874507946) (lf 7231979437793722482700) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 85770966892568) (lf 107764488110136) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 11208532131) (lf 1144016571476688940) (lf 11208532131) (lf 11208532131)) (node (lf 50032947060803) (lf 1130507969470382092) (lf 50032947060803) (lf 50032947060803)) (node (lf 7986798647) (lf 84672461881366) (lf 7986798647) (lf 7986798647)) (lf 954862082686615563)))) (node (node (node (node (lf 1138821) (lf 125351036895243) (lf 1138821) (lf 1138821)) (node (lf 15369347237) (lf 1117010366875484204) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921869) (lf 1130507970409906202) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007229) (lf 7010528442413815775254) (lf 2007229) (lf 2007229))) (node (node (lf 42334217805837) (lf 1035947767908483083) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 1053944574500094006) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761481) (lf 7453151213295266594824) (lf 1761481) (lf 1761481)) (node (lf 3277089) (lf 90170691190816) (lf 3277089) (lf 3277089))) (node (node (lf 46730922074131) (lf 954865381221548056) (lf 46730922074131) (lf 46730922074131)) (node (lf 103916265447573) (lf 1144042960695672890) (lf 103916265447573) (lf 103916265447573)) (node (lf 15772442787) (lf 5903633720499123699724) (lf 15772442787) (lf 15772442787)) (node (lf 3473751) (lf 7453340380972290916390) (lf 3473751) (lf 3473751))) (node (node (lf 15944730714125) (lf 7822320292945868685340) (lf 15944730714125) (lf 15944730714125)) (node (lf 11880144581317376901187) (lf 1144034166347350100) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 17114718415) (lf 675621313334919188) (lf 17114718415) (lf 17114718415)) (node (lf 126453166161944) (lf 12751536190) (lf 126453166161944) (lf 126453166161944)))) (node (node (node (lf 872488965) (lf 1035930178205564986) (lf 872488965) (lf 872488965)) (node (lf 11879637157) (lf 1053941275965177908) (lf 11879637157) (lf 11879637157)) (node (lf 7449747535) (lf 16845668388) (lf 7449747535) (lf 7449747535)) (node (lf 3227907) (lf 7453367393773962166294) (lf 3227907) (lf 3227907))) (node (node (lf 253969) (lf 1053968765970890854) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 139651667558454) (lf 4228243499) (lf 4228243499)) (node (lf 122610245066955) (lf 693629116385280008) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506477) (lf 111061412429856) (lf 3506477) (lf 3506477))) (node (node (lf 954848892909928580) (lf 963882476215304216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655861) (lf 1144030867007111240) (lf 3825655861) (lf 3825655861)) (node (lf 61029942616103) (lf 6789122472035066576908) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506533) (lf 7231979454286396899370) (lf 3506533) (lf 3506533))) (node (node (lf 103914654638221) (lf 1144031963565965340) (lf 103914654638221) (lf 103914654638221)) (node (lf 125907571876035) (lf 1117021364810498134) (lf 125907571876035) (lf 125907571876035)) (node (lf 974931) (lf 7453223277486374420500) (lf 974931) (lf 974931)) (node (lf 1035913683047514123) (lf 130855440597066) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 13221601413) (lf 1053952273296474184) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 7822338320538517733428) (lf 1400875) (lf 1400875)) (node (lf 6107586627) (lf 16443179064) (lf 6107586627) (lf 6107586627)) (node (lf 3293453) (lf 7010483408616565243930) (lf 3293453) (lf 3293453))) (node (node (lf 1187857) (lf 1026906483658555416) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 1035953265466703926) (lf 11879702701) (lf 11879702701)) (node (lf 14832803997) (lf 101164197019656) (lf 14832803997) (lf 14832803997)) (node (lf 3440955) (lf 6789194542823244169252) (lf 3440955) (lf 3440955))) (node (node (lf 13745439023113) (lf 139652607197208) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276715) (lf 1117019164847685704) (lf 105015911276715) (lf 105015911276715)) (node (lf 1630363545428901930) (lf 765688909446594572) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3473779) (lf 855780693203468336) (lf 3473779) (lf 3473779))) (node (node (lf 4228112407) (lf 1116991675177533484) (lf 4228112407) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 139654621642858) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056403) (lf 7453367392674450538516) (lf 2056403) (lf 2056403)) (lf 1035922481624170540))) (node (node (node (lf 9740205138888510980100) (lf 963886874261880843) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913990596238000266) (lf 1117010367412355124) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1531270608053633044) (lf 2056296) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3490073) (lf 104463939911706) (lf 3490073) (lf 3490073))) (node (node (lf 11879587985) (lf 918833285130780696) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 8633977048683239768122) (lf 12148170899) (lf 12148170899)) (node (lf 1826977) (lf 130851011411976) (lf 1826977) (lf 1826977)) (node (lf 3490125) (lf 11006509092) (lf 3490125) (lf 3490125))) (node (node (lf 32437673615379) (lf 8043591149838238384156) (lf 32437673615379) (lf 32437673615379)) (node (lf 4228341815) (lf 8486529206778466173004) (lf 4228341815) (lf 4228341815)) (node (lf 15906726061) (lf 7453367388276404027404) (lf 15906726061) (lf 15906726061)) (node (lf 94560952975371) (lf 12348686392) (lf 94560952975371) (lf 94560952975371))) (node (node (lf 12013854883) (lf 8043681230626878980140) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 137998105182220) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130775) (lf 6789122477532624715798) (lf 16712130775) (lf 16712130775)) (lf 981883680853491723)))) (node (node (node (node (lf 1138823) (lf 128652189450294) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 1117012565898772524) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713566560397) (lf 137999044706330) (lf 112713566560397) (lf 112713566560397)) (node (lf 1126034063100707004) (lf 7010591492808599076886) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 86321394720901) (lf 136354072313867) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739076749) (lf 954873077803057206) (lf 130303739076749) (lf 130303739076749)) (node (lf 2040021) (lf 6789077433839769534472) (lf 2040021) (lf 2040021)) (node (lf 3211559) (lf 747685506053357600) (lf 3211559) (lf 3211559))) (node (node (lf 46732801155093) (lf 136351924568088) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 8043699260418551283784) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1603338648727339076) (lf 7010438364923710062604) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391835) (lf 11140726822) (lf 3391835) (lf 3391835))) (node (node (lf 1279039888305635340) (lf 1144024266984456220) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161633475) (lf 1144039663905570900) (lf 14161633475) (lf 14161633475)) (node (lf 131407411994799) (lf 7453178241490100633620) (lf 131407411994799) (lf 131407411994799)) (node (lf 16643194891) (lf 8781560010671462629438) (lf 16643194891) (lf 16643194891)))) (node (node (node (lf 1409392645) (lf 139650459451403) (lf 1409392645) (lf 1409392645)) (node (lf 11879637129) (lf 8043618184630142189620) (lf 11879637129) (lf 11879637129)) (node (lf 16040714443) (lf 16845684774) (lf 16040714443) (lf 16040714443)) (node (lf 3514795) (lf 10066984982) (lf 3514795) (lf 3514795))) (node (node (lf 647199) (lf 139653412601867) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 1053958868151468086) (lf 11879702699) (lf 11879702699)) (node (lf 9224371956933029675162) (lf 7453205256490795139080) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375413) (lf 909815091028377632) (lf 3375413) (lf 3375413))) (node (node (lf 954862087519248516) (lf 981901273039798296) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16711622837) (lf 8634040106774604464200) (lf 16711622837) (lf 16711622837)) (node (lf 135255904018658) (lf 7453205258689818394636) (lf 135255904018658) (lf 135255904018658)) (node (lf 3309929) (lf 7453367404769078444074) (lf 3309929) (lf 3309929))) (node (node (lf 6936696433977169445004) (lf 1144039660147474460) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 117111747322053) (lf 8634112174264247173210) (lf 117111747322053) (lf 117111747322053)) (node (lf 679987) (lf 7453277320681902964756) (lf 679987) (lf 679987)) (node (lf 139648445939723) (lf 111057654382666) (lf 139648445939723) (lf 139648445939723)))) (node (node (node (lf 1105927) (lf 139651399606344) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 8633995059783214399540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 1130511271360757822) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 90170288537626) (lf 3244303) (lf 3244303))) (node (node (lf 5435957261) (lf 139648445939736) (lf 5435957261) (lf 5435957261)) (node (lf 1450157) (lf 1053968763756265526) (lf 1450157) (lf 1450157)) (node (lf 1576312102422429726) (lf 104462731952136) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3211583) (lf 7010591500505180471332) (lf 3211583) (lf 3211583))) (node (node (lf 31337759301641) (lf 139653412601880) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150620029082) (lf 139654621364296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407411962059) (lf 7453277316283856453644) (lf 131407411962059) (lf 131407411962059)) (node (lf 3449251) (lf 11812012080) (lf 3449251) (lf 3449251))) (node (node (lf 2214830105) (lf 954857684640120876) (lf 2214830105) (lf 2214830105)) (node (lf 1646665) (lf 1130507969201946632) (lf 1646665) (lf 1646665)) (node (lf 1728691) (lf 9932767252) (lf 1728691) (lf 1728691)) (lf 136350985707564))) (node (node (node (lf 13490069641) (lf 1035944469373550603) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131661) (lf 8634058110177997701172) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832803989) (lf 134703731245130) (lf 14832803989) (lf 14832803989)) (node (lf 3244315) (lf 7453367395972985421850) (lf 3244315) (lf 3244315))) (node (node (lf 1812111379) (lf 1026919677798285336) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 1144026468021010490) (lf 1482805) (lf 1482805)) (node (lf 6913040483) (lf 8781559980984648679432) (lf 6913040483) (lf 6913040483)) (node (lf 3244369) (lf 909817291662245924) (lf 3244369) (lf 3244369))) (node (node (lf 102814874558611) (lf 1116991674103791644) (lf 102814874558611) (lf 102814874558611)) (node (lf 17047216314) (lf 1117019165116121164) (lf 17047216314) (lf 17047216314)) (node (lf 15906676941) (lf 9396092940) (lf 15906676941) (lf 15906676941)) (node (lf 3624075275) (lf 8191264197013148352568) (lf 3624075275) (lf 3624075275))) (node (node (lf 8338730055520019054755) (lf 7822338316140471222316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 1130507970007253012) (lf 120410282221763) (lf 120410282221763)) (node (lf 1144050661371723990) (lf 7453205264187376533526) (lf 1144050661371723990) (lf 1144050661371723990)) (lf 1053941278180196404))))) (node (node (node (node (node (lf 155653) (lf 139650056749067) (lf 155653) (lf 155653)) (node (lf 10773348927598900822020) (lf 1144026467081486380) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8043708269824413548682) (lf 1130494776001740822) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056411) (lf 6789140491931134230550) (lf 2056411) (lf 2056411))) (node (node (lf 352267) (lf 136353670062164) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 1144039661758087220) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1540295950055694418) (lf 7453115184498247565320) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3440925) (lf 10335617050) (lf 3440925) (lf 3440925))) (node (node (lf 14161191059) (lf 109955995058200) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 1117012566838296634) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15772459235) (lf 6493920523659648335884) (lf 15772459235) (lf 15772459235)) (node (lf 3424597) (lf 93469628776486) (lf 3424597) (lf 3424597))) (node (node (lf 981870491076804746) (lf 981870486713974812) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4228259873) (lf 8412679184486756958292) (lf 4228259873) (lf 4228259873)) (node (lf 16040943847) (lf 76972793921548) (lf 16040943847) (lf 16040943847)) (node (lf 112159514787864) (lf 107764890763326) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 1335435) (lf 954865381221548043) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 1117019162968637484) (lf 56628540203047) (lf 56628540203047)) (node (lf 990904631520952460) (lf 1130507970812559392) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1148555360443678942) (lf 7231979443291280621590) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 112711552966797) (lf 1053967664244621323) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 136352864206902) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232909840411) (lf 675614716265152520) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 7453313356075991760928) (lf 3162411) (lf 3162411))) (node (node (lf 117108525670547) (lf 981894675969933336) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638441930775) (lf 1144026468960534600) (lf 34638441930775) (lf 34638441930775)) (node (lf 1099008066820260036) (lf 675616916899020812) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3277151) (lf 6789194546121779052586) (lf 3277151) (lf 3277151))) (node (node (lf 103914654638235) (lf 8412670146501176623132) (lf 103914654638235) (lf 103914654638235)) (node (lf 46734412128323) (lf 139654621462612) (lf 46734412128323) (lf 46734412128323)) (node (lf 16040960177) (lf 87970862596116) (lf 16040960177) (lf 16040960177)) (node (lf 810733698323546123) (lf 909834882237677636) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 4630814725) (lf 963880280480464968) (lf 4630814725) (lf 4630814725)) (node (lf 12416589961) (lf 7896107282434980642868) (lf 12416589961) (lf 12416589961)) (node (lf 1513254010252492816) (lf 1103492970789290026) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3227913) (lf 909809595080851478) (lf 3227913) (lf 3227913))) (node (node (lf 1695889) (lf 17047683207) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 136353803845686) (lf 12819226795) (lf 12819226795)) (node (lf 14832853205) (lf 7453223270889304653832) (lf 14832853205) (lf 14832853205)) (node (lf 3522869) (lf 6789149506826970382372) (lf 3522869) (lf 3522869))) (node (node (lf 84022336846697872777953286) (lf 139652204494872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1414164371814629418) (lf 8634058121173113978952) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 57731273498697) (lf 7453223273088327909388) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539307) (lf 909820588586516522) (lf 3539307) (lf 3539307))) (node (node (lf 8117414157133615890572) (lf 139654621003804) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125907571875973) (lf 1117019166726733924) (lf 125907571875973) (lf 125907571875973)) (node (lf 2007251) (lf 828743700665794580) (lf 2007251) (lf 2007251)) (lf 837764098019508268))) (node (node (node (lf 1237127) (lf 1026932871938015243) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 8412670159695316156468) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569875) (lf 1130534361105285182) (lf 14698569875) (lf 14698569875)) (node (lf 3227925) (lf 7231889373497756303386) (lf 3227925) (lf 3227925))) (node (node (lf 5436088337) (lf 963864884028997656) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 17047683126) (lf 3959857203) (lf 3959857203)) (node (lf 14967038159) (lf 7453367386077380771848) (lf 14967038159) (lf 14967038159)) (node (lf 3547567) (lf 8781478931584518651940) (lf 3547567) (lf 3547567))) (node (node (lf 10330428900450345598996) (lf 7527046286976412385308) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12685107373) (lf 1117009269511323724) (lf 12685107373) (lf 12685107373)) (node (lf 9224444023324234498218) (lf 7453313345080875483148) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 9059893259) (lf 855785089639366712) (lf 9059893259) (lf 9059893259))) (node (node (lf 2617548835) (lf 139649519894572) (lf 2617548835) (lf 2617548835)) (node (lf 13490495625) (lf 137997836943368) (lf 13490495625) (lf 13490495625)) (node (lf 2007221) (lf 8781559987581718446100) (lf 2007221) (lf 2007221)) (lf 900818890849321012)))) (node (node (node (node (lf 286739) (lf 116553870131211) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 1117009267363840044) (lf 125906229436579) (lf 125906229436579)) (node (lf 8634058124478159274122) (lf 1103492969447112726) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056381) (lf 7453232285785140805654) (lf 2056381) (lf 2056381))) (node (node (lf 1400971) (lf 136353804247126) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 1144042960293019700) (lf 97318390292621) (lf 97318390292621)) (node (lf 16577650839) (lf 6789068426640514777096) (lf 16577650839) (lf 16577650839)) (node (lf 3178785) (lf 8781559990880253329434) (lf 3178785) (lf 3178785))) (node (node (lf 12013756563) (lf 128649974431768) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995749) (lf 1117019163908161594) (lf 103915996995749) (lf 103915996995749)) (node (lf 15504007363) (lf 7453151215494289850380) (lf 15504007363) (lf 15504007363)) (node (lf 3359063) (lf 7453313359374526644262) (lf 3359063) (lf 3359063))) (node (node (lf 1286173) (lf 7822257242551085383708) (lf 1286173) (lf 1286173)) (node (lf 466977) (lf 8412697198885266473044) (lf 466977) (lf 466977)) (node (lf 17114718439) (lf 7010438369321756573716) (lf 17114718439) (lf 17114718439)) (node (lf 119855827861528) (lf 111063425695806) (lf 119855827861528) (lf 119855827861528)))) (node (node (node (lf 1597603) (lf 1026922976333217803) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 900818886352879668) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 1103483074781839396) (lf 1695823) (lf 1695823)) (node (lf 3162371) (lf 8191210135125922136086) (lf 3162371) (lf 3162371))) (node (node (lf 7527046286980976582794) (lf 139653278367755) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 1026932871938015286) (lf 3288719399) (lf 3288719399)) (node (lf 1558295504352788506) (lf 84671522357256) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309867) (lf 855771897110446112) (lf 3309867) (lf 3309867))) (node (node (lf 117110136348821) (lf 136352864206872) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 8486457146985404858440) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1099008066820014244) (lf 84671790792716) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375461) (lf 792726999885283370) (lf 3375461) (lf 3375461))) (node (node (lf 88521223348365) (lf 1144030864054321180) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 1117018066275565654) (lf 55531042086981) (lf 55531042086981)) (node (lf 1949872) (lf 6789140490831622602772) (lf 1949872) (lf 1949872)) (node (lf 954848892238331932) (lf 13556645962) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 13221568645) (lf 1026930675532202056) (lf 13221568645) (lf 13221568645)) (node (lf 101166211170440) (lf 8633977045384704884788) (lf 101166211170440) (lf 101166211170440)) (node (lf 6107603027) (lf 16845766704) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 6272613645666841002010) (lf 3195149) (lf 3195149))) (node (node (lf 1695879) (lf 900805692213133336) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 1053962166686400566) (lf 16040583343) (lf 16040583343)) (node (lf 1810637) (lf 7453250292487068925960) (lf 1810637) (lf 1810637)) (node (lf 3522871) (lf 93469494558756) (lf 3522871) (lf 3522871))) (node (node (lf 117657878806662) (lf 1026940568519524376) (lf 117657878806662) (lf 117657878806662)) (node (lf 105016045559987) (lf 1117018065336041544) (lf 105016045559987) (lf 105016045559987)) (node (lf 61030076604459) (lf 7010528436916257636364) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359091) (lf 7453313364872084783152) (lf 3359091) (lf 3359091))) (node (node (lf 2080595991) (lf 7822230229749414133804) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 139654621593700) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023635) (lf 104463537258516) (lf 2023635) (lf 2023635)) (lf 981879285827190828))) (node (node (node (lf 40133852274697) (lf 136353133158476) (lf 40133852274697) (lf 40133852274697)) (node (lf 6862972516324592599178) (lf 1144030865664933940) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 186922681647172) (lf 2007120) (lf 186922681647172) (lf 186922681647172)) (node (lf 3277079) (lf 7010591495007622332442) (lf 3277079) (lf 3277079))) (node (node (lf 11879456909) (lf 136350984929304) (lf 11879456909) (lf 11879456909)) (node (lf 3959840787) (lf 8043681238323460374586) (lf 3959840787) (lf 3959840787)) (node (lf 140202699612367) (lf 9127460872) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375437) (lf 855774096133701668) (lf 3375437) (lf 3375437))) (node (node (lf 32437673631771) (lf 1144008873821437980) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 8486484170782192386124) (lf 12684992669) (lf 12684992669)) (node (lf 1941739) (lf 7453340366678639755276) (lf 1941739) (lf 1941739)) (node (lf 85763786211339) (lf 7453367412465659838520) (lf 85763786211339) (lf 85763786211339))) (node (node (lf 11476967587) (lf 7527172396562072010796) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 16845471756) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986667575) (lf 7453178242589612261398) (lf 7986667575) (lf 7986667575)) (lf 954862086377865268)))) (node (node (node (node (lf 1204357) (lf 126452897726518) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 1144031964639707180) (lf 12148056197) (lf 12148056197)) (node (lf 42336231399437) (lf 16845586458) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941725) (lf 7453250300183650320406) (lf 1941725) (lf 1941725))) (node (node (lf 80999653353768227677749252) (lf 1053962168632688730) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 136351924568118) (lf 103915728511117) (lf 103915728511117)) (node (lf 2040023) (lf 666607517010395144) (lf 2040023) (lf 2040023)) (node (lf 3178789) (lf 7453223284083444187168) (lf 3178789) (lf 3178789))) (node (node (lf 29139004497941) (lf 981886979388424216) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 139654621249594) (lf 101716973625493) (lf 101716973625493)) (node (lf 8634112179769926238370) (lf 6051207673089068548108) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490135) (lf 855775195645329446) (lf 3490135) (lf 3490135))) (node (node (lf 18143888187405) (lf 7896107269240841109532) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 8486529211176512684116) (lf 13624713411) (lf 13624713411)) (node (lf 17114718383) (lf 675621314945531924) (lf 17114718383) (lf 17114718383)) (node (lf 128652189450264) (lf 909831583702794302) (lf 128652189450264) (lf 128652189450264)))) (node (node (node (lf 1409359877) (lf 136351925198906) (lf 1409359877) (lf 1409359877)) (node (lf 12416508069) (lf 136351521882164) (lf 12416508069) (lf 12416508069)) (node (lf 6375989323) (lf 1130496976098770982) (lf 6375989323) (lf 6375989323)) (node (lf 3293443) (lf 882787995705966614) (lf 3293443) (lf 3293443))) (node (node (lf 385041) (lf 136354877988966) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 963886874261880886) (lf 4228243495) (lf 4228243495)) (node (lf 122610245001371) (lf 6789122469836043321352) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522861) (lf 10738073632) (lf 3522861) (lf 3522861))) (node (node (lf 954862087519248530) (lf 1026932871938015256) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 31339772813337) (lf 8043744296414825070664) (lf 31339772813337) (lf 31339772813337)) (node (lf 13208400242012188368994) (lf 7010483400919983849484) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3539301) (lf 104465013653546) (lf 3539301) (lf 3539301))) (node (node (lf 121506840682637) (lf 1117012564825030684) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111747289283) (lf 1144042962574721110) (lf 117111747289283) (lf 117111747289283)) (node (lf 974899) (lf 7453232284685629177876) (lf 974899) (lf 974899)) (node (lf 136349911932956) (lf 14898937936) (lf 136349911932956) (lf 136349911932956)))) (node (node (node (lf 11074183301) (lf 136352864723016) (lf 11074183301) (lf 11074183301)) (node (lf 32438747504683) (lf 7896125296833490157620) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430150867) (lf 1103492971728814136) (lf 14430150867) (lf 14430150867)) (node (lf 3326221) (lf 87971265249306) (lf 3326221) (lf 3326221))) (node (node (lf 1140957193) (lf 1035913683047514136) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 1053967664244621366) (lf 11879702701) (lf 11879702701)) (node (lf 14832738461) (lf 7453313342881852227592) (lf 14832738461) (lf 14832738461)) (node (lf 3473723) (lf 7010555471708161441828) (lf 3473723) (lf 3473723))) (node (node (lf 31337759301653) (lf 136354743484440) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015911276699) (lf 1144040762611908680) (lf 105015911276699) (lf 105015911276699)) (node (lf 1630361895557480490) (lf 6789194529629104635916) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506547) (lf 107763951239216) (lf 3506547) (lf 3506547))) (node (node (lf 6375596055) (lf 1144013272941756460) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 1130485978969063432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056371) (lf 882786896194338836) (lf 2056371) (lf 2056371)) (lf 1053936877918584843))) (node (node (node (lf 9740205143287027277830) (lf 981901273039798283) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8633913991695749628042) (lf 1144031965176578100) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 186922681532436) (lf 16846274670) (lf 186922681532436) (lf 186922681532436)) (node (lf 3522841) (lf 7453340374375221149722) (lf 3522841) (lf 3522841))) (node (node (lf 792721505079361672) (lf 954862082686615576) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12550824099) (lf 1117002671233499194) (lf 12550824099) (lf 12550824099)) (node (lf 1810593) (lf 909801896888844296) (lf 1810593) (lf 1810593)) (node (lf 3539277) (lf 11006705700) (lf 3539277) (lf 3539277))) (node (node (lf 85231410240267290920763402) (lf 8412526031313100505116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732412989545260630046) (lf 1117018065604477004) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1941733) (lf 882782499758440460) (lf 1941733) (lf 1941733)) (node (lf 94567328481304) (lf 12348883000) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 15235080355) (lf 8412616112101741101100) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 1130491477332590612) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114783975) (lf 7010483406417541988374) (lf 17114783975) (lf 17114783975)) (lf 1026919677798285323)))) (node (node (node (node (lf 1204359) (lf 16644104246) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 1144034163662995500) (lf 125905692565637) (lf 125905692565637)) (node (lf 121509793849485) (lf 1130525562596212762) (lf 121509793849485) (lf 121509793849485)) (node (lf 140204310388959) (lf 7231952421693516349462) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 112709673787525) (lf 136354072715354) (lf 112709673787525) (lf 112709673787525)) (node (lf 6936768500368374268044) (lf 963880277192015926) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16711852233) (lf 7010438362724686807048) (lf 16711852233) (lf 16711852233)) (node (lf 3227943) (lf 7453250305681208459296) (lf 3227943) (lf 3227943))) (node (node (lf 46732801187861) (lf 139650459451416) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 8412634141893413404744) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1603338648727339044) (lf 7231799293808627335180) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3440987) (lf 11140923430) (lf 3440987) (lf 3440987))) (node (node (lf 1279038238836817932) (lf 8633995046589074866204) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235375299) (lf 1117019165652992084) (lf 15235375299) (lf 15235375299)) (node (lf 140203773485263) (lf 6051252713483388846100) (lf 140203773485263) (lf 140203773485263)) (node (lf 16644136984) (lf 104460584615998) (lf 16644136984) (lf 16644136984)))) (node (node (node (lf 2483134469) (lf 918844284206678088) (lf 2483134469) (lf 2483134469)) (node (lf 12416508041) (lf 1116994974249336884) (lf 12416508041) (lf 12416508041)) (node (lf 16040845519) (lf 1130534359494672422) (lf 16040845519) (lf 16040845519)) (node (lf 3547567) (lf 122055857782806) (lf 3547567) (lf 3547567))) (node (node (lf 81605370723245044590002182) (lf 136355146424426) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 136353669611574) (lf 11879702695) (lf 11879702695)) (node (lf 9224371956933029609626) (lf 720650712538939400) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391797) (lf 8191264183819008819232) (lf 3391797) (lf 3391797))) (node (node (lf 1237015) (lf 1026937269984591896) (lf 1237015) (lf 1237015)) (node (lf 16644513972) (lf 1117010368754532424) (lf 16644513972) (lf 16644513972)) (node (lf 1108016365720846502) (lf 6789140486433576091660) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359083) (lf 111062083518506) (lf 3359083) (lf 3359083))) (node (node (lf 8117288054694580748428) (lf 8634112140179386712092) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125907840344261) (lf 1117019166055645274) (lf 125907840344261) (lf 125907840344261)) (node (lf 1666396739890462770) (lf 7010591491709087449108) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 810742494416699403) (lf 122052770775120) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 73735) (lf 954875280248963148) (lf 73735) (lf 73735)) (node (lf 90068884532267570048622602) (lf 1117004869854134324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698602707) (lf 16845881406) (lf 14698602707) (lf 14698602707)) (node (lf 3260687) (lf 7453223280784909303834) (lf 3260687) (lf 3260687))) (node (node (lf 2214731785) (lf 94561624227864) (lf 2214731785) (lf 2214731785)) (node (lf 11879686289) (lf 136354877718582) (lf 11879686289) (lf 11879686289)) (node (lf 1576312102153994270) (lf 7453340364479616499720) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3277119) (lf 7231952429390097743908) (lf 3277119) (lf 3277119))) (node (node (lf 18143619751945) (lf 136355146186776) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227824150619963546) (lf 7896161338824648720460) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 131407411962027) (lf 792710507210866700) (lf 131407411962027) (lf 131407411962027)) (node (lf 3187075) (lf 96764003221552) (lf 3187075) (lf 3187075))) (node (node (lf 10625473221738958618640) (lf 981879282806997036) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 57729796874309) (lf 16442785800) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224480056518695862450) (lf 9932963860) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 139649519812619))) (node (node (node (lf 900799099506311300) (lf 1053958870097805396) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 1117012566435643444) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295802005) (lf 5682227753418909384712) (lf 14295802005) (lf 14295802005)) (node (lf 3277083) (lf 882790194729222170) (lf 3277083) (lf 3277083))) (node (node (lf 1812127763) (lf 1035926877187244056) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 1117009268303364154) (lf 31339638464533) (lf 31339638464533)) (node (lf 7181475939) (lf 999873890375827464) (lf 7181475939) (lf 7181475939)) (node (lf 3293521) (lf 8781559996377811468324) (lf 3293521) (lf 3293521))) (node (node (lf 120407060603027) (lf 1144013271868014620) (lf 120407060603027) (lf 120407060603027)) (node (lf 139650796044462) (lf 1117021364139409484) (lf 139650796044462) (lf 139650796044462)) (node (lf 15906676909) (lf 909804095912099852) (lf 15906676909) (lf 15906676909)) (node (lf 102258473893899) (lf 909828286778523704) (lf 102258473893899) (lf 102258473893899))) (node (node (lf 1351717) (lf 7896125292435443646508) (lf 1351717) (lf 1351717)) (node (lf 129206375243971) (lf 16845537300) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712130745) (lf 720658409120333846) (lf 16712130745) (lf 16712130745)) (lf 136351522545716))))) (node (node (node (node (node (lf 286725) (lf 109960223064118) (lf 286725) (lf 286725)) (node (lf 12148056227) (lf 7896161321232462676012) (lf 12148056227) (lf 12148056227)) (node (lf 8634004080183119200394) (lf 1130504671606538262) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2056379) (lf 7453223278585886048278) (lf 2056379) (lf 2056379))) (node (node (lf 614411) (lf 139652204494859) (lf 614411) (lf 614411)) (node (lf 1351106279510409228) (lf 8634112153373526245428) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12618104422856248672278) (lf 630578719991365640) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3473693) (lf 909811792493494298) (lf 3473693) (lf 3473693))) (node (node (lf 10403111059) (lf 119852807667736) (lf 10403111059) (lf 10403111059)) (node (lf 1387139475112755220) (lf 1144034164602519610) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 15369789635) (lf 7010429357724455305228) (lf 15369789635) (lf 15369789635)) (node (lf 3473749) (lf 7453250308979743342630) (lf 3473749) (lf 3473749))) (node (node (lf 981886983818403978) (lf 1053928081825644572) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 516145) (lf 8634040113371674230868) (lf 516145) (lf 516145)) (node (lf 17114718443) (lf 999876090070286348) (lf 17114718443) (lf 17114718443)) (node (lf 116557292929048) (lf 7453367415764194721854) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 1597579) (lf 954865384912748602) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 1117021361991925804) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1062962225558880396) (lf 1103492970118201376) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1148555360443678910) (lf 104463671476246) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6346382602072256233604) (lf 136354743771236) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 139651399090230) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1558297154224275530) (lf 675614717875765256) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195179) (lf 7231979448788838760480) (lf 3195179) (lf 3195179))) (node (node (lf 117110136283283) (lf 1026930672914726936) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772698647) (lf 7896161336625625464904) (lf 31339772698647) (lf 31339772698647)) (node (lf 1099008066820260004) (lf 6272586616372495335436) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3318163) (lf 7010555475006696325162) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 8486457122796149047324) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412161093) (lf 8412697199984778100822) (lf 46734412161093) (lf 46734412161093)) (node (lf 1949932) (lf 7453205263087864905748) (lf 1949932) (lf 1949932)) (node (lf 810733704162213916) (lf 909834883848290372) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 9463472261) (lf 963880280748900424) (lf 9463472261) (lf 9463472261)) (node (lf 828759099600830600) (lf 8043681235024925491252) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1513254010118275088) (lf 1130514568553513002) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 3260681) (lf 8781559988681230073878) (lf 3260681) (lf 3260681))) (node (node (lf 1433739) (lf 17047683083) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 139652338729014) (lf 16040452267) (lf 16040452267)) (node (lf 14832853197) (lf 91268592222216) (lf 14832853197) (lf 14832853197)) (node (lf 3359031) (lf 7453232293481722200100) (lf 3359031) (lf 3359031))) (node (node (lf 84023517438318590189256710) (lf 981902372551442456) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1414164371814629402) (lf 1117012567777820744) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 197919140266084) (lf 738667311682322444) (lf 197919140266084) (lf 197919140266084)) (node (lf 3285391) (lf 909820590197129258) (lf 3285391) (lf 3285391))) (node (node (lf 2214846491) (lf 810742494550982700) (lf 2214846491) (lf 2214846491)) (node (lf 125908377247941) (lf 1144040764490956900) (lf 125908377247941) (lf 125908377247941)) (node (lf 2007219) (lf 8191183112428646236180) (lf 2007219) (lf 2007219)) (lf 918828887084204043))) (node (node (node (lf 1368199) (lf 1026932874555457612) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 8486457135990288580660) (lf 129205167038635) (lf 129205167038635)) (node (lf 8043744303020015894674) (lf 16443277380) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3162391) (lf 93468823470106) (lf 3162391) (lf 3162391))) (node (node (lf 5436219409) (lf 981879282806915096) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 7527172404258653405242) (lf 3557187619) (lf 3557187619)) (node (lf 17114587351) (lf 882780299124572168) (lf 17114587351) (lf 17114587351)) (node (lf 3359043) (lf 7231979450987862016036) (lf 3359043) (lf 3359043))) (node (node (lf 10330428900450345598984) (lf 7822194192156302082076) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12685107357) (lf 1144030867275546700) (lf 12685107357) (lf 12685107357)) (node (lf 9224444023324234301610) (lf 828739302619283468) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 126452897726475) (lf 8191210153817619808312) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 2885984291) (lf 7379535393577343860780) (lf 2885984291) (lf 2885984291)) (node (lf 13490487432) (lf 1103475376589717516) (lf 13490487432) (lf 13490487432)) (node (lf 2023543) (lf 81370840432660) (lf 2023543) (lf 2023543)) (lf 918833285130780683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807667723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 1144030865128063020) (lf 12148121765) (lf 12148121765)) (node (lf 1679437) (lf 1130525562327777302) (lf 1679437) (lf 1679437)) (node (lf 2007277) (lf 747680008495218710) (lf 2007277) (lf 2007277))) (node (node (lf 1663115) (lf 136353803845643) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 139654621200436) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108007568553951382) (lf 7010429355525432049672) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211553) (lf 84669375315994) (lf 3211553) (lf 3211553))) (node (node (lf 7748434236364146507923) (lf 16643440664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996995733) (lf 1144040761672384570) (lf 103915996995733) (lf 103915996995733)) (node (lf 15504007331) (lf 666609716033650700) (lf 15504007331) (lf 15504007331)) (node (lf 3408215) (lf 828753597881057318) (lf 3408215) (lf 3408215))) (node (node (lf 18143888236565) (lf 1116994972638724124) (lf 18143888236565) (lf 18143888236565)) (node (lf 401441) (lf 8634058127770183745620) (lf 401441) (lf 401441)) (node (lf 16040911055) (lf 82473304375316) (lf 16040911055) (lf 16040911055)) (node (lf 125351036649483) (lf 12751339582) (lf 125351036649483) (lf 125351036649483)))) (node (node (node (lf 7158066364012550996100) (lf 1026922978950807610) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 954862082686631988) (lf 15503581351) (lf 15503581351)) (node (lf 5436465227) (lf 1130507971080994852) (lf 5436465227) (lf 5436465227)) (node (lf 3187075) (lf 855766399552307222) (lf 3187075) (lf 3187075))) (node (node (lf 7527046286980775231620) (lf 1053968765702455398) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 1053954470104891446) (lf 4228259887) (lf 4228259887)) (node (lf 12765570287405265141786) (lf 7453178234893030866952) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375405) (lf 7453367399271520305184) (lf 3375405) (lf 3375405))) (node (node (lf 117110136283269) (lf 139651399090200) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 8634031099575349706824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892455) (lf 7453178237092054122508) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 101166478721066) (lf 3424613) (lf 3424613))) (node (node (lf 103914654638229) (lf 8043744272225569259548) (lf 103914654638229) (lf 103914654638229)) (node (lf 112713432342723) (lf 1144039664039788630) (lf 112713432342723) (lf 112713432342723)) (node (lf 1933488) (lf 7231862348601457147924) (lf 1933488) (lf 1933488)) (node (lf 981870486713761803) (lf 122059347443786) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 10000375941) (lf 1053952273028038728) (lf 10000375941) (lf 10000375941)) (node (lf 101166882275464) (lf 1117002670830846004) (lf 101166882275464) (lf 101166882275464)) (node (lf 5704933443) (lf 1130514568956166192) (lf 5704933443) (lf 5704933443)) (node (lf 3244301) (lf 6493974574551758274586) (lf 3244301) (lf 3244301))) (node (node (lf 1695919) (lf 918820090991050776) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 136354072313910) (lf 1450033) (lf 1450033)) (node (lf 1810589) (lf 96766150443016) (lf 1810589) (lf 1810589)) (node (lf 3359035) (lf 7453250307880231714852) (lf 3359035) (lf 3359035))) (node (node (lf 14362534022) (lf 1053962166686400536) (lf 14362534022) (lf 14362534022)) (node (lf 105016045559979) (lf 1144039663100264520) (lf 105016045559979) (lf 105016045559979)) (node (lf 1630363545429098570) (lf 93467883945996) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391859) (lf 104465416306736) (lf 3391859) (lf 3391859))) (node (node (lf 4228112411) (lf 8043591158634331406380) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167502018) (lf 1117021365884239974) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2023603) (lf 7453340371076686266388) (lf 2023603) (lf 2023603)) (lf 981879286095626284))) (node (node (node (lf 9739988966106397196292) (lf 136353132675083) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633859947400709554314) (lf 8043744285419708792884) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 186922681647124) (lf 2056272) (lf 186922681647124) (lf 186922681647124)) (node (lf 3293463) (lf 7453313352777456877594) (lf 3293463) (lf 3293463))) (node (node (lf 10805715081) (lf 139649519812632) (lf 10805715081) (lf 10805715081)) (node (lf 12550840499) (lf 8412616119798322495546) (lf 12550840499) (lf 12550840499)) (node (lf 1144036915530088654) (lf 122054918258696) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3440973) (lf 107763145932836) (lf 3440973) (lf 3440973))) (node (node (lf 50029725442067) (lf 7379508363183486566428) (lf 50029725442067) (lf 50029725442067)) (node (lf 851282596235411612) (lf 1117012568046256204) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15906726117) (lf 855760901994168332) (lf 15906726117) (lf 15906726117)) (node (lf 85771235328024) (lf 882806687403638840) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 15235063971) (lf 7822320301741961707564) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 1103492968776024076) (lf 58829979639883) (lf 58829979639883)) (node (lf 17114800375) (lf 8191048005539336503318) (lf 17114800375) (lf 17114800375)) (lf 963869282075574283)))) (node (node (node (node (lf 1335429) (lf 126453166161974) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 8486484153190006341676) (lf 15369412773) (lf 15369412773)) (node (lf 44535388872717) (lf 1103492969715548186) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941693) (lf 765694407004733462) (lf 1941693) (lf 1941693))) (node (node (lf 81000833945388945089052676) (lf 1053962168901124186) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 139650459451446) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711868617) (lf 666607518621007880) (lf 16711868617) (lf 16711868617)) (node (lf 3227941) (lf 91270202834976) (lf 3227941) (lf 3227941))) (node (node (lf 46731190542357) (lf 1026922976333217816) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 7822338331533634011208) (lf 103915996881045) (lf 103915996881045)) (node (lf 1876069) (lf 6272568601973985820684) (lf 1876069) (lf 1876069)) (node (lf 3539287) (lf 107763280150566) (lf 3539287) (lf 3539287))) (node (node (lf 10477894764999764770828) (lf 8412616103305648078876) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161584323) (lf 8634103163766457532500) (lf 14161584323) (lf 14161584323)) (node (lf 140203773485287) (lf 7010456383720266088468) (lf 140203773485287) (lf 140203773485287)) (node (lf 16643194887) (lf 8191264200311683235902) (lf 16643194887) (lf 16643194887)))) (node (node (node (lf 2483101701) (lf 136351924568075) (lf 2483101701) (lf 2483101701)) (node (lf 11208532105) (lf 139650056765492) (lf 11208532105) (lf 11208532105)) (node (lf 7449731147) (lf 1130504672680280102) (lf 7449731147) (lf 7449731147)) (node (lf 3318163) (lf 882787997316579350) (lf 3318163) (lf 3318163))) (node (node (lf 253963) (lf 136354877718539) (lf 253963) (lf 253963)) (node (lf 7449468967) (lf 981901273039798326) (lf 7449468967) (lf 7449468967)) (node (lf 120410684874907) (lf 7010483398720960593928) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178801) (lf 122056528871456) (lf 3178801) (lf 3178801))) (node (node (lf 954862087049461892) (lf 136353132675096) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825655833) (lf 8412679177889687191624) (lf 3825655833) (lf 3825655833)) (node (lf 131407143526567) (lf 7231844329804901122060) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457383) (lf 7453340383171314171946) (lf 3457383) (lf 3457383))) (node (node (lf 103914386137229) (lf 8634103132980131954716) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840311491) (lf 139654621478998) (lf 125907840311491) (lf 125907840311491)) (node (lf 811091) (lf 7453250299084138692628) (lf 811091) (lf 811091)) (node (lf 136349911056395) (lf 852048) (lf 136349911056395) (lf 136349911056395)))) (node (node (node (lf 13221666949) (lf 136352864206859) (lf 13221666949) (lf 13221666949)) (node (lf 58827831877675) (lf 8043699249423435006004) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 1130514569493037112) (lf 14698586323) (lf 14698586323)) (node (lf 3162383) (lf 7453205266386399789082) (lf 3162383) (lf 3162383))) (node (node (lf 2214731789) (lf 1053928081825431576) (lf 2214731789) (lf 2214731789)) (node (lf 1450159) (lf 136354743484470) (lf 1450159) (lf 1450159)) (node (lf 1826911) (lf 828737103596027912) (lf 1826911) (lf 1826911)) (node (lf 3506491) (lf 96768029491236) (lf 3506491) (lf 3506491))) (node (node (lf 18143619768329) (lf 139653278367768) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911211163) (lf 1117021363870974024) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407546245291) (lf 7010555458514021908492) (lf 131407546245291) (lf 131407546245291)) (node (lf 3539315) (lf 111062486171696) (lf 3539315) (lf 3539315))) (node (node (lf 6375858207) (lf 900814488306368556) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 1130494775062216712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859795) (lf 882786897804951572) (lf 1859795) (lf 1859795)) (lf 136350985674796))) (node (node (node (lf 9731907717) (lf 1026937272333533268) (lf 9731907717) (lf 9731907717)) (node (lf 1417261) (lf 8412697181293080428596) (lf 1417261) (lf 1417261)) (node (lf 14295916741) (lf 134703731048522) (lf 14295916741) (lf 14295916741)) (node (lf 3162395) (lf 8191210137324945391642) (lf 3162395) (lf 3162395))) (node (node (lf 1204243) (lf 963869282075574296) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 1144024268997722170) (lf 12550824083) (lf 12550824083)) (node (lf 14899970208) (lf 8191264170624869285896) (lf 14899970208) (lf 14899970208)) (node (lf 3178833) (lf 909817290051633188) (lf 3178833) (lf 3178833))) (node (node (lf 85232590831888008332066826) (lf 8486313007608072929308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551866543) (lf 1144039663368699980) (lf 140200551866543) (lf 140200551866543)) (node (lf 1941709) (lf 111060070252556) (lf 1941709) (lf 1941709)) (node (lf 98965375057944) (lf 130854232637496) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 12013887651) (lf 1117002670293975084) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 1103472078591655956) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114783959) (lf 7231844335302459260950) (lf 17114783959) (lf 17114783959)) (lf 1053941277911760948)))) (node (node (node (node (lf 1335431) (lf 16644137014) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 8486529189186280128556) (lf 125906229436549) (lf 125906229436549)) (node (lf 130305886871693) (lf 1130493677161185312) (lf 130305886871693) (lf 130305886871693)) (node (lf 140204310388927) (lf 7453313350578433622038) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 112710479126669) (lf 139652607565914) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486564) (lf 981894675969933366) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 2040009) (lf 7231799291609604079624) (lf 2040009) (lf 2040009)) (node (lf 3260711) (lf 7453277327278972731424) (lf 3260711) (lf 3260711))) (node (node (lf 83417800140907063963435012) (lf 918844280247222296) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 8486421118188385828936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1603336999258325028) (lf 82472767504396) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473755) (lf 909818389563260966) (lf 3473755) (lf 3473755))) (node (node (lf 1279039888305586188) (lf 1117004868243521564) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1017928978064244931) (lf 1144040763417215060) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 140203773452495) (lf 6493974571253223391252) (lf 140203773452495) (lf 140203773452495)) (node (lf 17045848071) (lf 111063828348996) (lf 17045848071) (lf 17045848071)))) (node (node (node (lf 4630618117) (lf 918844284475113544) (lf 4630618117) (lf 4630618117)) (node (lf 12416589989) (lf 1144016572013559860) (lf 12416589989) (lf 12416589989)) (node (lf 130856783569098) (lf 1130504672948715562) (lf 130856783569098) (lf 130856783569098)) (node (lf 3383707) (lf 10067181590) (lf 3383707) (lf 3383707))) (node (node (lf 1187979) (lf 136355146186763) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 139652204494902) (lf 12819243183) (lf 12819243183)) (node (lf 9224362949183415074970) (lf 720650714149552136) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424565) (lf 8781559994178788212768) (lf 3424565) (lf 3424565))) (node (node (lf 47830433718291) (lf 1035944469373550616) (lf 47830433718291) (lf 47830433718291)) (node (lf 1531963) (lf 1144031966518755400) (lf 1531963) (lf 1531963)) (node (lf 130857387704486) (lf 7010501415318493364236) (lf 130857387704486) (lf 130857387704486)) (node (lf 3441003) (lf 11409162282) (lf 3441003) (lf 3441003))) (node (node (lf 8117414157133615939732) (lf 1117019161894895644) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 112713432342661) (lf 1117021365078933594) (lf 112713432342661) (lf 112713432342661)) (node (lf 2023669) (lf 7231952420594004721684) (lf 2023669) (lf 2023669)) (lf 94561624227851))) (node (node (node (lf 188423) (lf 963882479772155980) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 1144026467618357300) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134467) (lf 1103492972131467326) (lf 14430134467) (lf 14430134467)) (node (lf 3293455) (lf 91269800181786) (lf 3293455) (lf 3293455))) (node (node (lf 3288473609) (lf 900814488306286616) (lf 3288473609) (lf 3288473609)) (node (lf 1450129) (lf 139653412601910) (lf 1450129) (lf 1450129)) (node (lf 14967070935) (lf 855758701360300040) (lf 14967070935) (lf 14967070935)) (node (lf 3350935) (lf 101166076067876) (lf 3350935) (lf 3350935))) (node (node (lf 31338296188949) (lf 139653681070104) (lf 31338296188949) (lf 31338296188949)) (node (lf 9224218816401005428890) (lf 8043735291414593568844) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 131407411765419) (lf 7010591487311040937996) (lf 131407411765419) (lf 131407411765419)) (node (lf 3219847) (lf 7231979461982978293816) (lf 3219847) (lf 3219847))) (node (node (lf 10805813393) (lf 1026915279751790636) (lf 10805813393) (lf 10805813393)) (node (lf 44535120437257) (lf 16845438984) (lf 44535120437257) (lf 44535120437257)) (node (lf 2040053) (lf 909808493958610964) (lf 2040053) (lf 2040053)) (lf 98965106638900))) (node (node (node (lf 1138699) (lf 1053958868151468043) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 1144034164199866420) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330671253) (lf 5903588682303826657288) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293467) (lf 882790196339834906) (lf 3293467) (lf 3293467))) (node (node (lf 10134659219) (lf 1053941275965161496) (lf 10134659219) (lf 10134659219)) (node (lf 1387139475112869924) (lf 1144030866067587130) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 7181492323) (lf 999873891047030792) (lf 7181492323) (lf 7181492323)) (node (lf 3342673) (lf 90166933454884) (lf 3342673) (lf 3342673))) (node (node (lf 120409073885339) (lf 900805692213346332) (lf 120409073885339) (lf 120409073885339)) (node (lf 17047216302) (lf 1144042961903632460) (lf 17047216302) (lf 17047216302)) (node (lf 15906480301) (lf 8191264172823892541452) (lf 15906480301) (lf 15906480301)) (node (lf 109960223064088) (lf 101162049732664) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 55528894341157) (lf 8412634126500250615852) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314784459) (lf 1103492969312894996) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905708437688) (lf 720658410730946582) (lf 136905708437688) (lf 136905708437688)) (lf 136351521865739))))) (node (node (node (node (node (lf 548869) (lf 109960491499574) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 8043735273822407524396) (lf 15369281699) (lf 15369281699)) (node (lf 8634058124478226456714) (lf 1130507970141470742) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2056429) (lf 738672809240461334) (lf 2056429) (lf 2056429))) (node (node (lf 1155211) (lf 1035945568885194763) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 1117019163505508404) (lf 97318390292645) (lf 97318390292645)) (node (lf 1540295949585891350) (lf 5534689829625983565832) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3490077) (lf 8191264180520473935898) (lf 3490077) (lf 3490077))) (node (node (lf 12013723795) (lf 125351036895256) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 1117018064396517434) (lf 101716973740197) (lf 101716973740197)) (node (lf 15369789603) (lf 7231790286609372577804) (lf 15369789603) (lf 15369789603)) (node (lf 3490133) (lf 7453277330577507614758) (lf 3490133) (lf 3490133))) (node (node (lf 8043618171440365453450) (lf 136349911269404) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516129) (lf 1117010369559838804) (lf 516129) (lf 516129)) (node (lf 16040943823) (lf 5903633724897170210836) (lf 16040943823) (lf 16040943823)) (node (lf 116553869885451) (lf 882809985938522174) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 1335443) (lf 981886979388424203) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 1144042959756148780) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062970472097464460) (lf 1130514567882424352) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1148555360443547838) (lf 7453340372176197894166) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7526974222789667537028) (lf 136354743484427) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 954875276826345526) (lf 1433647) (lf 1433647)) (node (lf 1558297154224275482) (lf 5903651732698609958920) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244331) (lf 7453340377673756033056) (lf 3244331) (lf 3244331))) (node (node (lf 99516339626117) (lf 1035937872303685656) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508503) (lf 8043735289215570313288) (lf 65424767508503) (lf 65424767508503)) (node (lf 1099004218327990436) (lf 6789095450437302304780) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342687) (lf 96768432144426) (lf 3342687) (lf 3342687))) (node (node (lf 103914386186389) (lf 8634031075386093895708) (lf 103914386186389) (lf 103914386186389)) (node (lf 55530505183301) (lf 1117012568717344854) (lf 55530505183301) (lf 55530505183301)) (node (lf 15973843120) (lf 720657309608706068) (lf 15973843120) (lf 15973843120)) (node (lf 85765531074571) (lf 999906875724660804) (lf 85765531074571) (lf 85765531074571)))) (node (node (node (lf 10000343173) (lf 1026930675263766600) (lf 10000343173) (lf 10000343173)) (node (lf 101166882275492) (lf 8412616116499787612212) (lf 101166882275492) (lf 101166882275492)) (node (lf 1728595) (lf 1130525563669954602) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 82470352060438) (lf 3293449) (lf 3293449))) (node (node (lf 1695883) (lf 17047683211) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 1026940568519524406) (lf 12819226791) (lf 12819226791)) (node (lf 14832853149) (lf 7453232278088559411208) (lf 14832853149) (lf 14832853149)) (node (lf 3408183) (lf 6789167521225479897124) (lf 3408183) (lf 3408183))) (node (node (lf 84023517546408279781031942) (lf 1053959967663112216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814563866) (lf 8486529204579442917448) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 197919140249672) (lf 7453232280287582666764) (lf 197919140249672) (lf 197919140249672)) (node (lf 3342703) (lf 7010591507102250238000) (lf 3342703) (lf 3342703))) (node (node (lf 2214846487) (lf 7379508371979579588652) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289221) (lf 1117021365750022244) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056439) (lf 828743702276407316) (lf 2056439) (lf 2056439)) (lf 954857684640038923))) (node (node (node (lf 1122313) (lf 1035940073541779532) (lf 1122313) (lf 1122313)) (node (lf 102816082649251) (lf 8634031088580233429044) (lf 102816082649251) (lf 102816082649251)) (node (lf 1744981) (lf 16845930564) (lf 1744981) (lf 1744981)) (node (lf 3211543) (lf 7453250302382673575962) (lf 3211543) (lf 3211543))) (node (node (lf 9731940489) (lf 1035922479140667416) (lf 9731940489) (lf 9731940489)) (node (lf 3557187603) (lf 7822320309438543102010) (lf 3557187603) (lf 3557187603)) (node (lf 17114587343) (lf 8191237149027105013768) (lf 17114587343) (lf 17114587343)) (node (lf 3457347) (lf 104464611000356) (lf 3457347) (lf 3457347))) (node (node (lf 10330428900450345582600) (lf 8633850931400998748188) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12685058221) (lf 1117010369022967884) (lf 12685058221) (lf 12685058221)) (node (lf 9224435015574619766954) (lf 828739304229896204) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 16644104203) (lf 855785091249979448) (lf 16644104203) (lf 16644104203))) (node (node (lf 2886000675) (lf 1116994973712465964) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1130496974353940492) (lf 1663051) (lf 1663051)) (node (lf 7986798679) (lf 7010456384819777716246) (lf 7986798679) (lf 7986798679)) (lf 954862086109429812)))) (node (node (node (node (lf 1106053) (lf 125353386082358) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 8043744281021662281772) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921925) (lf 1130496975293464602) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007261) (lf 6494019608349008805910) (lf 2007261) (lf 2007261))) (node (node (lf 1155085) (lf 136353804279894) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 900822184887795766) (lf 103915460059277) (lf 103915460059277)) (node (lf 1761493) (lf 81372987424776) (lf 1761493) (lf 1761493)) (node (lf 3244321) (lf 6789140497428692369440) (lf 3244321) (lf 3244321))) (node (node (lf 1220629) (lf 17046093848) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 1117021362931449914) (lf 99517816152213) (lf 99517816152213)) (node (lf 15772442819) (lf 5682272791614206427148) (lf 15772442819) (lf 15772442819)) (node (lf 3424599) (lf 104464745218086) (lf 3424599) (lf 3424599))) (node (node (lf 18143888236557) (lf 7527172387765978988572) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441185969377509408) (lf 1117012568583127124) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 16040911023) (lf 7453160227091591118868) (lf 16040911023) (lf 16040911023)) (node (lf 126452897726488) (lf 122058542137406) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 1089541) (lf 1035930175722176523) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 981883680853508148) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 1103489671851704356) (lf 6376005711) (lf 6376005711)) (node (lf 3195139) (lf 107762206408726) (lf 3195139) (lf 3195139))) (node (node (lf 139275) (lf 1053968763756265483) (lf 139275) (lf 139275)) (node (lf 3154468903) (lf 136353132675126) (lf 3154468903) (lf 3154468903)) (node (lf 121510733373595) (lf 693629114774667272) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457325) (lf 882793493264105504) (lf 3457325) (lf 3457325))) (node (node (lf 810733704834072708) (lf 954875276826345496) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 1117009269242888264) (lf 1515577) (lf 1515577)) (node (lf 57731273482279) (lf 6493974566855176880140) (lf 57731273482279) (lf 57731273482279)) (node (lf 3457381) (lf 7453313361573549899818) (lf 3457381) (lf 3457381))) (node (node (lf 121506840682645) (lf 1117010365801742364) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111478853827) (lf 1117019165787209814) (lf 117111478853827) (lf 117111478853827)) (node (lf 974947) (lf 90169885884436) (lf 974947) (lf 974947)) (node (lf 1026906483658555403) (lf 13556842570) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 11074117765) (lf 1053952271081603083) (lf 11074117765) (lf 11074117765)) (node (lf 101166882259080) (lf 1144024268595068980) (lf 101166882259080) (lf 101166882259080)) (node (lf 6107619411) (lf 1130507972423172152) (lf 6107619411) (lf 6107619411)) (node (lf 3260685) (lf 6789122479731647971354) (lf 3260685) (lf 3260685))) (node (node (lf 927837190414745734) (lf 981870486713761816) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1369121227842879504) (lf 139652607197238) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14832804045) (lf 7010591485112017682440) (lf 14832804045) (lf 14832804045)) (node (lf 3391803) (lf 765702103586127908) (lf 3391803) (lf 3391803))) (node (node (lf 18143619768341) (lf 136354072313880) (lf 18143619768341) (lf 18143619768341)) (node (lf 105016045559963) (lf 8634112164368642523208) (lf 105016045559963) (lf 105016045559963)) (node (lf 1630363545429098538) (lf 7453250294686092181516) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424627) (lf 7453340386469849055280) (lf 3424627) (lf 3424627))) (node (node (lf 6375596059) (lf 8633886968994110799916) (lf 6375596059) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 139654621610086) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2056419) (lf 107762072190996) (lf 2056419) (lf 2056419)) (lf 1035922479140667403))) (node (node (node (lf 79791760533807327459983364) (lf 136353133191244) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633913991695816810634) (lf 8634040095779488186420) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1531270608053633044) (lf 16846143582) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3408153) (lf 828747000811290650) (lf 3408153) (lf 3408153))) (node (node (lf 11879456905) (lf 900818886352863256) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 8486403096093294919738) (lf 12148170915) (lf 12148170915)) (node (lf 1827037) (lf 9127657480) (lf 1827037) (lf 1827037)) (node (lf 3457357) (lf 111061680865316) (lf 3457357) (lf 3457357))) (node (node (lf 50031738724379) (lf 7822230220953321111580) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 1144034165810479180) (lf 1564735) (lf 1564735)) (node (lf 15906726093) (lf 107761535320076) (lf 15906726093) (lf 15906726093)) (node (lf 94567060045848) (lf 111063023042616) (lf 94567060045848) (lf 94567060045848))) (node (node (lf 11476983971) (lf 7896107278036934131756) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 1130514566540247052) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130791) (lf 693636812966674454) (lf 16712130791) (lf 16712130791)) (lf 981883683873701940)))) (node (node (node (node (lf 1597573) (lf 128651921014838) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 8634058105779951190060) (lf 15369281669) (lf 15369281669)) (node (lf 1495237412451287052) (lf 1130514567479771162) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1810621) (lf 7453277321781414592534) (lf 1810621) (lf 1810621))) (node (node (lf 81000834017446539126980612) (lf 136354072682586) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 918844280247222326) (lf 103915460010125) (lf 103915460010125)) (node (lf 1745097) (lf 5903633718300100444168) (lf 1745097) (lf 1745097)) (node (lf 3162407) (lf 7453232291282698944544) (lf 3162407) (lf 3162407))) (node (node (lf 46730922074117) (lf 1053944574500093976) (lf 46730922074117) (lf 46730922074117)) (node (lf 9002857885867424759972) (lf 7896125307828606435400) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 57731139018789) (lf 6493929530858903093260) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359067) (lf 111061815083046) (lf 3359067) (lf 3359067))) (node (node (lf 1279039888305635348) (lf 1117002669220233244) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235326147) (lf 1117018066141347924) (lf 15235326147) (lf 15235326147)) (node (lf 131407411994831) (lf 84672327663636) (lf 131407411994831) (lf 131407411994831)) (node (lf 16644104216) (lf 909831585313407038) (lf 16644104216) (lf 16644104216)))) (node (node (node (lf 4630585349) (lf 136351925231674) (lf 4630585349) (lf 4630585349)) (node (lf 12416589991) (lf 7379535397975390371892) (lf 12416589991) (lf 12416589991)) (node (lf 14966972619) (lf 1130507971215212582) (lf 14966972619) (lf 14966972619)) (node (lf 3416479) (lf 111060741341206) (lf 3416479) (lf 3416479))) (node (node (lf 385035) (lf 136354878021734) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 1026937269984591926) (lf 7449600047) (lf 7449600047)) (node (lf 9224371956933029675210) (lf 87970057289736) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211569) (lf 10738270240) (lf 3211569) (lf 3211569))) (node (node (lf 7822230220957683957892) (lf 139651667558424) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825639449) (lf 8486466154184659615816) (lf 3825639449) (lf 3825639449)) (node (lf 135805726941351) (lf 87970325725196) (lf 135805726941351) (lf 135805726941351)) (node (lf 3228009) (lf 855777394668585002) (lf 3228009) (lf 3228009))) (node (node (lf 121506572181645) (lf 1117018062383251484) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182403) (lf 1117018066544001114) (lf 125908377182403) (lf 125908377182403)) (node (lf 811059) (lf 6789194534027151147028) (lf 811059) (lf 811059)) (node (lf 136349911965724) (lf 14899019870) (lf 136349911965724) (lf 136349911965724)))) (node (node (node (lf 13221798021) (lf 136352864755784) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 8412634130898297126964) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 138001057972280) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 6272631660065350516762) (lf 3211535) (lf 3211535))) (node (node (lf 3288473613) (lf 136349911056408) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 139653278367798) (lf 11879686289) (lf 11879686289)) (node (lf 52232909938767) (lf 7231979435594699227144) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522875) (lf 792723701350400036) (lf 3522875) (lf 3522875))) (node (node (lf 31338296188951) (lf 136354877718552) (lf 31338296188951) (lf 31338296188951)) (node (lf 9224227824150620029098) (lf 1144042961635197000) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 130307900137643) (lf 96766418878476) (lf 130307900137643) (lf 130307900137643)) (node (lf 3252619) (lf 11811815472) (lf 3252619) (lf 3252619))) (node (node (lf 1318945) (lf 918828887084285996) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167501956) (lf 1130504670667014152) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859763) (lf 111060607123476) (lf 1859763) (lf 1859763)) (lf 136350984929291))) (node (node (node (lf 13490004101) (lf 1026937269984591883) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131685) (lf 8486484157588052852788) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916693) (lf 138002265931850) (lf 14295916693) (lf 14295916693)) (node (lf 3195163) (lf 107762474844186) (lf 3195163) (lf 3195163))) (node (node (lf 1543675923) (lf 981883680853491736) (lf 1543675923) (lf 1543675923)) (node (lf 837768498751226002) (lf 1117004870256787514) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1859683) (lf 909801898499457032) (lf 1859683) (lf 1859683)) (node (lf 3211601) (lf 8191264186018032074788) (lf 3211601) (lf 3211601))) (node (node (lf 85232590957989897410068490) (lf 8633886960198017777692) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819316910) (lf 8634112166567665778764) (lf 12819316910) (lf 12819316910)) (node (lf 1941677) (lf 9395896332) (lf 1941677) (lf 1941677)) (node (lf 9060139032) (lf 909828285167910968) (lf 9060139032) (lf 9060139032))) (node (node (lf 15235113123) (lf 1144024268058198060) (lf 15235113123) (lf 15235113123)) (node (lf 129206509478091) (lf 1103483073708097556) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577781975) (lf 87970996813846) (lf 16577781975) (lf 16577781975)) (lf 1053941275965161483)))) (node (node (node (node (lf 1597575) (lf 17046790198) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 1117018063456993324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886822541) (lf 1130494776672829472) (lf 130305886822541) (lf 130305886822541)) (node (lf 140204310257855) (lf 828744800177422358) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 112711552868493) (lf 1035953265466703883) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 1026930672914726966) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 136353804878024) (lf 82472499068936) (lf 136353804878024) (lf 136353804878024)) (node (lf 3309863) (lf 7010591498306157215776) (lf 3309863) (lf 3309863))) (node (node (lf 83418980732527781374738436) (lf 954873077803057176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424645268) (lf 8633995070778330677320) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1603338648727093284) (lf 7453160222693544607756) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3490139) (lf 8191264187117543702566) (lf 3490139) (lf 3490139))) (node (node (lf 88521223397525) (lf 1144026466007744540) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 1117021364676280404) (lf 1613893) (lf 1613893)) (node (lf 140203773452463) (lf 6789122476433113088020) (lf 140203773452463) (lf 140203773452463)) (node (lf 774704900767711243) (lf 13153992772) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 2483200005) (lf 954873081225707592) (lf 2483200005) (lf 2483200005)) (node (lf 11879620745) (lf 7527172400960118521908) (lf 11879620745) (lf 11879620745)) (node (lf 12396576851988690042896) (lf 1130507971483648042) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3178761) (lf 909809593470238742) (lf 3178761) (lf 3178761))) (node (node (lf 1187975) (lf 136355146457194) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 981902372551442486) (lf 16040468655) (lf 16040468655)) (node (lf 9224371956382669815962) (lf 6789140484234552836104) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3473717) (lf 999887084515360800) (lf 3473717) (lf 3473717))) (node (node (lf 47830836387863) (lf 1053958868151468056) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638576050203) (lf 8412697192288196706376) (lf 34638576050203) (lf 34638576050203)) (node (lf 135255434215590) (lf 7231862344203410636812) (lf 135255434215590) (lf 135255434215590)) (node (lf 3457387) (lf 11409358890) (lf 3457387) (lf 3457387))) (node (node (lf 8117414157133615939724) (lf 1117021360918183964) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125908377215173) (lf 1144042962843156570) (lf 125908377215173) (lf 125908377215173)) (node (lf 2056437) (lf 101165002326036) (lf 2056437) (lf 2056437)) (lf 94567328563244))) (node (node (node (lf 319495) (lf 981896878281670732) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 7896161325630509187124) (lf 102816082665643) (lf 102816082665643)) (node (lf 14430134419) (lf 1130514569895690302) (lf 14430134419) (lf 14430134419)) (node (lf 3178773) (lf 7453232287984164061210) (lf 3178773) (lf 3178773))) (node (node (lf 5435957257) (lf 918828887084204056) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 136355146186806) (lf 1466419) (lf 1466419)) (node (lf 14967070927) (lf 855758702970912776) (lf 14967070927) (lf 14967070927)) (node (lf 3408193) (lf 7453313358275015016484) (lf 3408193) (lf 3408193))) (node (node (lf 31337759285257) (lf 17047683096) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 8486457149184428113996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 129207851638955) (lf 7231952416195958210572) (lf 129207851638955) (lf 129207851638955)) (node (lf 3416479) (lf 104465953177656) (lf 3416479) (lf 3416479))) (node (node (lf 10805805200) (lf 1053936877918666796) (lf 10805805200) (lf 10805805200)) (node (lf 57729259970569) (lf 1103492968507588616) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007269) (lf 8191264177221939052564) (lf 2007269) (lf 2007269)) (lf 900818890580885556))) (node (node (node (lf 106507) (lf 136353670029396) (lf 106507) (lf 106507)) (node (lf 1351106279510458404) (lf 8634103146174271488052) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 9003002017000365523092) (lf 7231754255613330292744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326235) (lf 111061009776666) (lf 3326235) (lf 3326235))) (node (node (lf 10403094675) (lf 136351521865752) (lf 10403094675) (lf 10403094675)) (node (lf 1387139475112869908) (lf 1117010367815008314) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6913024067) (lf 6051198665889813790732) (lf 6913024067) (lf 6913024067)) (node (lf 3375445) (lf 999889284209819684) (lf 3375445) (lf 3375445))) (node (node (lf 120409073868947) (lf 918820090991263772) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228325425) (lf 139654621397068) (lf 4228325425) (lf 4228325425)) (node (lf 1957999) (lf 909804097522712588) (lf 1957999) (lf 1957999)) (node (lf 109960491499544) (lf 999900279326097464) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 10773132750418740527108) (lf 8486421102795223040044) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129207314800843) (lf 137998642053140) (lf 129207314800843) (lf 129207314800843)) (node (lf 2089211) (lf 6272631657866327261206) (lf 2089211) (lf 2089211)) (lf 136351522578484))))))
set_option maxRecDepth 524288 in
private def p29905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41c602d86470cda41c286bc6030bfe2b3a36dc7450db5435607d81cb01060cfc1948173217a19a433c50d38e4a1aaa868c0fd2199433e15f85a0a18307ac86050cd80c612240a550cb81fa426a864c0870c021814145826ea18f195c05d50c5857e1692861c08b18914306300860501160a1c13850bfa12a193285ec0fb0285095e19f8256a177020c12b50b9a05a03fc0e150b78c16181c3008605054a0a8c854c2b904e53126300860518911b3e3af86cea1471d1435446538dfa1b7432950858d561c943284fd5810e03ac1489086989307bc160827291ab235447e8a67022a25da46ac8d5022604644d348d5927e046c46a47198ebe1c62608c6690d4d301e32e80ba8e03304481a8c068d9b1d7c380469785c60bfa332c2e3068906160c290a08bfb079c193d085206d06160c285ff0c020b6451342eb8eae1a6c81b4185830a3f52129c2e305f90616332869705d61b443ac86c90d9a1d8435c827505d242e481a904d180e198461f8253030a30dc6248c4f064e17f2624c233046e30b413b8c48830b413413a8661187e020c81a8c07064a313c0c2827704f631245f4824317b203ac81a8c070112180c30086050312417c00d80291846071c834842b019e102c15f8c5f086a318a330c0890c02181485b4185989e022413a86010c0a30b417e8241047a2f64624818517d209e461f81eb04e1061606e90a9206a301c8538bf901ee054484490a3030917f681a904d180e017404482750c02181461b832b0bfa30b411a81e904622f641388c492152056461f80dd04f201b45f48641214e1d745fc866101ee0cc40c245fda05a174c30585bf065e07ec18b904d0b8e180407f8bf905f617f454450b98d2e17fc3028379182142de13890b5804e40b2175c69705d542ce15c90b1858a16a2857c23d0b591a5e1b886658bfe180457042eb868a0d1c17582e905c6094c34b904d0cc942b6071843e8ccb09d46088bd9206a301c8558be901ce41fc85381a117f2308c0a79035180e039c83f81a11846071c8538bf900ba050c332866b0eb61d1432f869d030a40dc01f8c37046a30b2855c27b04f230b411f8c488d2f180c302904d1822022481a8c072156308c0c4905f01fe2fa45fc80d302a21a5a855d035180e036c0aa8697a152016c036863f0c821d6c3ae86970cc240dc61b818517d209ec13c8c2d046231220c2c0890c0618148538bf9023a062c0c250a78112180c30290a6a15302243018605006200cc5f48bf9214f03fc0d28186a0a70b2c15e9052a14b03a481850a38cc21d7432050a18c0e16b284fc53f0b414276073907ea137018c0a4509385c6424a82cc0bb20b21a92351c75b0d4542660aa806ca0db02ec8369036a12f1d5c34d50958eae190a844c05f2111424e17e9021068942463b086cca11f09dc846c25920df1a9483782cea117011c7f55089806601b2325c75d0c9540f62dd903d0e55421e02780a4a10b096434c90838eba1a92836d06d0d3541de02f9076a10302ec04a86550eb6192283fc087008a029283ec43518d141ee32c80baa0f310dc276507783ce089a83ac1ab03bd41ce0138272a06b022481a507180da000c0a1506f8eba1ada334c7570cd141b63ab8658a063021c0d59030a0d71d6c332506980ba00d406d8155206701b405d90330c7d419e3a2867aa0cb10ac0675041a0821a5a831c18b03bd41860e58142a0bf0684828505d8eb61a5a82dc75d0ced18b631686f5087d41663ae8656a0af414c82ac6050bfe0af41bd50538c0e169a345c68b03b541463028603209f02240c2504d8c0a17fc1bc504b8c0a41262ff837aa08f03f40a450458cd61d1434e5043828601b433290418eb618fa81fc75d0cc140f63b0874aa073022c81c4fe5811a3f9281dc2fb007e07fa31ac6350d3d40d63028603206940e6161826ea06f079c1125035820a0622819c75b0ca940c602680a4a05f03041bd502d8c0a180c815c089031140a630285ff05960dea365c58b0c4918ee31d86caa043408436641f383e207cc2ed5027813a10a2812c16f032d1aee3af86baa047179c24146c58ec21b12810c7610d71407e225846ca03b0504196474f8e9e16ea80dc6830e071d6438147178e2e1d8434050198bfe17b431246378282129c38c86370e1a121280bc5ff0bda164431250158bda19c62ee85fc8c7318e4338463d8c7a1c5c25250138e3e1ca436a50118dfe403e3b08716a01b16ec38d87590e9d402e24190098dfe1c2e3b0870aa00f18141ac835b05e609b2802c2ff20071b0431c870708d9400634186bd8eb21af27ffc0270052144a7fec4d3013a07740df4ffb83ee0b141364ff9858609aa7fbc2c104d93fd6224846a9fe7004c01483ce9fe30d647f6808b03d60b0c1364fef859e1a5c3ad86b486bb18141b1835c9fdb18141ae4feb80c203b403d4fe986c20bb418b482581160d744124fe7818e032c0164fe5886e102a7f1c0ed03bd3f862d285ad057e3f7e21d80ce9fbb132c2134fdb81da01841f1807a9fb3132c2144fd78afa18627eac5ff0c0218145884fd38bc60854295420b88ba117c2ec85c3062e0874105802c8ba315f42e885c31fa3134c1b586189f9f134c30c4fcd858a09ba7e5c1ef04d53f261f585509f8f132c30c4fc587d612aa7e1c45708b200b27e0c2e906e20d0a7dfc1ef058208ba7dec44f0949) (ReplayFast.packedGroup 6 0x2f4e1c18df88e03073407481df0df702040c581ab02e603e46c745fd8566017c2fe8cad1cd2399c6f580dd0106079c0e890d9206e410c72a869b02a21d5c6cc86a7214a09d412c45fd8566017c0408701039a0acc0438f291c26332c62190d901ba3a6c1bf904301d23cbc0a88db50356013485280a70afa13cc30c8421062211ec09c45bf8df617f42df8f071e0a331c72f8d47055a020c19f80dd039a00c413c825b0d4a1aac3ae87250cae1944049818f1d2e27143afc05b055a30cc78e45bf865216fc6f545fd8df617f437d8081039a1d7c7838f051a8e0ab419f827904b61b66352875d0db20dca4e2c4f11e3d1d7e159805f01023cec380c33f03ce0bae12e82eb0d4d1bee7888f4f1ce63cd466d8d6b055602040f380dd04f242322fece5f1cd234b4733805f056601fc13c85fc8dd3197412e46758b0a18a232ed0a30cf516fe04082b30652385c6508e131a3e037419f81e704f241bc12e43ef87de382c1918f0a87df0ca41908e1c87db1b7437441e18eb619d20c4d0550177428463980ba830b00a41ea40bb985205a4044816d0c1616fc30185d30c0a02ec82f90510312067c0138633030a1c045ec8c3717d22fe461f8243047e42ac6278319185a42dc192865c830b417c0b48185206a07841f683ee8cbb0bec4e241e184860782319c6010c0a42a21f7c169030a1824303842718d2412486b43ed9f9a30320f0d0d702da18243038bd517c22f4c19483eb084e316a05dcc29206a300c0b4816d01761c045ec8c5f186e308c0e38243189e0c941f68085186e078461f90370d3e1c9432e8c6117f61d7a1f6c2d90cc102ee6148bdd01de090c11f82d90cc230a40f080bb184e0e0462a40bb8b9e174c0fc90d700c240d46018169030a02243048607010a0fb41f783eb184230040e88fcd18b6109c21090a7008a2ffc0f390370d3e1c9431986fb017601ec1ec83ad005a03d40068c0517e600fc60e4c05a15a055c62b4bff983e0e0461a40bb8cba19b405d814301ee2fcc0718bfe980330041c08c04984330841c08c3ca0930fac62d4fcd86460ca461a4c0380ba017c6014c29a14230a4639c23917b931c682c825c98df022c7e64c6d858a168262dc5ff1561089e02f82269867039421780ba9837018460d465b8cb602ea614cbf12141306e248807a98330f8c2104c0f80be43525f8d0e11826316c63490eb17e231ba606cc0306423012604c427181210825eec16d17b90536031814c981301147ed4bfb98c2038c61141e183c20ac41578c3683c3078461f4bf18946435a0b6c16d20a61814824816c8d6b016c8194655865240da0b6d0a102da43820f0c2b3186505b662d8bf10caa05b430586090c0618140f08c13011241440c486b501fe306a0f0cbf10caa07825f8c16d01b6034c06f8c2917e2417c60c465582da10ec606842b018e303c158808300b602ec32a875b0c7e05b402d86030c0a304c81a8189181203fc5fd8033188305440364c0f857e31048618c0e983703ac07881c2981f05b46078089183531060f082bf018e306e0b686030c0218146098c4120e60622606c1d103aa303481a8c1a98cf0b54067416d82da4282625c4d520e131260eb84f482db41540b64beb855e40da44ec08b0572033a203c08d080d05b662d8beb02da227261cc0f1019d227630185ff0c0a2c1444e833f18820ae461c4c3b81d6033a61cc6010c0a022c1378c3185b6033a5f5cc5b019a031c0b686030bfe18043028b05067e4374620416d97d6415c0b64beba05205b60b68c5a8c5b180c300840b811a102a0b6c62d02da036c06f84f118511ad603282bb019d05b60b6808d0c061804316843708160e4c6338407081a31b401b805b07ba01c432187570df2111232cc3dd087d05b663490ef02d907862e785c70bfe427a0b6c16d056202040e6805b017619543ad86f518da110c1f08c7082db0734316808102da078462090e518e610c463641e18c0610dc04686010816007c015836f00b618146208c4921ca09cc61d82b9017631cc0f08c3882db18b4871907d21da0adc0e68c4102da2faa0f0c08b0cb21d5c34d86550eb61ad415b805b0c0218146258c3104ea09c401381e1044a0ca40a48c0898630adc1674beb870a312a0b6c08b0102016c05d86010c0a0ae486090c904de09cc13a81e118d2195c3ae862f0caa1d6c324808100b630c45f5803502d943b63168c7321c7438c87650f18652410a877c42d18d943b685090eb8bfe10ec2e785c7213f180415f909ea1930ae486443e984ba002c0b9416da1ce024c1f4816d001943a6874840aa1cf00c404b462d8c5a4382626d0950d4d18b663790e70596316c87382bf054e033406284a30c0618046268407081610341c98c6d039e020402d80df085e02ec633865507ba18b2626c3851899439e30486030c0e1804875808d0872439c20350eb894631a2874c01f019d439e20583930852007c06780eb214141b6157906ca1cb18140458601058a09cc01586030872102a871d0c31881438630385a4a0fb41f46394c638caa02ea61dcc3b056a0adc61b4c3b98760acc63150df84ea0b3a3afc42d01751d363af874d0b75437616c826ea1af180c2ff860521ae0dc458250db80b6436a039c05b00e5436e01a806ca1b3055406d82ab208541c630484f4a087016c83887250d3e089400580052085)) (q (ReplayFast.packedGroup 6 0x6ec14c8618837703a40dd80a88ebb0aa413b875b807e1d660f282fb04b207fc34a86a6829302ec0a4475783221d5607c83268ea70974353909704491d460e39068864f0ac419342578106095a32cc0df0cb11d3e21784428e93022441247478c0a3fc23a2c1c721b11cfe03f90e680e3016c038406d80b601b2037c05b00dd05ce0408172844b017c112409780fe025a12cc08304b105d6040817482ef02040bb409380fe024a0a3c05d028d051602e8144828701740a143f1810a0fc204ac07f01290976041825c8ceb17fc33a47378eb21d3a387c7590e1d1b263ac86c88e5b1d64396400d8eae0032394c7570e6d1a563ab86948cc71d5c33146e38eb6318a315c75b0c551b8637186e08daf1b8c36b46c38dc61b0a359c6e30d651a2637186888ce71b8c339471f8e521c7a389c7290e251c1e39487068de31ca437846878e521a1a1c8c74907211cee3a4873e8e6b1d2439a46ef8e921bba397c7490e5d1b963b086e48c631d8431847398ec21cea36ec6dd0e8d1c9e36e87268dfb1b7437e47258e4a1ce2391c7450e451a463a286908c5f1d7431745bb8eaa16ea3a5c7530b751b9e3a885ba8dcb1d2c2dd43918dce0e42318c6e507210036318800c8c5f18bc006462b8c5600325f5c05f17d5303607d805d20c12fe60e28bf88d9717fc3654c0581163fea601c08b1fed30060458ff88807023420140ad810e02b2054c087015114962ef85248637178c18d431d8bc60c72202c08d0809102604684088ac718042b1422f80ca08ba139c08b04e509ae045826a84db022c136426f811609ba5ffc08b1f9509c604582708c5317fc31446258bfe18921acc60506b1188e2ff86228c4f17fc31344b98c0612e22b3c6010acd12ee30184ba897b180c25e44b78c0612da03dc06100f5029e04380a6814b021c05240ab810e02aa0a5c0630295148e2ef85228a57177c29545278bbe149a294c5df0a5111fe2f0847e8acb18042b245698c0215a22b0c6010ac10c662f18318863f178c18f43178bc60c5a1afc60506bd0d6e302835a86af18141ab41838112060a0c0c0890301061e0448186897f180c25f418987ce0622319c08b0c652fee2f18fe897c7012c7ed4be180ca3efa5ecc16d17c12f5e0b68bd68e0305b45ec46ab82da2f8a352c1ab0db119f615482cf810642320a4c1491f15096e8658dcc83771a9410f4149859e1c040a48e691e0e3ca46ac8081039a0acc19f81e704ba1aac392867d0375052679d8e7f21960ab403181cd067e096c0a482ad03ce03d41938dd7032235d212dc0831a8e36cc13c80f90322096c32e81728e030b3c3808e691e0e3ca404081cd067e0acc0f3825d0d561c9433e8bf31d3a2fe48658db897f3020407c818d02e52fce031814901ea1ada380c7011e752fa6287802c97ab15bc30c49c585061d7e35f86af8e921aba380c2cf138a1d7c380806317d2411c5ea4be9855a079c07c8327031a3ac25eac3831b49271616789c51e2d2f4e06e9088938b079c1568063029203d435b8e7e8dd315ac2d646d981d2077a35bc0e920c60c9a352c5790c3106ee84d808101ea03f40b981911b7106e60dd861703711a7e1b3857d05391a7626981bd0d3718542d6467b8642358a33bc0f501fa0c9c335c66b031e0634685466b9a7206446d246559d4606346e0465187063a8a321c2590d561c943289063012516fe0c58fe287d309e413b8d42864f020c0e6833f0dd205ca175c0830d221a343a2875d0d5219dc1f442cf8b7e0bac7888f4f1e6a389c73982cf1d4e0c9c1c48f60864f39cc1678ea70102190c07083268c8709dc1208ee8864f079c155908c859f03ec0e58081064e35ac155808103ce09e412c86a50eba1adc16743278c863d8419380e51f25190e0f382ab00be0c9481b869d0e8a1a6c335875702861a9c0a982591b9a09d4852432783ce0aac120908f1dd10bae1758e691e0e3ca470b8081039a0cfc15981e706521b6412e42eb8c86195479d82ad0106079c1758deb1a3e0cfc12e86a50eba1adc13c82cf81ae0b3a175c32903ce020c02f82ad05d634b413c832685d70ca40f3808300be0ab419f82ea8cab0ab47828e5f1c16351c04181cd067e03ec13c825b0d561c9433e81730316063c7f18e968c87190c79d82ad0caa37ac194869f03ce020c02f80e7206e1a6c3ab86a704b209d413b8e5b048239b40ab81530cf6395234fc32903a20ab434f87018706395234fc1e70106017c07390370d3e1a6c39287570cda1a9c0a1825901ee09d433dd0311b3119560f3808300be0ab419f825d0d4e1a9435587570eba1c9434d86b70cfa19ec07286551c7d19ee19f81cd00be0ab481b832917a61bec07390df20fd195e0e6805f065242f2321ce5f0c86039478e46439c1603ec0e68f05067e020c1568643031605cc33d87450d5209740f28ec504820dfc785464381ce0ab483f870104ea41ba2dfc5bf1f15110637a84408bfb1a340ed45bf8b7e17f47838f05198e397c7058083067e073407d864302e6195c3afc3831d2d195e0c58083055a03a438089c50d4a1d7432b875e8e03020c043825d04b6079413a90871d89190e06e805b067e020c15686790cf61d5c3a286430d52097412d800504ea1c0484c8e968e03016c8528c411b6517f62df82b30bfa0ca46f58e171c26020419f81e704ba1aac392867d0e02) (ReplayFast.packedGroup 6 0x33a7e6c04501de00fc7e5c75904ea427405481b103663efe2ba86189eab008484d4f4f985a01b278fc0fd029530d682e9076981b192c346475d84f61d62070c0e11ea9047601f82fb02391b661cb83d28d4b0c94606439187221b9a33ec2cb1fbd0e26281856681c3038479d41bb8ad6159a070cf1703ce19f407081bb1cda0e240dd8d2d1caa038435245818c42160474546a58d4a39b46cc875d1cb639a40748c15182e30d436c41bb871a06ea783cf0719413c760ab8f6e81c303847aa4c4f84f6313a070c38d01c13c2e17183429e0f432c64840e19e2e03847838e671a5a079c33e4f0783763cea77dc3d30af23f72070cf5501c23cea616cc2d0c89397e07481df03623082619c593019d038607080e9071a30ca62ac02b07a130ce0dd8e54985315e421040e1871a03820a4c5dd0c31038678b81e705520384197814906de06ec6568e5503be1a940c581b11b3230840198deb02a203dc6148bd30c7e1904351903f04ba424c08e40e19eaa038479d42cf9f82039636b85ba81c3038472f8e8503ce039412082cf1cb5038603380e0980f301c8698c5481c33c5c0dd8ce9048203846194c2d8d22076a613c42b1bba10c46d98de2888b11141bb4643891205321f4c5670a06144410f429984ea02a20ddcf1703ce06ec06e8299185a0a640dd8f1702920fa4060864301ba079c15490cb184e079c02f8d7b1a3e072c630808304ba420c863842f09e235f2321c0dd03ce0aa426d863f1df6342c6bd80330c8601c277dc0dd184d3b1626d863e98d3136c31f872380da01cc0188d7b0c870f846bf44db83ce1a8c62a43e9853206ec78b814907d203740f382a90c8631a40f3805f0106432c68f81cb09e235ec6be842f180e196c31a8723044a050426d4c6983ce190c06e82a900be020c86581df1a3e062c0e580fb1afe31a4039863f20d6078482e86e3028a05d40b9907709ae0cf42988d7d06f218846c04c6987c235ea1f4cf1703ce06ec0a4864305320fa46348cc68c870374154808304f200c43214cc79a16057c6b143e9829231a40ef84cd038218541b5836506d20fa41bb82790596358c2b2890b066223f2634c1df099a07041b2836906f20ddc19d82cb0bda13c43114c5598c2097214cc2991d6119760b9865d04b9314e26786188d3b1ca4129429983763c5c0a4869d01d2037402f82a90106077c26681ab0362314c6108c55009e0a6262ac0e902da00cc0a88c0b09e238fc7208619039e10bc61b8e3120f60f745fed09500e10a66074816d17fa363c6ee8619053210345fe816d039613c46ef8619085e107c3718dd10dea1962629c0dd186731a413b8eee8d3b1a74033824c98530374154827718ad1a76074816d065e077c266818b035606c434e8c290c3230662f185dd06751a760f3805f0552020c34e82771b6203e45e980330c7e190482e86a30c5640fc112907704ba13fc08e811f0bd20d04129844d0e531b9435c469d81ba079c1548c5704b236c4353909517a506ee78b81bb0d3919f613c80d70cf91a7634e80e501ae35ea37ec5171afd1a7663482791ae906ee0dd8eb0853f134c0de8615183106ee14f81ba888b0b2c311429f81ca3eaa0ddc0e902920a7c78b81bb1866330c0278c6904ea02a42068e6919e611146108ca0888b017c1548083039613c467a842f08831b8c2204299853202a20ddc1491e2e1a746348275008a03a4054840d214a090403d83d90dee331c0dd833517d61a8437e84448a8f1ca42a341bba13a06cc8528e690482315462981ba998f42740d990a5198d1bde7b78dd702a638da34ec24703ce1bdc33e429f853e039406b8d7b053e039475c869d01ca33ca34ec69d18ef06ac7f1469d81ca034434e827504ee3bd484e81b3036230a463b8c750c311a7678b869d0482039406881df0366331c74ecf771b7238fa74bc5f50c45331e734824118ee31d40dd469d808a03447f181b10d3a23a4054856f0b591a762bb829c853f3c5c0f3869d053e30b66138d38853f33a4616908b053e09046348279184a03f4248814a985b3f8c266869b0381309e13c867c984b358c6dc8d1e87d323a426681c10c2a0d946638564853f079c1f4867c85370a7c30a829a8d3b3c5c34e804d0d4a309c6128cb901ce3a5c84e80a9036a06dc74e8c2d1d253a7613b8bd511d13a5e0f382750cf930267518db91bf11a7678b81e7181232e407380450cfa09d484e869d015130ce0f382cf855209dc1674c099e2e30246194e69809e03a414b8e1783620292619c0e918d209d413b8cc3009e02940d881b317be2f646194c738c420b2c1be4c0998e6052478b804501d209d4054909d03661bdc1238c291811382e01381070632087a6dcc32517d641146064db38596033a37bc04501d209d4054840d04ee079c15482411df201ec1ec8ef5088a1be437b9097210641dc12e8531067a3bec663c2cb06ed31ce78b8c6983ce19f2631c1b5036e1862389c7130e95318619e837698bf42540364c5b8c7616ea62bc1e5006a0964626806c989f00ec0f28093210a0962620c62106f930fe0d881b30c3130f661b8618872f0e5c1ca85da986f013c14c841f015130d60d98c2c986703a4616c6191853013c14c8c238aea02a2610d09b029a041c7f68c1f86ee0de41658c1d8bea209627286228ec31b1435c41bb808a426c01381070632))) (q (q (ReplayFast.packedGroup 6 0x39cc0ff8e5518360abc0f3817121b608f472d41ff81d639cc15781e703be06ac6cc803300da05c631f905d0d462fac1b8825c82d717d4272862680df00c41ee841500de42fc04a411f8b02358a07acd430eae36c2001c0b91e2e0abc0f3808300be03840ff813b0006073407a8d6b006201b431f864120ba1a8c325903f17d641dc12e85e9068205ac0b890cb012a18ac6e684ff023e11341c840f5839a3fe415781e70106017c166808f01ea42946e680f9006601b431f864120ba1a8c315903f17d641dc12e825909fe17a41a0816b023e113437285bb0d5a18ec196811d0509000e0708f17017207fc15781e70106017c00186dd04ba0cfc1a08d6b006201b431f864120ba192c81f8beb20ee17a412d81e108a11b7635390950e45000e0708f170172000c7c546a18ade159a345cc2d21b5000e15781e7067e000c12e818b0d4e3f5484a90db1ddd114607c81910c5605d404a811f09fe11441c8c3a3072116063ab8dc083ff0abc0f385811c4e0cfc001825d03161a9c84a90db00da381401881fe8b03318c157904306523e2a0ffcfd51a3d03d613a829118ae3ba205ccf1701c203d43458cad0d4237ac0ff80b9057a0abc0f3823f1d121b7472a81c91d0e160483b853106fa188474546dd9cb63f8c0c58c4f208a34b231ac59b0c4507fe07782431cda018415e82af03ce301c26d842b0d26033c0088021010e34b431a875d04f600ec6278d9903fe062c17c812e8d430abc0f390730172074c74390710b030af434c86a121061b7412e833d0b020dea839c0ef00c20af415781e7048639b41928beb0d32420c12c823f1cb6411c13d80871a5941c65f583250f27090c736468b857a1e4c07780eb01e2320c65c818f0d15412686590488d17071415784db0d1541be0e784f119e91e4e3c98ce8a0cb15ac30c5049857a324407c865c9e0f432c8298c91067a0974354906717f232e40ef8c2186ca30826bed06318c11e4e1578d7d1e0e41248328c4f047e1e4c7495065811e0af415781e70316063c335804701fa08fc0978e9305f200ec13d84db0d2607fa824cf07055e090c8248c4f20c941a62818522a0cb08fc6dcce051b723b7a824c18f18113c1e15e82af1e0e3f8c0c5837d189e08fc03082bd2092033c21584e7180e073c77b4f07855e418c6278c611e0d414e15e83769afb35f48298d390f27071403082bd208e0af43c9837d20c315ac82cc5850ac9414e8299057838a3ac2829c061057a021c823c0cf0856301a81bc1c5039637e26bec061057a40dc823837d2092033c21584e7180e073c6be50498022008433650479fc60af4822c1b1020f0ddc84d81071fd9301e15781e70106017c6035037a0aa0af415781df0316318468f8c0b03563efc1218d8f1c0a387481ac0f91ff7047426d865e98c30af415781e7186b072c3adc0fb0cbb318432e45fd84ea1d6a175c0610106411207acf17055e038407a80ef01d603c46568cdb1972320c7fc833f031e0baa07acf1701c217f47398cad01ea39541218c1b870239b2607c32917d503d61578fe3031603d46968c4f0c6b08fc72d40f5831601140d582431b3239b419086351bd608fc72d8beb0d3240fc08e80f50cdb306c0a54635848639b419081ab1b32074407b81430cda18d45f545fd9e2e03842fe8c0f186a3fec66d838719713fee1578c4f206a0abc627823f04863a4c1c08ede9e0f08fc7024c35811e0abc0f3818b031e19ac65c8ea7008e0cfc12e86a70cd21a5432b8df90cee08fc0978e9305f200ec13d81fe981f079c8318c3519b61d5c6078f06986b0abc6279035055e079c19f832704ba03d43539097213619ee1218ffa8bfb3c5c157867b186a3fe42fe8cdb19720cfc175c2eb03b517f678b80e1208e432c7fc903704863d847538dcd01f208fc774811d207e17f2823d0371c4e090c6dc8f60a06f0abc0f3833f04ba1a9c84b824317d60c847b74c358cf63c5c0f38c3519b6320c19380f920ea324261ac67b1e2e079c61a8d6b064e303c07a909b1a3d30d6030867b1e2e0abc0f3808300be03840438045048630d47f181ab036230dc7b08dcd0cc61a9c12c82750152033c11f842b063e3ba483d82fb039e23f47ca856f0876159261ac0e1048619ec78b82af057e077c0d58c371ec23e646e680f9047e3ba47cb811d0a6230d432f466381f2090c7b08663023a40d611f8ee8986f0abc0f3833f064e097407c86a71b82425c1908bea8cf7038478b82af03ce020c02f8c37206e3fe433d8cdb19060cfc81a467b855e079c8238d6b067e09743539097048619ec5f5504780c23fe40c582af03ce020c02f9045810e427413a8259210641948635037986e062c78b82af03ce020c02f8fe319b6320c19f81cd206b021c12e86a7210619a4863865708563284818c063019d3fee1f78bea98c707340e58e26986f062c78b80e103be30dc64182d11fed30de15f82af03ce017c6318c371af5318e0c58c629ff307340e28ea69fef062c84e80a5197201340c68c9098c70b4484e4c37810635ac6c0833f039a10c4638417389f21472005c0f103bd001661b8c628007002c31f806d00060014193400b867e0ac40f086a302e6002c12e4ff184963efe0758fd51cd2013c14881b31f7e02a20b9c33f039a05ca629cc531fd304c409c8101062d3f7e28485668ebb00e43ae4fdb8b0e) (ReplayFast.packedGroup 6 0x1ec3358f6f02ba0a7c05485fd1d2519ae0308da5184e071460342eb9caa36640ae879284b308fc07782af0486110c15e82590cd60bac6278db11d26057476f42eb9a16358c0ae8d3884b30abc0f3805f213a09d412c86a70d2a19b40e282ea8cdb3a4c6d2903b1d45110e1578c1504b61d54753815d1ec106be8248ca0820f03840788f17055e041c2218bd9195a2f7c67981df031606ac0d781ad1906313c661823d08a20af430c85a319f210c48378c0688a30abc3a944439cfe038484583d9008e08fc0788f17055e002c0c581ab035e06b433d8f8b057a110c6278ef508a219b470244518396301c21784f11ded110e15782bd09b61bd482a8d7b17da18642d18451088519ee157867a820f038478b81e70b7e041c656800b0316195415e84f119ea073c352410781c23c5c60b80f1055e08fc0838d991cda1bde72d82fb007e1d643ae8be304ea34b473c8045213a06cc0d880a9063e10846218e88820f038411f8f17182e002c0838c3d057a306a083c0e100063c5c60b800b031608fc0d981b1063e1bdc31582bd020d18ae0708045047e03c478b82af03ce305407c83271dd23d847cb803f05f618ac0548be308423e14621c56f0af2145c53f4c3d855e047a60bcc171843090c6564c178b7e03c415781e70486077c0c58655057a3c1c65081cb09e233d4352c42f180d197e6b58c4f1dd103d619380f501f2313c68545bf81e20abc6798ddd047e3bd401f82431eee1d643ae82751af62f8c84e8045036602a42ba84208b03308482943b986d20c5a112c08305620cfc63841b581de011c03d8243047e06d485281ab052a3fa405383b9000b132c2104003800616040028ccb01be3d0a059d041044d00162c08003000a3a6c0718f42800b16040028d4f000603647a140058b023114621800301a203840228243000a06d485281ab052a0a4462980a6800b038478b80030b02090c7978e67016636d411282bd047e3b347f1818b0362001432f906b0d4a041c709422584863cbc79a83211b6a3f8c0c5823f1d9a078c002822520ba197a2c0c0030b02037c74280030b02034c06f8d7b0006160406f80db01a216fc83a8eb88b7f000c2c08f1701c216fc06f80db1d72037c0688c16984b0e5c1e74c179cbe35f471f45bf8006160406f80db1d72000c2c085bf1e2d30560f38dcd0e4637022dfc0d101be16fa5f9c1e717e516fe0f38f931bba03e483183268b03000c0708581195a16fc36ecd2d01b23a122dfc0d10b7e41d433145bf816603446cc85bf0cc739540718e848b7f305c60a823f1cb600fc02282431f9639b22c0c0031e2e03842c085bf0cc61b746164c09826a13440df46dd8486011c06886dd0cdb03f433646dd984a036474e46638b7e1b7406890750cc51b7686586dc836b0a4c0da909c8dbb090c63b8c088b7f16fc36e8c2d9906036467946dd857a02cc1218c2d0cd61b7411f8c3d01aa358c81a8d42987b34e4751875d1d2530de61b80d501c635ea61bcd3901b23ae2616c2bd1fc6306e26681c106ca0dda2dfc0d10b7e198c72f8d7d19412fc639b871b094916fe06880b30b7e090c60d80e317e20af40598f771bba08fc81a8ef498370af46d28ea3047e03e4749803f0eb209d47fb8ffa981330240718e9c97e306340718ddc8b7f3f8c0c58c6103620af412184db0cbe041c2df463b89ce04722dfd0550c76363c0028e1c8b03306c2c08f17000602cc07085bf04862fc40f380b3067e0974353909717d60c8475180e31eed306e2c080e11e2e000c05980d120ea306c3a980b30cf635ac06c8f928cf7079c19f825d0d4e425c865867a983702cc12185bfa19616fa331ccb901c633ca2c0cf1703ce000c05980d101c2160432a8663048630463aa8bf19d4e038c7c9475583ce0c9c07c8da50702370236ecda501aa342a331cf1703ce038400180d10166160432a8bf10eaa198c11f811f823e37346b58f610eba3ba208fc1e7067e1b7408f466383ce011461b8c5d1b9a3d8433186a704b209d484e80a9036606c411f8ee9063e0bec5ea88fc8eab3c5c0f380e10006034405985810caf090c32accdb0eaa32422dfc1e719b6328419f8657182209722c0c5810b7e096e0f3825b067e0974353909717d60c8432a45bf8b0216fc3a9c1e719b6334c391c33f0dbb0c843a9462b81f209d43158ee90eb23d82315c1e70d6d1606831824309ff32440c68cb884b737340c68ea683ff139408ec5910c4502e615f80ce8007000c79d4073a08a077a002c0f90239000e78b80e10172000c03980051a5a00c415e82af1d8a01b2002c0eb00e630540b681ff0c7e436c0368e5b006e00cc7ea8e79000a36620b8c3e11d1101ce12d8171057a05b415784ff20ae136c31f80730c56160231dcdb918163efa315c16d07c23bbc63c8fbe8b033bd463a8fbe89ff0af41578ec521b511462188d8082e305c412d43918c7e10bc371425b857a0abc634417182e218fc0ffc2af03ce1a8c12e833d20a505c686d806d00e600bc01b803302e203ac15e825b1faa0a4405484d3072206d40ff444d87c2390a0ffc16d03fe3e9463c8c3c83ff021c1f081ff1d390e466f083e11bb9096e0758087057a36e40ffc063208d05c611e8ef907c23bd2001c0b90006038478b81711ce634b401882af03ce1b7403682590c7e09ec82e8e5b17d60c8411e8e6c82e3)) (q (ReplayFast.packedGroup 6 0x114425684f503ae136c31583470b02189a26dc4ad010201fc2de85df0c46227c2c28199115e1a1439d8388868f0dbc22884ad09b6224425c85ff010201fc041861903320d3c340882f21220d1a32ac1dd019d18ae040807f05f61d0c2fec689189206622dfc12b063916062f688b4895b020404284d509c213944488887089e12b22a8c29309e913fe08d819a89b702040428299095621e4227848f110d1146040808509821324448829910f111362e0856088634244340442b85c60d221f7c1eb04d90e26042808305d506be30f8358823f06bc1f7811f1e210a7e04280830afe161414f42fb810a020c2b9856b113e22bc175c4fb0aa50a7e2a888ae8533112c2554293810e03a4067425d898a12f212dc40708160e4c7ec41cf84b6072c0e7425b84b6379c0e98e7484b707440e681d51bd9073e0e781cd1c5500de01b80dd07be01c212cc4cd0385080e26084cb0306004c05341b5808a029a0d7c3ef1c4d05b6082909a823f0ca41928f60820f116c25b40f9820a060207ac093181a076a070c10b05da060205cc1d10652050a058c45b0982137425b407381fe067c0c0403f8ada0e22001cf3b0006038478b80b9007e036c06f80d31d7235ec63a816d00e638fc0a88ddd214a0a5414984f30c3101ce74282af1cbe2fcc7c9403f817200fc331803f01723c5c00180e10162432c61b80d1055e079c0d7823f0486011403d8073057a03d426d869301f2038c336829f053103e67bb8ddd02ba3ae207ac2bd186e090c11f82af03ce427413a84db0d263eac071866c80e70abc12d8c10807f02e4070803f00e632b40da86dc80e702e4068803f03be06ac05880fd029612448458c2c807f03d405c80d11e2e0abc070803f195a3664736823f0ded00fe07a80b91e2e038405885bf01b203e482a803f17be3fc4641403f81a20af415781e7047e01cc2158d0b1a8600fc17d84db17c61a4c6b886fd040501ce15e807281f3038478b80f5055e114411f811f01c23c5c07a8451047e3f8c0c581b303620c7c31540f5817203440708c21020e038405c80d11e2e0abc0f380b101ea090c78340b18172000c07080b101c633cc71f824302ae3dda058ceb101f202e405880d11e2e0abc0f380e104b2097415e81df031606ac3ad843084b30344083c24319e6036483a8c8281f3000c07080f91bf2369408381531d4503e605c80b101a23c5c15781e7000603842df80d901f2096415e82eb20aa32846c78c0b1c3a347c11f8fcd1c090bae0ef818b0eb5096612c8e2705d6387212cc2af182a054c7b740f984b203e405880d1055e079c07a81df057a062c32e44319c7e036468f442b9eee03646b1425d88a219ec7c5425984863242083c243197103d606881e703be062c32b40b98006041c07a80b91caa056c6cc81550bf902e607a81071e2e000c05c80e082e314445f440b982e202e412c90cb057a40dc12e815509fe301a12ec2bd0856301a12cc0b921a205c481b8659057a3ac40aa8c41089905c60b880b8844b3eb42178faa82e3432c0b88ff9070e079c157833f04ba1aa436d8df906520dca0b8cea702aa389a05cc05f03ce0abc0b880830172414c0a6833d04ba420c2448eb1038a056c12c90c681733fe42c080b9044910ae75c842f1d7502e6215817100c619540ad87571d7234e4218808701d602e475e4655885605c40318ddd04b210c46f190cd057e008461d867684b309646ee45819b9a056c753417182e237e40ad8d8e82e305440aa8da481eb041c78b800301c203d40b88d99055e160473681590bfb432c6f5458181e2077c0c581ab047a34b46278e5a82e303c40a880331bd6077c2788e851d0e05c42c08e7282e310bc157805f0106075483d909502e201c2193c713090d03d607080031e2e041c07a82af03ce0c9c15e85fd2196195232fc5a30c31195627884ff1c82073c60345fd81e2077c0c582bd18690c9e19385fd1ec205648658e268bfb0bac7b7432781e20abc0ef818b035617f415781e7064e03ec8658d1f189e08f4702444d9c7e10c472240f581e20abc07a8655057a0df42268cc70062136c31f80710cbe0f846f0815f1ef5197e6ee815f1eed113622682bd010e40c421584e70cb2073c7bc815f1bbd196615e8c06889b113470e815f1b1d195607a865503ce0abc07881df03160c9c07c8c148cab3d840af8dcc889b05640a88dc081eb03c407a81df099a11340e0836520a5113607a82bd055e397c32a8e3f1b1e00cc26d863f089a01c232ac1cb02a237742788c0704b310bc6ef40f5855e079c12c80f51b9a35ac0c885fd847a197a221c6150b4903d607881df031608f407a425981e2096400984431b9a054484d8e2688870abc0f3833f039a097435386a903be425c8338c0f17e61bea12cc0f102da0abc0f3805f04b2110c62e81df036606c430c82951845110e15781e700be0cfc0e6822504ba10ac35386a9212e419c607844289ff38fc2178e408887021c0ef80cf00c61bea12cc0f102da020c15f81df036606c412c8f9318ba3e6421884f10c323e5414a81cf01521b8c206841f0dea19647c24259839a089435b80f91bba10c46f14107820e096467441af9972071464884ff029e06bc32a425981c2000c78b82590486432c7588f1d1c6d0bae15781e70e45096611f80ef055e0bac1218259088606e415e8087008a) (ReplayFast.packedGroup 6 0x14042924ec58036003c09a81311d7b178c73645418a82172429e4031806240ca75ccf2d04f23d22443c031110e0252729ceb91ca6064469b4eb98326063469545b38b7216cc2414c718bbe31c2751c57d014610a273ac01f001e15d42b983d0994f17cc73a4c7d8196007c7514c7b98f631f40c88ca698f7064c0c68c7a9d4f07f428f4ea38aea15ac2024e939d263342682c5eb089234142374e9d8ae6148a74bc4f90a313a4e1ee8f689be3018c0308df09d1701847db83e119d9088e86d863f04461b8a6f8cd871be23a2c6458c8782ae321a745c06300c2057464cc14f193137c60318d8700c2325c64481531965362600d800f02620da409a4d879b0e05840aa815b1b11361e6f88d9f02b2361a6f8c15102be37c2744cca3029e324a743c6bb05fd3a161948eaa9cf305540ad8d909ceb01942c585409ce70d8430c4e6d86d23f3a72fc4c70c31396e08c8e451cab309c34b4e518a0214fa722c1190ea5390e2ea85d903f139061b1835897fb10fc5fe86f89c570114073807a8ad314242b44e278186030431085a09c270294054889f86ca3f3a1b9c4a302ed07560ea82b706e50aa6154889e828f072c07d81469c0b03a40d080a49bdb11746f5c39b0bb5379e21c8559073610126f1c6551b1d377e39d871c9b9b096c7ee4dc18e721ae24b9c3e70a9923464b98dc111a204644d14dc18226046c49d497391f225cc08a8a629b7313ec27e8b708e2f1c5c0cc4d21812234826d8c58b0be6188a180c3a908e61c14384872f0d8614742db83009b330ea46cac4fb0a3116c62d885b32009363e26684f49afb116c2464d7b8c2a184c0df81bd009a02a26aac5010a45350e37887308deb149429180570de91bde27d86f70a9934f627d872b0e721532699c36b0afa028c1504d2987620f0c0164d21833a406c23841858026061268dc0510159341e046808b1fbd146e27d851b0d6f1adc3994219810e022c2bd82190545341637f870b090933e60468087004a004477d842299eb023404585c90375336e08a87528d9717cc3654cd3821e11b2663c5f10ce1330e0468089098e12ea65cccb91a42103c68d4cb98822104c7194cad855e1b8a650c5ef0ce1302e2b58c0a98f30eac63bc74b18eb1c1c2354c718ae61862634c4d3084d318e2c185a68f4b13043d247eb899615d43f54c618a36317e39786be98bb084414d4c5785c2044c17f4c5385c20bfa627cd6d04f63baa626c27b04ee3552610cd3d04f23b4a3f5c08d010e109a3d5c4fb0a351e96046808909c212ea3c4c08d0112130c61047758f4a1eac3ba811b0f111eae08a81130fd51e963b687a502321eaa624c5eb2039310e2f58141022a1214804846c987b09541f58f351c260ca47824c3b89f6095461bc3eb0aa530d62258c3182324012616c2ff184f1b0c3844c09810e00840088089181206e2610c4550979306e26a8626982f1354253434984aa0d242a78c158e761b4a608c72f0a3112fe046808908b613a425f4c0b811a022c82c4c079816301c6d081911a65303e36786c69817302c72847618ec20cb2606c5850b51302e6ca81931a51301e0c6818f1a092fce02880a88b5f16bc2da848283eb07d40fb85da97db03ac14580a897d30d540c048a185720a1c0f5826a90c3012403d47498e92228474b886091431394430c37d057a16aa3a4c1df091e307c2668c730eca12443a4476588b616023a4c2cb06fa31cc249833b0eca077c1b4904d183e0cf426688610e9221fc3154861a09a0da426685e30c320b2c1be85f518e6307c2c885850b1615cc2bb85750b462f7c00e806100c60194423826d049212347f681fb088e05a444b846b0e0a1bfc397900f11423f1443088ad89f61472450c8a1115a21342a1851e97bf21e406780891fd9211e423883b07522182423c3ab074a211a45cc411081e341a45ac7030e791d962e682ed0ec9227e13c889e915f014c09a489f8126421485d489198e616aa443cc5f0c9921e604582c3019d20be2b785628c83131c0e0462f8c5e1902412cc4d21751f3e0f390ba8f63015c016479383ca09ec85d476586ee0de416588248ebb027c1504105820a052a3adc35505860dda14ac2950eb303ac054475789e212e23aac4f90a351d4e224846c8e47132430c471388b612e209cc0ff030104ce09c801302650a0614088b88dfb0b0c1be46fb89be101237bc5190e5a1cf232bc5730b590f5e32b8416879b0f3400b83d68deb0e4c1e746dd8b92149235bc6c305f91aa61fe80b08d4f0bb47f646a588aa11fa349c21906390e562ea85250a46015c1ca83ce8d0b1ce4356467ba0421a5a33bc26506b919b638186d08cd7140c2b04663898a0ff425b465d898e160232bc7390dd516060be84b8896b141c01644ad8102021414c844b0e360d1e381846c85f7141c282802c853f115425b4281853e0a0216dc2d318610a0625684e7068e1c7439d82fb0d5e1d9403e807f010616a416685810c4a0af406782db05021f3a256c657053f0d1c38e873b053d11461b18618868f02040428347088e1144255889088a312b41a385cb0c4616442c984510eca01f4040808500fe020c25a84f5052634aa25ac4630b96188c2c885930c4e12d4315818106aa13d41498d4e8cb318ac3144347868e1ec425684510eca01f431586578b02188a315c5930b22136e32a84f4868f)))) (q (q (q (ReplayFast.packedGroup 6 0x15cc348857510c51a462ba857700fe020c3e2856b03fa21a4141868507111a362b587f70ae61fcc1c487410de2021403f85750fca105c2bb87bb01061d0c359868d0a2e0a0a346c5730fe615ac3fb83890e7a1cb427d85750fca14641d387e10756125c3f4465b86c20d5a326c35906be0d8c602464981d2385a322c5d70a7d155e281856d0a4915561d588ac89af2e6c1d58b78836b039c0da439188aa12e21b9c50d00590ace0f78c02855f13341b58ef883d307a4117429784ca0a72147c0510149080626981c283c3193434a8200838b133c23f41b389ca36c20a2c44b08d503762598182817301fc0428d46807300e405c8f7307c23dc205ccec50072037405c414383a6050a06ec1b3019202fc0328059038a054407b8763051e077c278818b052e0f8478c8f571f660aac06e8bd303a618fc83581e10dc6051426b837702ea1e2c0be8e80852f054403280591e363ed47ac8fb70556037c5e981d307210a3e0e28065051e3c6c7da8f591f220aac06f8f06851f01941f08f191eae3e3415580dd1e0d07160318e3907c238f20d9c28f038a06ca147c3d91cea0a2e7c98ee883ab08f429241b389e606cc0308bdd019202fc031801d03be18641b2836b04d608f414583e11c723bc46bb81d51e790a2e0318e3d1de63cfc6bc81d582a209ec3b741b380c22f740d98575038a02fc61f81de838b0f645ec8c6a83670f6405f800f014e0a5405481b306d63cb42f085df17b221d463240b9807202e475983e11d6d02e60e2803907c202e476280db00660dcc0318e3c838b02e401c8ec500c638e40e380db00663e5205cc0391d8a056c06d80bf00ca018c00d800f0316064c0c680b91e3238e46bb8e81038e02940c08275067a07147ea828b1de23cf486d81e3055e20920e2c01b03020cf40318e3900ca3c647ab81d517a643c431f8f8d0d462fa43e78f3c81733b140c5803907c207140c980b91af1080e2628426817302e401c8203017e003c05380a50afa006c0c184c500c22f7420c8c6b0c31080e05f800f014e02942be801b030613140308bdd07b210845ec861883ab006c15582b3055e3d345f48f26838b063474140b980723b1405f806500c6003c0ea81c50316063405c83dd07c2080c7298e5d1cee029c0528419051e0a5c73f8e651cb202142168de9055e1d4205ccd7701723a020e2c0391d8a036c0198063038a38e41b9c1c71f29071601c8ec502b6075406d803300c60f84101806d0c8a1a440ed81c7038a37a2101c0b91af1075630b84f50c2a00e4762815b021e0f6400f801b001e023c0c9876906ca06e481584b31fba07541ee82031dea0f3a101c19302b6036c7ce8411110d07560318e3900ca3c640e3815b01b6032400e836506d609ac79e82af21e20ddc7c641a9838e036c7ca40b9817e006c00781a91df6029201cc0611d8a33440ea8039196e33ac0308063193e071c07b814f028a19a43478bdb17ba02fc00780e303b602e40c58193031a320465580a7014a080c7eb403980c2018c64f84f119da074c01c888b00c2018c64f84f119da074c01c82b507b2123c7df806117b62f7400f800f079e3bbc736833a856b02fc0ef41d580c233ac7628063193e03dc5ed8bdd0d1a05040a7813f196e13cc2788ced085e192430c8577085e01940308cc50f02075415582b5199a168c67841d58f0a01940308cc50192016400e865b20f6419c36d909717d63324135826d067a155c2aa8ce919e20dcc0ea8cab06aa33623c2c0c900c200740418085199233a42ab826c8f0302fc030800f01b2308c640464980ca018466280c9017e016400e81df03620d941b58c8104d601fc06c906d199100e60308ceb09e233b421784f300ca33145ed8bdd07b2032405f8059003e003c00e84991f7e3bbc1e78619081a077c0c581b106ca0dac640826b00fe00e406c8095199232b4324468d80c233ac0328cc500c6327c06480bf00b200743b1878109e613c467681d3085e2fe424c87850d1a10340ef81b106ca0dac640826b01b23324157844097f301846688bdb17ba02fc5fc861903be0da419d4bf987b201847c28e7519c11e060308ceb1d8a32dc07180b90d1a13247628061196e33ac07180b917b62f741ec86190aea1e0473a8c7d19c2103c674468d80c22f6c5ee83d90f0a132c7df8eef0c3102e60308063193e071c07b8065198a032478281db0d1e1a34334905b017233641bb833d069e2fe46554f0580c2064c64080bf00c2006c007818b031a3c1405247858f0a0f64030801f001e1e041e783a519c13e161cf8fbe9d8b3e147628fbf80c2338467583db19dd3eb61ed8cea9f33075c26a84f49f2f17dc29f487587b221d23a2c3290e893e560aa8f4e9f0b3e147c9c3df07ba3ed27c5c27d012d3e167628ee99f3e0f847d04d558ae63552237c6cd08dd3b167628ee89ef3068c0ef4ec580c22f741ec8ec49e9309547e04ec588f63b1279dc7090d860c12796c06117ba186278ec0cb0192007c316904b017531ae63583dd18c91e4e15787928a3f317c28f4f11855e41da783c1d121e13c166558efb86c6060277cc5770c313bde1bb8cd897b3007c00785e10bbe0f4a0c4c18917b132166798413190921d6423885b074e21d277ac4990f2d3bbe00f800f07a615e41e74ec5803e003c1e983cf0af23b12774c061191e37641f08dda9da7) (ReplayFast.packedGroup 6 0x2a345bf89c302362f2c17583ab0e7a1d0c35e87030d1211c40cb85b907160bfa195c531065506d60da82a49a9f13042284d4788c605fc25c4d3985b216b25fec3ab1fe921d6263817d10e91d761b184c505ae14f415a441b8872168215ac2d706c6106c16b82b508a2171427a835d17fa077a20dc41b0eb90ad616b808d07ea131415a47518ea2189a695c3a9113933e6225844917491d7616c82a0856b0d8c27a84510b8a0d5c15a82db0eba0b2c2d4475d85b61d7406744518c0a1142675c5ff0bea176a611c2890b5121a62f588688b030234016812f0b012ff60c180c30052102a1a3c85310360cc401c42d785ae0d1c307cc230b490d1e5fe834706c6181430784cb02922e8a1a3c36304be181412883e719d6183c26581490c32177c5e88bc11796270c08d844b068e0baa307c3630c0a183c2de8fc68c1f0d8c12f860518420474313840b06a20e641cd83930bb62f7c307809f085133ae3028ceb099605245464ceb8c0a308426584f510fa0a4c12d4ccb804e00a413980cd081532b60148017026931ae39d82ea98cb309c2354c4d87761e02610c01f1841310e22e802c984710e420583930f013086065840a98270b6c2d44c05a0423c2a5fecbfd0b49300e383873097fb10e41628bfc97ff0e6c1c9852297fb09cc015840a97f30b8427e900c97d314045f44beb842214aa1a3c3470e792fa62f7853897b30df47204bd38236046446c48aba1361232451c5ed023922762258299202211aa43ec87d02392246313887d8b7a18622e8c4390b510b5e2e882d68fb70b0c6f145d18fb613142e847db811a0fe41fa889101460dac0bd889d04e621f415c87da885710ac8108252913b00740f582db05492246262817d0ba3174425c48878e6e1cf42a9487787523fd216bc2d7098a12e426286030b8621dc30c487d84e603240164877851216b243ac4b90b86180c22847f78662314a16bc3f50fee13141b1826302fe0fe404684f503be02fc04f82d690d31cdc39e486383be13d23fbc7f70302009c00d8273113a42c2427c2d90561212608d84732036065a415cf3b08e50b060f782c104e520966ce837f1b411fde0608273004e06023f2c5ed0c4d0b5e16b802c8fb7083c15242d78852015c16b82a48fa7177c30c47cf81be2ff207ac6051c25035606a80f481fb03f470542a981ae0aa23e3cc4d184119362eb864c852f15c414b47c180763e2a3c5c4cb19f11e1615e8c388e9f112462142b18aea16b2037c0d900dd095e158825681c7038c3a740b9898e02e2351c4c30d451e062698ea28ecb131c3b2473f81a61cfa3b7c0811825196e176865a8cd715b4335421986ce08622adc55b18091d8e1608bfe8e8315dc2b585750de21d0406180ab01521ac400b84088e8315dc2b585750de2101c20286b1002e02b2378c037015e02a2000c56b00010026027821e80030004004807f010a35d2348c26d058a0ae42d5468d880e101422a8581872611fa140c407080a00ac1cc858104e10026004800100fe020c6a640b7848616aa057c015002e012613680cd0809002634680090aee0acc05b80af05860b143148048815f0acc348840d04da09bc0158409080a10e437180498ae602140418541050202bc02446e38c26188c31485cb016b0d5425c40af8e861acc3a0404989fa154a000c68d00120124000861301d213d2000c5770d221034054804d008a02ac0c580af000202d4040808501061b8c7338ccb1b6a068474d815b1e9d1b8e20680a9009e011400a82b30f0902e60be84ba80931a340048691081a184c02480c301ce101c202802b002e0e4c1cc84b90aee00dc05681a508fe1a34348840d015a15cc10f80b880931a4420686130aee2fcc05580a9002a005c022804f0092102420280cd04da02e2358c6150c2614f60be838d897217647f640b98d22184c04080830ae602e41c68e57034213d21c6c3e5071a21241d28876871b07f43b140b98102021403f8083082e398c37586f302fa424435980b30dc502de348808500fe020c3b78573114607f414186b10de2105c1d583a710fa125c42740b38102020c2154049802e01343528408806f0304061826d00561012004c68d0d221034040808500fe020c2bb87810012399c6a78049009e0a5470280371e510126042808300fe353c2b986910aee1034766804901d60a547a28f4317e6011479c8ccb07ba145c1f288488093020c042807f1a9e1a442bb840d1e52012407488910106021474d8f2907063cd2024c07f010602146a780811cce02ac0d08037871a3a6a004c7810aee0acc00480c104da09bc0f582dd0102021403f80371a5a0d543e080ed049100de073824880131a342bb82b30f0215cc00480b7010a01fc3c580b90a7a35643e381eb043e09b46bf804900ae0b146418d711b0200dc29880b28a7b01fc04282b30172168c15c8d7f1b0209b429881f70a7a0a023e3c07d049201842d587c588760b1406747c1810a01fc6b58d59070634e23c5c2b30d2210340548015008a013c3c2c26d057209223c0c68d0d2215dc206808100fe020c21b8405080e00ac00b84b30f023494054829501d239841c68e4a8f03020403f826d018202a4695476f8aee1f4a3b1c3ab0f8d1d462e683568e8301fc04187db0db622aa371c07f010620ac3e086db83fa0a0a351c17d07211a5624b88808d23)) (q (ReplayFast.packedGroup 6 0x155439887330e0e1b0c5e98d589b0302d42bb8575009215cc4dc80b50c2634044b58d6b07ce024470b83a50ae62d3424e8bca9ad702d42bb85750092267c680896b016a15d42b98b7503fa2dfc7258d0382363604456496b816a15dc2ba80491a0625aa6a1c1190e8534fe7058c529a0734fc05a8d030756340408d85770aea01242ba85730aee28a424e83cd0266373a69fc0b50aee15d45014d03816a15dc2b98a208e871d0c3984d01816a15dc2ba804912f60f9c05a86130c2a15cc6808a831a060eac04884170dd61bcc39c868905d609441c681690332075c30984f49a0715d452e4d01816a15dc4e940498c2601243584b958b96189a05acb950169319e17087290fed30b617085e90dc92e56262896713012dde16e85ac96c316dc2a644b58a5614941e484b4907f00e441f49cf85c20bf24ddcc5f060926d686285ac934f433c2d6498189ea2604431499b83aa19c24c0c0f10b5925fe08c88ca92df0b7406749678c0a0d940be8d9c92cb13ec456839f085216942d6808f0afe0b342a6868505090e2e38287090e5e1a241c588ac9193046c182882b0d820e7c3438429011e06723aecc2d1c890e2e0ce839f011e10a21a7c7090ce6058a1a5c2dd18cd04de13d82ea816b02d41f3838b1b620d3c6da8137069625944d389a51302268c4b781fd09fa258c35f873b0a9a15fc4d4853d8bda188a1a5c0b5071636d409b853d069628245b08ab9172a07f404889630d7e1abc6b58284869718141f3875d119207f444886bf12c60d2c55d496385c20cc417e48c98c0a0d2c505487585c20cc40fe82fc8ebb18141a58b968a7b0e2c6da81370c0a0d2c5344137816a0e2c1a78db1026e14f43ae899b12ce26ec4c289b5075607f427c82e106621ade35b851c8ebb0f9c1a7896309f621d43ae8119112223240fe85550e561ce42a6857f0c4617942f685f5130e26bc17084490dcd258e1a78605069626da43ac4fb12c625fc4ce81fd05c20cc42f6887505f914f61a78605069625e21a7c605098e0d9429e887d050104de1c580b5139e04dc1a74447882e350c28e434f87ce046c680834f0756111c0488e56888f18141a58a24869f36c43028aad16ee2dec17087f70bd213e43f284c10d8616ec0a48447069d3406302834b178d33fe1d580911c2d04de05a838b139e046c09b875d87ce1d741d588910e0a11ca448c4fb0e7622423aec4fb1b6218141f3875d03fa27742ee84af0bda10143118399073615fc2ed854d05be1cf435e830293bb2abc5bc82e1066217a417e86bf0d721cec372854d089215fc60e8b668ebb18141a58a00869f0d3c25c413787ce0e2c6d880b5139e046c55589dd0122062c0468a1d0eba12bc3f2840506ea00ac00f8029002e033c10f80ad026e33fc680827705ba340a50ec11b1bd22f0c56a84fd0bd20b8462984c11a7d277650f8a1d13ba17b427e8874955736e45b98aab0bda21d643a86be9c270cbc80a49dd8fee2772555c7f7155534fe35c86c10dca1a1c70949cf9b620f9c69f86ed94b2273c53f8a850756024427c84170dda1cb438185190a862a2452584951fea29ba69fc3e71a7e13ec73083ab1cc6024420b86eb0e722246448854c9cc718141a589d09cc318141a58a5a9a7f1814540834b8bba12bc2f687e5080a13041cc839b02920d2c2ed48758e76188c2bf854c871721d429e838b135636d469f4e5d809e02b269fc38b016a21d4535853d16ca2e8c5068b99012207f45cc8b65095e10140158017072602b410f8d3f1cb30e9c4d8c49d16610e2e43a853d071627046da80b510ea14f41c5897b12d6267c4e189b903fa0eac2aa873109261c1c7fa89b08a7b131c1b2853c871736d405a838b15160f9c5be8a2701222f241d58e578982385a6f5c4c1029121261cc8dea871736d41c546f18a8208c42d5438b898221241f380b50de2046c0c58d471cae02441c58e1717960e9424e8b4c9caf2dfc5ba81fd095e10140158017072604dc10f8dad1c970ea424e8b229093130442486f09c83382c17f48499a8e02d4501811b031618145148a2102920eac2578405002e0e641c98137097205a41a78dc9070e212270bc11b082e1bb437987030d1211c4709c4ff088e05a425c438b83fa0eac1c54e0b8e861b026f4c33115a91bc63788db597fe12bc20246f1898202d430283e7151a052454184fb14ba0eac4e98091082e1bac39c854d0afe110a057c091082d012602480af0de20d940be81350381367625c8d718b8618626b5c2cd0b59353e4e88a8114b602441d583d705d521d605a875d895e10140158551a16609b2257c4390b4901260138029009102d61b18605011a1d7443a80b50aa20524257835b1a9e228c202801f05b616b26a7cd6b06f915461b1875d10ea02d46b586051a9e15445d14d4f86c61d7443a80b51ad618146a7855117a1353e1b188751ad618142a88363151a353c2ef8d710236270a6b8cb7f17960eac6b885551b031cc439986c30e0e35666ac83029ae307ec16c829c8aa30234260887d080a007c16d8551054135ae06080cd05a610141508017014d35662dc8470912315fc2d247438e0e11ca1c5c5551a86105a05ac38b0e8602d45d1438b87161d0e2ee8d4e87170e2c2ef8d4e87170e2c05ac3630c0a13046a788910b8602d21c5cbd104a21d7443a83e70982353c2e184b902d2) (ReplayFast.packedGroup 6 0xac014801707320e4c2c0847f06ca067c30c85770de6401c1be85cd0239260650c88751599259627e8bc290d300a400b812e8e97013407580a48de73fb41ac82c304d902d626785750bc21f6c22880b48c93175c1ab40b5899e15d427a80b50c911b8e28382070a4904de01b86a308aa130c6a381370aea260216bc5f70bb50ad64dd88ac826f02d4202802b003e005c2c040b58186218a024c4c308aa015c029847e806f0b5c2ba8037009217743ed82b50169012609b8049173d183e2b98bfe85af04dc0248037080e2e7c4518ba08093183c02482d7006e15d405ac6050169183e024857505ae17743078450809300dc203843900921ac62b985a4809300dc20382d7114610241c98017005200ac09b8049043e29ac3798b9916ca28341d381fd1dd9012645180cd0bba0f9c2bb836308a213342498049030609445ec8b8905be2e445cc8abd089e13ec43482ea895f113c50242d7806e1b8c2578a21026e00dc1f3874b0aea0b5c55d8b97141607f426586b112c91d2e1f38407023a17342f285f5171e2e5c55d8b8709f60b84198844f0e9616ec39b871f0d861cf425582fd05d605a40fe825106ba282a510c137174522461be835690fb0b6415244af94d204de01b86e3026e00dc610808d095e1f9445183751442101a257c4af026e00dc30288910aea0b5c26584f503ae192443e836515122b7c5128bc718ea26fa680c1fd1191224625781371b6200dc203811d0bca17d45448bb1179a2b7c5e38b7b089213e41708c78895f04dc01b88910dc612ba448c0370c0a228c203857505ae02d2257c037026e12bc2ba84cb05ae224263ac1fd066223225fcc9dd1b29287622483a91b32277663a8730895f00dc09b8db107ce101c20480cd023a00ac00b83930b9a179450e821f04da340425786151fda05a45fc89dd07563bb444e81fd14312fe65db8bc315aa112c5fc82988ea3185c26687509a070eac6814d4f889634ae2248ba693bb13ec4ee81fd1401340608e85cd1a0218547f68169150229ec1c58a5a943b00dc203857714391b8e2b986e29443033c2ba8b769363185c214474189a6409a16bc575006e3084302808d06c6183c16b887d05b50e2e1d5889c826f00dc1c586130c2a15dc3a085730aea102401480171a9e127409a81370812005c015821f13622a2a09bc037071615d420480170052353c09a8613093a15dc0158573043e1d0430a81371363102420380cd005609b41c9802907ce28844d881fd1a5605a40e080489a5734ac1d5889d1b5a04644a84d2b96de34ac59149b1936204644aa4a219442280c47683ab0232373a09bc5750aee15cc1f381369a9f0e2c01b85750c2615dc2b987410c2a101c0668409005609b400b802907ce2f2c0248bc1026a07040b4889d15570eac5bf413794ba2a0c4e98a7d0756112c23587050e5e1bbc39d8555026e105a1c5c0370716181405a803707161774228860f155530be1d583a9163d0e2e1c58bd08bfb0464236438b806e18141c585dd0bfa132c22880b4913f112c1d4846a8fb7181444f460f89a60ad21c5c0370dc60e2c01b860f0fb6132c448c4f5095e19223edc4090056005c1c9821f151a18145bf8bcb1452270c1b284cd075607f461786188c1f0e2c01b83e71782112c4e1860f16fe22445e5464998420234205825b002e03a432480f51c0a02942e28fed0fb60d62680ca8114f6296c225889099ff05a41288fec91230eac448870508d50b5e15a82d71a652dd6015826c87172dd41c580370c0a2f4405ac4af016a101a1c5c03707161b8e5ff84af08150e2e2fe8b750dc600dc30280b502362f045e58a290896132c0fe84f503ae0e2c2364c7d812206725bac18b006e0ad4555c407143b0b642e849b196ea2d341d28dce92d709b41ab475183063fb2371c18b006e18142fe82b50dc51bb608a89008dc72a3405ac4af016917f601b84af080d0cae4da841a816b102c12d84cb09ea052400b86488093060c1be835a806f0f9c05a860d0c2615dc2b98575006e01246808281173e26a46d88a6917362aec5b18a0b172e13f40fe809112c61d4435f4049806e2e8405a85770aea012401b89ab065602d401b83e70bfa13ec37181fd0dda024422383a70de51d46357873b050a1534166857f0b551bce4d88ba28ddb15d45b246e38aee28322fec57317310cae5358037816a15d42b985770c2618341f3896b1b6234041408037065626fc5bd8bc719fe2892195c6ed12ed00de05a85770aea25ac14086130c1a34042b980370bfa0cac4db899d130e07f42aa86b198be258a140c6130d620a0421c86e2865731f42bb808d065625a22fec6130c1a15d46808c7d011a25e4195c6130d6218ac371403792d602d4309803706de18342ba8d011b6215cc2bb83e70bfa0cac37984fb03fa33fc4ee46f382362aac0488a1c8657046c50f8a0113c2288c27d83ab05c21fdc2f483310d7e1ae4397873b0d8a3654195854c8bfb15d42b985770c2a184c4e88a5b1502353c04883ab04a2105c1c686f302d217f201bc57518fa15dc30a808d0c521d4421c8593006e033a680c6050bda1f944518623080a379c1cc84b906a6176a4e0c25105d525ae05a85750aee0f9c024896b138215d43098a8b1a02356467f8b7c9ab315cc5e44d018aee289a4b5c0b50aee15d40248d0112d635ac6c081fd0756))) (q (q (ReplayFast.packedGroup 6 0x1d062f68281099a2ef45c78a19112e2e9c5b68acd09f611241d5872908d629ec384867320ea253c0878335028234147cc81628b6b16f481b45b386ca1d042d985b520da1f9c41dc83b113e28945bd8adf0756319443a489f89f62704500887b96ce219e3948aae90772e1c5058b9f09f61ca455d47e78e8216cc2da906d05020d946f487e7108e178c796816910ce0d944e083ab117611ac837883b0dfd219e4358b67155e41bc26a90351269216e1d48b20908f296c4e08a888fcf16d4836828106ca37a45c3887f14d2178c7968abb02d241bc26a9035128116d614083651bd22ef45c78a19112e2e9c5b684fb08920eac23587050e5e14740fd81fd14f60c74566810f129e050483784d51a0916ce24e85b50b661f9c2dc844b089e12bc5ad8b85164a2acc0fe83a7066240723f3c5b305f20d9424e82810bba3cb40b48de90fde1f9c617846b0dfe1c2480786c3094e13548378f85109a0ccc40b47e786ca270435b84d5094e1c6c35e87030fcd1fbe3f78a09127e21ec35c906f1077403c60b47ef90761c6c35e87ef140a21d4559483b9f8a129c42d90728fdf13ec3968ff713b22a9c7eb8a988b6716cc225844f1e7a297a2d9c365093a0a042ee8f2d02d237a42d987ef185e11ac37f900f094e13548378e1310991fbe1b2849d0502177479681691bd2270435b84d5094e1c6c35e87031e7a1f9e44f8f428d6f36c483788671076211c83b4637894e1c6c381814507522a5c81a891c8b6718dc27d8f3d14be29443f38a2d1f8a41bc2f5871b09aa1cdc38785b28b6b0d9481f849d050237a43f78a070faa1f2c2da85b908921adc55f8a0f0662224e0fe901c8f97127423587050e121cbc3618f4f129a224c3e581fd1159253623587090d861c14397906f09ce033c4a68bf9115a150c0fe8ff90b162852503cb8d140e2ad45ae8b2703fa0cc417083a720391fbe1b282811bd23cf452a8a6d14c21fbc51783ab0bd61124837846b09aa1bfc3858db509091f561d590708e830a041b28de91f9a401483690370bc618343a0903f20f622ec3ea881b111641f627d8728a0f741bc27380cf013a373281fc3750b261892394c5eb0e5221d23a0ca690ff641ec0b4906f09aa129c38d8703028a0e7c3a08fe0a00b10341408bbd171e2e9c27d8449207e178c53d8981959a40144c0507b86ca0d647f68ffd10f2139c8374fcd86ca13347e650778a862fe283ac3651bd2133418c831d047a16ac30d862a927f21d455c4637970a21ec55c906f0bd6135431b893ea0e71354837507187522c62837c4cd0c56188a257c44b095d41b6225844f170d3ed65ec862485030d946f484cd02fa13841ac86f30172259c1ba801d05023ff47da80cea0c7377c7e2501da03a0bf2285cdad11550dce2fb85db0a160dca286c50d045614fa82ec3b308fd416e1b2817d0df93f3e39686bd060a0bf408785b71f9e11fa82cc3311599196e10282130cb512a645683eb0e56403c2545057840a084c016504d8e8e067c18c504b86fa0b2c1638540a09327045bf50478aea10a2822c3ab0e861552821c58b0b49410619a895aa07f40dc5b6503b8bd631da81bc5750fb540d62f58636a067309c238502785c20ccc3ae501d98be22b2808c3ab03fa258c36087070289300e60188ac9f9b18147e6463d8c7a1caa77cc5eb1df127764ee855493770bfc4dd848486030464180500d8d9a1d4a0bcc365004e05e2804c3650df940162f5872985c21ca27fdc08d21d13fe616e85aa9e9b0b84199811905fd25365658a171e9a25327fbc2e10bd61cda7f8c16903793f7e082814b004e0bd43794fd783fa0e9c4564fcf873e14727e6c57502913f2e27d854e850707f4141875f06093ca64b18c5f0f55146e0fe851a86a30bcc1a88f289f7f1aec3374fb589d60fd425d4f9585323e4e6ef854c88cb00ac2324f8b8a861d5235bcacb142e0cc40fe86b69f0b23a443a890a9e9f2a7443a89f09e9b0ccc7a2c1fd139d3d0e4f58a9710ea28fa79ec339202927061f583ab028a227438281690e7627047f64f2d8c0a1bcc7f680271e593cd62d6823f07c93cb6015846503e93ca680c82c504d93c1e170844b20093c160de81bf009a04d277dc5e71df3112463b4ef5a15e14925ecc60517b13bbe2bf84d50a793ba622e8cea9b5b10dc203465b86ca0bb46f4802d1b5a03241be865a843b049c10e831c9d9b04d47314ec59cc601440e04ea389aa15342bf853c909b00e44264e9b8b9a19c237ecfed0dfa0d623aec1190eb93a0e13d84169d0310dc2024e7f874a3fd273bc5910b4939d60f58bfe9cdb15cc7694e678b9a1892732c5730a55398e0de81c101d202a2730c44b1f89395e00a802b079d392e10b852a9c2f293419b892a9c17308447f477d80721df23efc0390fbd381604480191b39099e6ac835683f300740fc8267019d36b66d68d6a9bd3022401186f29b73101c21b84390a7936d60a088f69b5b03241364d9d86b20d6c0458d589b330224045835a9b03114c6754d6b86ca3564016817982f21bca6acc2f305ea00b263ac089010e0702610c331066e24324a3c94707d624c25ffc2b904d92f661ab855b0bb52f262b9814896fb177c2bc87da94432f241d58b7c93771aec38645818726102209bc57708a102d616a8244806f00dc2f08605011a04dc61084c909ea02d42038409019a) (ReplayFast.packedGroup 6 0x194402e8d6103a2104c2088f6c83a328040fe8a5a80bb02147018ec31da234ec76c8ee11db601740e882ab082610b422046519e9619447b0443d899a1962154c09902f20aa21bacec71dc6152c76f42a986ca125c24c834706ea10f46c784e718e63fe45ef403d9d863b4469d8ec71db6079c01e82a8887b0dd41b28de9126e13c432a861d006e10f23e5cc210f95211e27d854c907710e47fd47ef849a218412347cb9c160cd45194745997e380c7618ed11db21d14747417981321f2c0bc47d5899a070c027865b899a070c05484db8b6a13d20bcc605099a17841b282ed02560c743a3817d063205e46f4848f067208cc32d801f08ae11fc1cb85f90a8216342c784ed09b51f2e79e836505da04ac18c831d040a084c19781791bd217842668605092e1bac82b8fc308fe41d41cb474187d62d9a375c03910a518de26a8d8e8b67195442344af8bea41ba079cdb10b161b2c27385ab06ea25ba04cc5b3013203ca1a8c3ab10b503ce2e2903705da0bd42e682df0bb203cc41d8ba3151a18dc5e08a2903fa2aac3f340f38d6e03cc257863706a213944554637944a2dec5de901115bd0d4627d8351089618dc5088a01127e278231bc44b09f607f43f383ab10f512be52d8a89146629ec1d584fb089631dc2f585e914e206cc54340f390fe220c53480f309ca41ba254c0c101510d465d38449130103ce5c38a0b173e2aec5c7844f20f90266249809906a217343a0849d05be20ec07984a9177e30bc0a287090d8619c419782fd05fe07f408c88e889531d041a8809910760bb444f80f30b9a127416f8671065e12a4509875d11d912a60fe87e707560ea459140f3974213ec24e883b140e2e242278a0d0e522af204cc4a90e82176435b8db90b9a0d942668605029240fc1a8849d079a0bb417a85d705be1bac44b8f0502d20d4c80c87e5202e15fc2d184d5073a405419784af109a033c6ac809900ea03ca257c49d095e112c22487d51126283a257c4fb093a12bc7ca84a707d61c6c31b8aa90d7a21d44fd44af893a1f543e544a98bb21adc1a88741093a281c37584a9170a113c3f744a986a20d942668741093a0bb417a86eb1e0a0d4c3f284d506ca133417682f51e0a05a42ec86b7140e1fbc22784af16b62c940fe84a88fdf176435b8a0705da0bd42e684cd06ca225c78281690fdd1bae1b284cd05ea0bb444b85cd09e224dc3f2800f06a63b321a8c2ed0e8212741e6835115161d0424e83cd06a220ec17682df09f61bac44f844b14ba29cc51a893f875640ea41dc2ed05ea1764266836502fa197425e84df080a005c76646eb8e8212741e6835105da29aa1a8c2ed05ea173416f85d9099a0d941a886b71b721bac52c8a6f0ff2299c3fa8a31075611242f58c7709f22a14365893706a63c12375c5d90d6e127417682df09f61bac41d9015127e0cbc3ef493f88960bb427d85cd093a0d9426682f5112e24dc782816906a640643f2857f09aa3e541f5863714a524de278906e912f004409a8c74907729b451787d51df11bae27d8a5114be28b44e58a61148217ac1f5844f074e1b9479c872b0dd625323a0c5c5206d1ade270865c8b670d946f485b309261adc45d84cd10762f4235bc93f0b661d0424984910eca0d9449b876506ca37a42728c1d0bea225c22589c10d6d225e26688970c5524fe2d9849306ca37a449f8ba2929b3a0c456493f90fe133441dc4e50c5630723b2c4dd0ec91d062d984930e822f443a08a290e82416c5d185750c0a3af45e08a8d03fa12443f383a916b11f9e60181448e830d946f484e50bea1244249874120de0d1e1a387fa8e83178c81b45b38b6620ec3a087e6926f41245e047e786ca2e8c82d8bc120922f42254c3a709511d06804817d0e821f9c5df8ba11442289c545814503fa1c14384872f0d8614742db8303023225723f3c74102f212740a583cd174230bc5d9895d15c2050419a893e8e8340240be83650e82227c49b844f09f640240b483650fce27045018a5d0e522ac244fcba916de286c5c88a7d075611240fe89dc8e830d940bc9009029605f43a0889f126f2e244e08b68913f40240b48365089e1f9c4e08937113e2ac249fc3391c35227e2278169099a40d40a084d5093a13d41e68b23033e0ea418e831917f238cc12083e119391f9e5068b650fce3f1438d872d1cb222b23a0cb6f17522e441d5844908d61c14397855503f61d0241dc5b31f9a20ea423c4490bd6050481a848502d21c340de86cd19a520ee3028a29118615d475e8a8d03fa20ec44f809d118615d43028ebd206e0d946f484cd108e06847f084f4913f15d47ee8037086e096a423ca8d174605e41b287470de600544af813502322fd241dc4cd06ca05f44b383591fda3ff426f88788fcf07ec0fe8a6b0e830ce418b45b5818613b22d9c3650b6617b42da874120da20ec2f685b50e8241b42f985e5099a0d943f38847113e2ec45bd8adf179a0eac82084f908d61c1437f87090e5e1c2c339851d03f60c744ad810f0282058c7cc8484913f17b42f2836513822d9c557889f02d217b4557886b126a40d426a84cd09ea067c83a489f86ca1d1c18e810f08da24d437f81410e16121a3f3c5ed20da17945c38b9f16c62aec1f587e702d23f1438d870f1282050424347e78bda2aec5cf85e506ca3fb412882eb12821cf40a0870f090d)) (q (ReplayFast.packedGroup 6 0x8bc24582dd048d196616a858f0b550f262b983c91c95183e1b280c506fa3812091c5730bbe048c1b58211095314942e7837488eb0b747f043ff8f360cdc3ff40e781ce02a21dbc505076e148a0c4c6a306ea08fc0c441238f96048a1cac52b0a4a14141e741238246195a0d3c5730796392a091c1a70ae6048c769823d046208fc10381fb05ba35545f9839507960edc1ff82d5177e11d423d848f06f2289c278814d0951069e2b981231da608fc11e8bd7072a13443e94123977e0ffc1ca84d10ae6177c1bc8659042e081c11f8231047a2f5c1ba883b0a461754282847f091e048c0a58fe70c1e069c44f483b8cb20e541db823f047a2f5c2b985df06ea0b7410b8231040e07ec5df83ff05aa11ec0548379091e289c0a6847509e212a622184a91076227a32cc2d505ba0e542b9852b0a4a0f2c283822f09170cec03d824a87ff0b5416e8395177e15cc2818525140a259c1ff86eb0f12033a1cac573072a14ac0fd86590915289e0dc816d144d0e562b983950b592d7629b85da8deb112c238448b951a2e8c5c2811912bd0e5616e82d51fe62efc5ae8573072a177c5fa82170a42081c11f8231047a0f3c37a82f70312009400f85db091615042c680ce89170de42fc80b10916227a513c1b916ea05a45134bf585aa15cc2ef8ed30a4a173c2eb85c90a0e3094117804b0676092a5aec5730a061bd45ae4bbf8bbe15cc49f42098a0e08242924bb3858214ec2c1858f04e522be0e181bf01fe22ba169c2a3054a0b4c1394b6986d2070c0df812116d10ae62c482b90b5109fe12a827e971b13743894b85951a20ac5d14b759b0e32cc64c8c8a834f115425e81a708fd2dbe6e0854e940f160c2b14a05940e22845024b69811200b25b2c7630a812d764b3855696b702240458fec956715cc2924aab9e463b1c13e8d4895531adc2d547c78f8e3c946a5827d1d91286e0468a1a88830dc451a417b82f61102307c60f08090ae615c82bf0ac52a9e15c826a94e73d1c6ae827d1db1297e02b8522945b07ac1384a0592ce28b45024a5385da0c62516c5730b0e17443354a279232256c47f88eb04aa10aa3a0cba70e822ec2510d0b9037d286e1c9802c9427102428283930a5128261718c34940f140c2b985630ace161c502c60f0805196632c8b7e844b10cc11249dd81d61bea4ecc2c304e5224e44989d0939718b405d43998732100a4e0c2cb0b41220e4418a2893032c4c1b88ae292cf140c2b9866b0ace07ac42d44a9898e12a425c840502f63f9a4a6d06d1a562e3a49fc60506ca0dd249bc0eb0b59227e5718bd116fe2f041f5811e912728ec12a8a8891072f4412a8b1290f70f84668485b8ace1624135484d8a4a175c2828507063a1f56090802c8e8b0bbc178802c8df716a435bc0c101861682351c3750b4e40a405d465b82560c7a32ccb59074a2e8a328c0a318d1168e1b8891a8a3f13340a441018202040c2ed44a9898e12da220c46309710e361b585030ae209942b1844102fa131c1c68c7306b511065be85030ae209942b185670872100c1c982110a5110f62b8836b0c020dd6266861886a70d94826831685fb197405c82f388c210120d0c1a11fb90aa621381a184b60fcc7f241798042225a094c51f05f903460a089e0816b050470e40999b5a00da037c17d0979017637d84bc8013133404c8009093205e43e5805d0bb20b7c037847f073e2a3421e901d17a101be1a9805d05e605e404c849906760d942478497068e13342f09037001204a410f806f016a302427a84ed086e034205ac365033e422c1ad82b3016a09b2037c17d0f121a8c27882a880bb05e404c84990f960cec1b2848f1fbe178481b8009092e1334220805d02fa2a3421e8bd106ea0d5c159806f0386196c3ea8e2b002a2ffc3a2406f86ca05e40048099092e123c24c85e1206e110402e8a8d087a2f441ba83570f960cec7ef81dd034201bc00a869080df062c03d806f043e3b72037c02b03d60f4469d8dab1c063b8476d8cbf02a201ba1bac17d0f960cec140835506fa033415e82cb058e101c1ba8861049911060bc809909321f2c004848f099a0d9423b835306b20d5c0be819f151a10f47e7873d17a20acc12880990bc218146c78fcb09da15fc066854104da17e40fa443d83fa28a21a9c09902f2126419d849700120a041be82bd058e1fba154c4cd06ca06fc2549006850303041be41f9944607f4543405d899a0d9437980151cc500f627c87288013181426680990bc20d9430c8179092e12641a3833b206e01742ec85cd05e61adc81f826d007a1b2c313862506b608bc27384f10b46022420380d1038638ac004824481a3175c2ec812908f6034201ec05d0b9a026424b8179093213341a3836506a600f463a8937037900f602e82f30b9a40fc13685d90d6e175c04c85e1206e05e424c84cd0f960cec24b834706ca181430c833d025211ec10f803d09ce13c42038c0901a30e746ac403d831636c48378623045e021c3ec87ff0b4607f401e405d8132178481b8179093213343e5833b092e0d1c1b286050c3237a41548357087a017427881c31c5607e423f80d103d600220fcc05117e60f440608b7481a3172c31285a3049d017614085e1206e0d946f4843d09ce101c1ab82b306b2123c7ef8499025211dc23d819f034a3ed42e4839d1ad607ac0fc80d105ba) (ReplayFast.packedGroup 6 0x1dce6838495892a22fa34cc02119b220740a58323193d12560468ce911521fac743886f0f12215c1d38ce083cf17bc33885ef01163324043833903ce08dc1198495199a0a6c66082770ee5079e29680891956022c66480c50022008c662853f03ce3c442eb869921061e0c660821f04ea0d7412b8ef68f07022c66481e7011232ac0438c81018a09ec3c98257067a3bda24ac0212136327c0458cc9010e08dc1198ccd0536330413b87bf0282124c3e44423804a00443c88e8f08461fac74383d0884702340438c8119d233842098423004221942a1883d092a426c3c1880910ba050464f4e8f9152150c74388568f130094008886f07aa0fac3c4889a9d0f009400887eb1a0a0f92741c4bb18ca226a444ccf10a6233123c8c8b7004220543c8909b193e050424988889cb300fc0458cc9011a33a4678854b117e2fa445844b58af212d269cc6151a71393e7ea82b0984718542c28c2313bd0bde015802905ed38ce16c85770b5938862bb81489c3b113c1f58ff70e7a153270dc5ff0c3100fe045808d007d384e15180eb014d382e1b3820d0539381611f82b09b4b36945344de981da21826dac089019d36ae30685ac9b4b0eac52d4519a07a1462113c2ab044d365e27c8c2c9ad7122c60e4d5591fe07f44a94d49935204644bc4d318b26169a1e2c3c50b4934ae7868e2106523d9a2cac5950a71315600a8c549a4f01340564211842215ec29243c588760f1205cc3fd0171349619d82469a0b0f5424b83d081cf13042668182808b011407349cb93960e4c05d463d889613ec1d5851907d618f2659cff50892402a3e9c5090fa50636659818d0322393a676c27d01ae3fba669c5790a5532fe07f8103097132f6268847e9967064c0c642c5858a09ca64ec3a70a3132662dc848699173ebc78b85311f61063e6848da3031e365a0c6cd31031a349a345c8a90fb207f43ff41e1807609f40f0868a990f00941e84c6599da128c6744c0183ea300261cc5770aea27d40488b20986b02444754c338302305e0098c16868b0ba41a24c3182ba075c6c38c8716e91da66f887689853020c0408d2498372d9c0a08aae982f00a41e84c03805600a417b8396940f281c78483291ebd281e19283231e1d145e77385171f05280e1b585710a3d27fe023813493fb0e4c74049fb8ada281a12ec3fd04b9275e26084e10971242e08c8e8688df046c629432d94020cb424989fa865b11bc1978c03139212644fc844911be275c08c814105c217ac17f8a030d7217b4362870b065a242c242446f88de12644fc446f8ce217c44fd85ef13fe275c2f285c918062724224849d11be27ac0a081190a8627f424385730a461c341cf846e9807280436e89fd067219c42f789ff0a8612744f546dd8672085474d83170c2a1b725fcc36106392fd610a8e6c97d7085428083170c2a14925c6c43708052b661288f0a8dbb1b743384acb880212da560c05714352ae680984a6955b14c47b94a9195b60cc45434a5384de09ac0fb8560940f140c2b149df8b0a158a1c8c4c30721261619b83310eed242e1b78c1a903340040cb41af8b9a172c0be865d06ca06ba241c449090518be0a8814f197901c63178070902f17842ed84770639089626a82248fa715ac503406f898e01ba10ec36904391f062ff8c708e3315ec5f5429786c60a5a345c0d70f81167e2608b8c82f7131c0bd42098af60822111c36114a5017e02f8222884b036c3454423884a184c21144a985b20834127434789820d1a04ecadf121602744c281d913bd02762cf8499157212a43e984f509c22b2c24e8aa109262b0422487190e1a13548118ad91032205c27380cf121617fc04e8aad1cfe1bfc80784a702d22fd40a4836906ca28c4548833705c630c25fac615037a06fc0268295177f162c2d5409d813a2efa4efc499157212a43e984f509c22b2c26a84931582112424e85dd1216045420d846d15221bfc384900f0d1212940ce808f13be2efe2ba82a893bf2ae45508aad074a10440488eaf13be0f342bd84508fa7124c56084991572112424e8aa1121612a426084cd099613bc3e98acb130a2ab46dc8709022a07641d28689032e06745df84a31b4a3ab45f9c0551fe604c25dfcebf08223aea2cfcbbf0b3e2b6456984e515821384565844f09aa127424c8aa115721c643869022977f2b4c2728ac109c22b2c22784d520320b1c24e849915422ae438c870d2046150456c4b8583b2106a569c5ed0c460b2c3f24a27808e01ea502c367041a0c5a4d3c5230dc634a24b3c3670c31227e02a83ce90770bc418c471989521b3438c87d309ea13542708acb028a12941cf83a507520f9c5568c2915a51f4e265846b074a2ab2271d02520021a5a254c4f109c62ae425484f303ae206440b86230c4e047416587850caa0ddc4c2890b022a2b7c2ee8493026e2b044ef87530e121a240ce809105622ab2271c49915bd12a62f68ade89171644619441b88960454236901b20490f1615f8c38868f138427a4189934e1692091c5df0ae6048c1b482150951048e09184d308360d1c1e28188883715cc4da85a51aaa148c2108503083506262b981230fd616b416e89b50b4a177c1e486e3093e033c2c6848b0b5a0b744da85a50fd6033c27184391b1e3f740d881888d47022404684bc89170cec24580c105aa01ec127448b8676))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c24289990e1a0da43668e45149d0a266c38b75186232240a98c96803b0a2400e856b0b4a161c4da85ad0ac233bc145896f0022009401f84be8ac315ac2d28587136a16b400e80ef00f60044067447581de033a144c12f0ad616b400e84748197005400fc02b07a500762b5860100c2018c032801f0b4a032c01c832f093200740a48d89051213c46398df10eee281c71e8c9f07c238e2144ce8b1f6500760658039065e19c426584ef0039032e3df8858803f1efc00f8671065e00e442c401f89aa02fc3df856b0c02007c265814909ea21640ef8039130a0da4400401f89aa00762b585c90196007c3e184030ace003c2d68bed0b9202fc00d800f003a17ec24c828901ce13cc2668131031e1da2144c56b0ac2159c30085dd029213d414481df127e216a3e1c5cb0ad618042608149097213d405f8f788f7f15ac229c5850b490b5e22982d689a304ac26847a1a0060c0a268c36909a231d2320c087011219023c9c091023606723c4c44b022a11b2353c73b16c1183e00880230ad1006600c8087004a004401184c716d115a616c821e86b70fac7c984a4867f15d42d241e78afa3f42097c569025e108c0f3883710621b744168543093a20820f3c569018a04bc2118f5503ce019c1bb8789067e20741b8879b118e1a9c712433f818a108c1bb8023045e031c046808b01120ce480a824b0c1e083473886710be233d434c84ed0b42322c19f8f8f09460d6c3e64789818a04bc21183770ad2008c11781e700ce22dc40a833906e2092c3c4820d0fa209544588cf50ce115a609785690eff0ce4650460f86e2207a2b4c12f084620dc40e860f0a821a2c3bf87d90f220dc42b488bf04aa1e222b4c08d011615a23c4c08b1e651dfe043808b041a281411b829a8d1717342eb85388c1f162c463412f83ce183c3ff881d00ce1e6c199868b00220084097909b017a0cec0ef8b748d17079c30787ff103a1e6c19980212136031419d868b18120d9441b837706e21d8674f81551c311a2e19d87ff103a1e6c199802121361a2c3b08365035a20dc1b88e1902a236ea3b0c3330032009400880891b3a20dc1b88e19118e1a9e0a086a68d1713343ff881d0f360ccc01082e1018a0dbc1bb836518ea225c087848f05fe1d84447460f810e008400880890d16183c0dc849902691d862f581410ec11dce2278c2c8c1f009400887730f12183c2498499093a1e2c1e7828b0efe208440387e31082211419a8e5a8f1313c43f24773899a0314010837706ca126444b468b817a077c34584990ee91a2e0088021025e021c044818f00220084097876d0042426c6d181551b19125669781911c990d763af827e86b720a412a8894867f3d042988f0283cf079c345833f06b639b4118877286b71b2c19488c6867f1a2c0f3808701160d743c487a10f220d6c36e84950f2608f46408cc9198209ec19f87c2892b079c345835d007e031c06285a1092a39623d0c1e70d1615cc1ae808b01121e841ad835f0b9a175c4cd47a183ce177c05e80c50f121a2c2b9893f08460d74010801106fa1e4c11e812f03be021c0458089190233246608c8f04f631ec3d0479383ce1a2c1ae9015103a1ffc1988cd08f130b64345435d811602243c482190422090c2eb85c906ba1e4a3c4c0c5004608bc01f808b047e090c3c486dd0846207445f87d9106e3d543c8825506e23d7c70883251e011e262b985250baa175c2e487890f2719c40628377103a1ffc41b833106e23d7a3c4c573007e177c062808d010e022c044835f127e2d6c1be8617202a1a8c40e88bf0ffe1f643db889b06621fac437809107d6358a3c1ceb91ac1063e729818e8ee7031472885f306f90d6e0f3803f117e20740458089116e125427e833f106e108c1af835b0ffe17642eb86150c2e1a8c292889b03f6258c35c8c2d089e1a9e0b5888e8d17195c0f34495818a079c01f80c70b42008c1178888865315cc194433f81160224664833f19550ca628085ef0a7e3b4c119867083cf0314008802303ce1a9c40e879b0f0608bc194868b066a1dcc1b88837084612543c94773810e022c7af82410ee51a2e0628377010e0044045802308461a2c10f857706c60a82345c4231a490ca63538783018a008c117802121361e6c40e823f05b2090c19a83291ebe0ddc211868b1db90ca61b8883708461a2c70183291d851e0e3538783018a1e241be4793843e34923c8c0c506ed1e262c58541047216aa3c1c6cb118d1dce14d87c70fb119162e686448d4f004405e849d00f51a6604680890b96130425e45f7811a022c0dd459588f60f4a25fc49907a51256045808906c60d6a211c08b01120d84353437b8be614242ca41e78846079c25f8cd106f6184c3b9437b86f617cc2c5869886f71e4c3c186a3011232ac0458cc9018e13b42fb8495106e0dec19fc33f19b11256043808b092a175c176853f046608dc660829b0d1512565ed8bdd0bb6142424a4783818a172c2ec869918820224655808b199233641af8788897f108c0f387830c2618543c884bf20961e421bdc0c506f51e4e0448cab011a3a0a25fc089195602342f984bf0d32226c3108c648f230224655808b19920064012801119b236743c4c33f106d1a660458cc9011a33a467885390a96142445f44bf8be6023404484bf097612f434c85d50c4214e23c1c42303ce) (ReplayFast.packedGroup 6 0x86e10d85228b0f161c3e689ab022629aa325c2510fa5086e17d821b0a55167e0b7844b15720d12271c8451272046c47b438f891e1244249859f06ce0d8c6208c6509c6046c64485f509ca188c313836f071e253c48c901f02de2d721c7c11b0b3e12041b1833703b2192c5a28b030ca21a5c1d486b90d821aec5db90910d0e1b7c785819d071e094404782cd18b9192e0ec83370afe046c1b5836304ea206480f87050e121cec37086730d121b0c1c7816702c62f6c0ce898b0fee0b340a3808f03f6199c14d85850c9609445878fc90e7d32264af8b13170a2f02271c941066e07640898afb09c62e3a632ca69147629ec5c288fe9883124c1b5836712f20d9c249836b1882123c2cf8363135226cc4c68c7b1033395480f459f89260d9c3e58363091e167c0b4836b18ca124c1b38c7b151a270c589895f0d2e076440c4c7b98f6352408a811314d131ee4a088d7023623fa220c441147931b61b8834498cb13a42fa8444988736a43178dfc988325e419b88d6985f0cc42374c299b763a7c0a78e18984f305c23f4c119bce12da181cc27060503e607c8d7c891306042cf40f9891203e43894bb38b9a17142e985d910412a2e2eb85cd0ba617640fa8bb29513060425e410b8216061a16bc5e105ad002628a8008933301844cc45bf8afa16fa267c4cf20b900162ba80049407180450149df8ad6277a14fc4c3053d2a160cf88d28adb15b483441ff8bea07fa53fc07f185121361b4884c8c5713343154a218c1628823a4c1dd0e910d4e17683528ea313043a840fd802603f215cc56b057129be2a480368833416453d43d180a20e4c20c83d094cf12cc7f24a599d263dc24e0c9c10d95292e19a8a3186e221da4bbc36f189123f62f78e5104663b4a458c36b1c4121de1748c4889df13bc43b47f98996386a228c10f1fe10aa62be845081eb03d44588a6681eb23f41548a8b1b622a1407a8a590ff2292c544849314de112473f85e70dfe1c2c51884869163126454440f595120aa42ee80f515161c563f28ad306ed03d638884cb0aea04dc01b8005084e014407480f482cb121c0b286730e291fe624e8a888feb081c45847238bc21c8a388c4cb09e90aa65448493055113be6088704855325dc154904315150aa6537849914ce112424e8a4b09aa2a142f390230e1a1c4436687351cfe296415486b110ee29fa154ca85093a292c27789770fea1fe42bf853314fe30bc2d684e1091603ac154453389f2150c2994c31813e0682617c6b1087606224bbc977151528c60a08a3094f30eac22481151a4125de2788a89185e40641b78613093a292c2f684e114f21394537844f09ce15cc53f861509aa1fd43fc849914ce23f443b86ff0e12403c37084a702d216ac33882cd057a0cbc1c780cf03b203ac0df8976985f15d42b98a7f0b162a145448499093a299c1e68a4b185e30562a18fa09813138429e4bf996c22f841ab4bed823611ca00fc057003e087a5edc11b032d2f4e1e683d300a23f723b0c761199d00c603f805b01a600c2562c2a505360d8c16243c5878a16b22cac0550b291f4656287d11a2922e60a088b896eb015423d8ff302690c0e171830296d30d940be86f296c30b1c117443182de07641b8902508620d123edc3eb20c615323a6c56f0fb5140e2b6850283770ba43a6417582ea175412e417182e206ea5aec66d0cc9262e1298305022604644c54b5b89f2179c2dd412985c604a22cec5f309ce16743114b538776334a42bc43710ad2c36672841119c52c2665c8e309603015465683d2958b023c3e88dff04fa383a532c08f04f22aaa4f4c015004e04c24e0c2c706ed269e06081de896b009c0158e57096a0f4a4d2ca47127b28fc1d58a408db3015436c46ed8dda24f408a811b11f524f649e811314c9266e07480aa933303b443c4445888a189a4bdc053009e07024bac103188525be2a78c150685259e63689c106ad234e07f8182918f013405348b982260ccc0b18fbf18a51446288817491630bec293439b8736102243ec5751f8d083e2bb820f10f9225e2c28624912b1804832488985aa34c2432c9a70dc60bec6948e4a90bb16247ed41c5878e071242dc429084e215e1c9840a908b21044d0811314c1210608a811912e120c64188d5b1a8a09dc6a846938d26364470f815f19451a4e3498c9302b2370a349c15302a23352328c11b1caa11ca327c36705e2048434945bf8c0613142b3c5e312cd0fc61b485be87db15c41328566809304b4024852882eb0ff435040958afa1942003c42f01b2104425181750cfe419c1f6864f07e2001c04a483190623cac13d8ed6906309f413c8ece8a530bb45fc45038a0614a2416c40b080a131425c48298a6a2d72410c1f504e511d603084748f630e5c3d8481f89e2123240ac57705b2382a404cb0d06e22b72403cad706e22c22400c9e306e227a22d1c5a3121d1f8e0f4824e8fa31f4413d82771a2d1f4668982791c011f362c389428f93113c1ad438389a610820c6c18d1b3d0e061c08383031a36da3e3c8b91ba51f0e3e18ddd082634323e1c415081e342a3b4c4d71785183e30782a28ddb234c4d2811912e9161e5e986ed12f515866fe8e851d3112fe55e837115f90526580837115890076300856b09de052424c8493003a16942c184d50f7e2cc45a98b3d125a179c55284490282)) (q (ReplayFast.packedGroup 6 0x1502167c37105d217742ff85bb0bd216bc2a582ce8b770ba42f485bb12de1b5c12a8c6d13d60abc0b7898e873320f42f685dd0b0a15ac44b853d02ca0b0c007863b18250b0e16185ff14a60e64600459d8c6a16745938b290f7e2cb45738637089e124c592463787d618dc59590431b6215dc26a89ed094a377c61d463789f60fac54c85af85d217a439b8bf10e7a3a8a2cec6350b5e0eac3df86370b3a2d0c3248b41208615dc4f8865d1fea06cc599465d84aa1bfc8488fc1153919263df86370b3a19242248493166519261d586491539167600783ab08ca214432e8b4f0b1616741a585aa8cbb112c550864989f20ba43e6463795d6119457845af967e2bb42258637208636c41bd857709aa2d244f983eb04aa129438d871d03661c3c39d8b350b5e154a31bc00f15da2cfc225884b0bda2d1c3df8b4907d613f431b853d09aa129438e873b0c76154c12a89f30aee304a31bc00f109615fc1ad87db09aa05bc315899482cb41840b289de8c6b2c845a28af316961efc59786351b6213542258b5507d6129438e90430e7615dc61d89f48c6b18d40978b5516a218dc60e8b3b0bce0d021c5c4e706950d0627d83eb08960eac1c58bfd18ee1c141a08c6a8c6f003c27d844b0afe16442c9835b0fb613540b78de3132d18d622583ab16aa0fac27d863d1b2a155426a872b0e5e15fc311900f0e721794730855306821b9a2aac3eb0ded11961f583ab0896051438286ff0e76403c4238eef094910fe01384648733172c1cc843f0c6913be2f384f901c912167d48fa5094639f212ec00f04ba05fc33183fd0ad60d540b885650cfa026c101426984ca19241f640b9898e003c1b0817d017219740938268885f0d9472f403b832200ea1d1cb2f06a22d2a191c00f191a2b2c01640b98a520bb41b0817d017225ec33b8e628643130427085d50b9212dc2ac81e484af13042708110844323744e381d912c10796270862282cb143c5c641178ad63032088c49f0bea1c4c0b68d7c81bf003c3fa40c98aea3f62049c19f03bd00ee01d827b03ca024c8428256817f003c09387d480e324ac19a8aa280cb2c3463f40638bc2132470d4061875213e4277405982820b844dd4039800a1c441f384d51f79006e26186a4801f0c8c24b8323017e1e5c40d806500c6124444581411c1203241908323003602fc3cb887f001e206c248888b0282112408b811100c217a43b3832f0072018c02c82211bee059424384f10e1a38e471d86cd01be10bc3e7807107463fd2030c06300c2056c0a7c14f193d02fe24e832280371274459400f8646127419187970922222c503887f0646006c248888b0892179c00781d7017e1bfc3858637090902fe19184910ea6222a00dc32301920cbc248849d0f2e21fc445881b02822162007c323001e12743d9400f864612743cb85550646127443f81d90aaa02fc0ef801b001e04c408a8da28aab125c191c0c9065e00e4191833910a5119e2ec847e86470324197803910a6032419787df0efa00e400d800f0932201441f81350232119c0a0832288cf018c6c6432181920cbc01c83210efa1bac19c88050fbe0b8424c883f0eba0c8e24988428643127465388c283b70dac051857d0549032619180c906421e5a0e4c1c903b50326190801b001e03242aa8467026a1fec08c8dbe8aab1ddc190849710fd0326190880f10fe204c6f8810f0eee124444587530e0a1cbc00d800f0262133406481fb1b12178c78e887d112a31c443588bb0aaa2292064c81306420324031806117f6206c1bb883306e21d82409c7770642204c248888a90270c84407887f1026043c4c28a078282206a4c2c1d710b3058c806866e902702fc0ef836904460c6427885cd088a0c84461480f892e1dda3eec12b06d232f43c7c5d906311dde19086eb06470c8440d83350f2d0c8624e80c9202a0df403280630f1e1ddc1908a071c490c8601c806500c60c8c1908e088eef032480a837d0f1e00e43bb880f0dba26143ee478fa02a21623bbd01510b200e433885ef0eee204c19a878e8eef00e403180610a863e446518e3d19de05643bb45678aee159a651c36f00ca018c69583230642383264ec36110f909a62ec8c8d04d23fb252bc5eb167526961458cee8a4f172429342018402134c30a84288c1b18342d24579934a298c1d28a56892b09dc69d438187a60f3c2bc8ed2831b301c24a83810319194e6bb8fab08263e7a258c07f010a34b221fc4b1086e0e62216c36306ad0e2e1f5838a812f10b4208843f0ca6025a64bcfc308fd324e2bb85a6991b118c230802c99170dc44c64b0999722c2468f84151c7d322631284ec990f254c19b8a8098cb31946678153191931960a881591b7520966c58e1902be326a24ac38106de0dfc24a88248ea31d4427a403182a200c25b8c17f08c604323e2c08b0f892d7e58e8b5f07522dc262ec037053d31060e481d31bf9271e4f788dd13aa271c45c896081b73e045568f0c806700cc06d815b00d92f6e1b3820d063d034e06d80d31a6d2d7626585ad084e03ac55c421b8af6086c1048d2887e3176422b845920ae0fc2316c437205a00a43164ab9884e0a3c210498b8186077a42dc54309f23272422c16f0d2e1ae436090910d0e19941c390248f9b17a463b473f8c2e185442d46e18fee408463646df8022321a333c2d90cad) (ReplayFast.packedGroup 6 0x123c26483f10bc22d2c0248e1700e204dc4fa8715149a2cec0ec8113060a1afc35c86c10e5e403c343819d187202445908039073e22b41d14049803e123c26483f1031617842ff856700e20d842e08723112a2cec61c81d90e7e11544eb8049020a02b455181411a391cfe5aa8b211676062c5a2844f07d61c5c0b4873f02822a8a38bc71709551cfe17683610de6053401584091a3e266c6fc407180e2007c1f88af30ece123c59d873f15451df68318c3a87e32a8c1f88997003e123c2f08b4b0bfe0abc19a817915e62cec52689f51e8a1ae43628a3087e32a8c4cb801f099217fc2b383350bc204ac1b484d107e22d2c43e8cbd1d8a05a40bc801f091e2cec39f8af285870b0c0b2476782d205bc3b38b448eef113c6cb476788aa275a02cc5eb06660162032cb0900ca0564207c7670eee10442078d5e8eef3dac20a8d6280cb0194642840f082a320a3b3cd651eee104c7b6475b8256088a39fc37118da303c43b47158e2a2932123c24b0e7e091a3a2c24b048e012c39fc0ef00f51c560fe89f484b32f8c71582588e1f12bc4bf40f993d20c7200fc70f0bba007c59480f90bfe05e44c88f3d0e2a290239bc0eb01551c5654c8493123e2c94389c1d911711c3e00f8b2e869b0d340b2400f801e325a37bc00f0f891bae0078db48dcf003c64643f1801e0fc210dc00f04350f1600783c48697003c1a54171801e05c225ac00f09691b8600789748daf003c6f14373801e0dca361c00f10b91a9600787b08d3b003c5604685801e36ca17dc00f05f5099e00782668cfb003c6b5448b801e122a33bc00f10c919d6007884c8cdb003c50d40f3801e03ca331c00f0e89197600790568cab003c6ac4649801e21e231ac00f17bd18ae007878485b7003c16d4293801e0a4a29ec00f0ca90b3e007862a8553003c33e4257801e3f82105c00f0415033e00780ce805b003c0164221801e3f0a04ac58504ca095a00fc095092603e404a865d0cda14f426a85dd09960aa42ba82cf0266198c324822109e2007c4908a4303b20cdc680401f895e112423686ff0e12403c34486c30072007c31a8903185e23ba31ac1d90e9e366c0fe8a2a8a7b003c2ba85ed0c7640fc31a853c80730324047819d03ae07641a38039124519b632e866301f2025416781330c920f34336891d147e2c5c19b875d05c22a5a336c3ab095e373a331c65d01f202541678493132625b446583370eba0b844be465d9e7a0252324c0951e7a291c492833709262cd43ae82e1153d0b3e2ee85ff02f2003c2498b3510960d942f6903f124a41bc1678a9e8c6b1c442c28293006e3f722e0c5e319390e8e2298b5484af05943114179899a0d941578895001102565a580f904ae385c04a81331256265c5268c7b03b20e8c2ba84cb02f20d8c68089f482f3385c0bc43a39c2e0f341d1833b1b7905e62ff887d06762fda04ac257169603e41b284cd02f218d43248095125629345a88b450746046427c844b08e21bfc6168aa2812b003c32483650bfe21f404a85bd0b82002481f863b112e277c06783551ff9192600784e1035e41ba31ac1b3093d095e5a580f90bfe178c1b0887d0c6a24ac59083a3132e045424f8c1d0afe161412b8b55168a0fac2258847116a11c231ac5e30bfe133415785d1001116ce72283371e7512be08d811511dd02e621184e101710e2e1d5891c859f003c42584cd09aa138427385b3167d06ee154874d001103e60dd82cf01f10bce27089d705e612ea1c1c4490bce13e463b40f9965e0e0c0dd84e10982127c2fa80f8870718d41c181bb0bfe2d2c32482af0716003c3d284e1095d192600787a509c216f4837438b93ea2cec5518b5508920dc41c54637983e05aa31ac321037517462f1836911290c862c284e103ca0c8433a85cb13be1d6c4eb45bb85d2129e27d839984aa25ba1c5c4fb04aa0e621c1caf303760b3e270871483770e0c16781bb164e2b9c594838b13223cf45208a9902de1b84089891e871715d42ee85ff1d7a079c52089ed153221d435c90911f8209543df8b2c8377003c0dd83830bda177416785750996386c31d838b06da129c29e8ad30e221614149873e894f003c3f5857505b616a42c28c3109150e2e79e838283770e0c0dd82ce86071b0c5ad41bb8bfe17740f385751d7a410c1c585d1092606ec4f88b33148a2d04491833703fa11242f382e309f21a720ddc575208617fc2ee81e71d7a06ec253844b09260c0c2dd8927007a2482181c44b0606240a253c4a711b906ee2258575208617fc75e8a4911de13e42498a2b14860ba41b885e9066a06ec3638c488ba32cfc5238925094f0cdc504438b95da2bac4f28a3715de112c27c8a8f09261ca45744383965e2bcc16785d1071618d45a584a707062d12253c4cb094d0e0e2ba8a4d13ea2d540fe82550fce0e7c7ec8383011e0f9c36d868505d518d65a285ff0aea3af44cb8b8512550e2e00787eb0aea16142d4838b20a619d22e8c2cf09962bcc2ff8567012a129e5a2844b149a265c0b7811b203e1bfc384900f0d12129c7cc9024812b15d4051809505b21744606825a8b77046419988188607275451581fd02320c0c2fe45af82de1e2433683448b3b13ec1a4439985d20d0c4b786d10afe1cdc60e8a56859f18d42ce8b19162a2c6c2258399163e13ec5728a97059e2c742a5c58b1382))) (q (q (ReplayFast.packedGroup 6 0xc7c1bc85e30512168c529810b10fa299672e8c0711ad294e26e848c82c3071452986dd0b2a05821d9c60117a9058652984931e3e0de41d981608f9b180c3e64a5386f2432c52941c590a6071241fc0650f1f29144ce41c589920de42f1848f0932299418f83190f1e081410a82130bb20bc433681c5029620fc44a898114f301c4412cc651049299624c84c906f211ec532898b214a10a44c08c7113e61662532c49914af123c1bc8f1f14a726040ac895e8edb3d5404380890512168c603876c948b2bdc557843116d91d865228f5f0ec20f6c7c147619c52055c7544161874624b40acc76102b205840ab8c9a82b337cc0ac8cb48fa720242a1880687670de44f983b30b45160e3e9858316c929260c186fc948f0cd44c34a459c5a3aac0ab8f6680e3256c46b8949129e24644a9893500e223aa4c2c9a915f6282c5b18b8f130a02440b78d0e8b3f167c5cb4a37944a26fc5e38bb1173e29e45bd45af97822b8c5d189c30b5e2c4a4b2c84712ca15321a4ca1f06922c1a350cbd116fe2e8c8228bca87f70fec3504a3180f209321a0c5e9068127b6430807b008e0c7a1b9c373017d18261d383a913f1181e865881e876729641d989ec8853182430186070c0202ec4e584289457247c492904512392886510828a9077432c41d909a8a17142c0148408944311ec5f94a1b894633da504cc4302b605546c9441b936e2edc583841b172d27ce7c18cd907ba3e323e3c9f319491f0e3e187c71ba1281e01483d293ab37a44ea411d880e36b408e462f8c5e32924fac4ed09e91f460a087d093e7391c1ee8e3493e30c94156ce2f055a327a4f6ccb702ae327a4f5cb1f00ca24a239fc6630e7d1e3e3c7847e93cb08e432245319e1214c47ba49d5a1160c7a4e3c61d0bf121364268cc4885310a420349c18052005c09849bb9fd20c7a143c2871ce9208605380c11041269669e87aa909b3c641ee8f1485170a2c4d243b382b238bc156c3dd1c7100c67ac8ddb1af238f47c882ad00610aae4268f72838b11ec1d981c4844f078c1558226932b175c1ce473f8e7e0c624c7c14115a926165c38141157522ee12a8a0a8b3f26dc5838ad50b3e2eda2cac0550b2a00a4098445591760c7a02ec45500ba0e4c25e42c98592189242ec36b10b90dfe1bf827e8273266c1a340e181c204e2307c5770116021c30782a092ff0d2c2d4497d88720d2a3c2c78504ad25ee2599078838b071418c405d88aa01741c84975875615524b9cdad017521762698c4d10b925b67f280368acf180c260856692c3307427282ce924f3ffc67542f5842a2acc28285730dc63f4c2e082f5113e14a2481c34b05611c3e2ff8566895f12bc387896c91bb007c59842bb857608ba17ac42305ea19da402c5731fa519d62b9864f843a19d210dc5e31009086610c864f0435214e2bb82d906ce178426481371c360de442985a8838b17640e2442f8c0a10ba0ddc4d3037513462e28a8a896b008c25a43af89a20eba199c33318ad09a61b182688c67182451044cf803e2d32258c0810961115e22b84ce8547182c30382a50c660a8a155c2ab19d9232e1668a64896b005425a42679b32099a461c363112122ee02a8fe8917315dc39148b5826203fc37e42c5858a1502459c05507a922ae1d483a7125d11662ec845908ae197418d465b86d2196a42bc857091922962ec84cf038b0bbc39f81c50cc51d660a08c9918910a461488758911700a4202422b89c20a7a110c22104c608aa1dfc3bf1cc9221e16c8c92800f3d8c7b08f651cd6001c6ae40a186d6028410741b585b215dc1b3881517c208340da425f84be033a3f1c7e304990d2627e834890ff04bc10a867485eb0bd41b082150de603fc29443c185ea2dc209cc13906310ebe09583690fba0c641e083af0cc521ee1b88af88773163429e40bf8772084c10280be845708ac721487988b605ec45543b986d20ee418f81270cc502fe1b480bf0cc60c62435c37d05da0d845fd83ef06ad03e617780f8820b0ba4082485186ce15dc40a820d05b22f8442882a49037130440d48658236390240dc5c91035218e1588591069521763e0812290b3163406748538ace205487280ba90a338ac124428b85163eb4670484d90f63dc2425d02b09c21112421c1331a1120fe2608a88907b030411687ee906716342a0481b8baa138460881e4836b06d41244101820204c2029c04f00a6070a409c2dd0cad13a627284f4820f13a4083480f9e763912402c36906e91fee264843b10c51fd67408036879704bc295852507960bea1dac02d05f60ed474e435b89fa0d6a3eac33f0aea1f545ae47df8c0a05e23edcd1b008a0f922e0c6050b810cae19f857506562d723eac57f12e51f3e1a582488f9b130430c47c594a615923d9c01b18660e423d8ca8901fe12f23d0c56b0b061692231c5ab214236ac414446188c2118c202818109751e5e2ba8b5c8e7f04b439f40e781ce13d23c2c575056203ac0d0477d8c2616923b3c0ff030d1cfe092802c88bb112408d87a086e711741b9471581fe04c2225c44b20661a5a2ccc01f16b1165e301887c87e3165c2cc80ce806b00d40d443a395ea0dc455241f583ea09c21cccc17001d0b0e2c2856b0586225a0cec3710731007e00f84990071041612a888680e305bc227877c807300e449540498642138462e4039803e) (ReplayFast.packedGroup 6 0x18544028599035627cc84e80c9049e0e4611f85ac849f26041bc81591b923d7418d84d117460e4408a8a46835720141b383610b061dfc1b48615062a2ddc51389e904e2093c3a580c902b2220c798407980321dfc1b0898106f2185403c847b06e60d9c1b085830efe0da430b8615035608542d2857f091e0534412895312b6243447585bb123106ae24785831da606ac18d8b5d0bb20bc40a58a8914f101e600c877f06c226041bc861700f203f40978f9080f3182c2f1830d062a04b423b807908850e464758953126a0e9c3b6437380960d4e5bb807a869327a41f182ba82af32fc74087b082a730a40a9815d02ae362a0a9cda102a637ca187ca2917a22c4c7a48ae284b7064c46b4061900e20243e984bf00c2052212cc16d0c860e4211ac49f0912426c42b41ab811a0c6c452802482c3119c18d40fd88b211fa05fc807075212fa054c2150aad01e6414824680bb2c1c12a8a1e804b16044fe87b28033178c02e84cd112a00641768bfb026e1d1c435835302fa0334012849113e900961768bfb05aa030410289ed02c100662f18379004a006443e85c70ce2260470287008033009410a820d00ba01e407e84cd0bc622541098379015212741d78981003206ac18c8c751cc602fc0b4895f104a08fc2d5857f06f2260441282df07c616541f38dcb046a1da412c8349178d09664c084a708d20eac27c8b7b15ee28045578429020908d67ae81531c4506ae0548025093a085402e83af099a178c44a81fb021e1a8207dc6dd15ed01d638083e5072e341200cc0a9093a26040128215041a01e407e837900320c64322823504990066054805d099a00941098205061e01d400c819f09e2330c37384b8803319641098205099a006427a86e709be0d2c0678463146101d602e85e306f2009410680790152048407d81ab0cb2133444a849d130228b403a823f0e02197c378407580ea16ac09783b881f7133444a84a909ea25cc1ba40a980ba13340128215041a01e407e821301f6096433884990152172c2e685c9079a0c6412d8699017e0e7428584cd037e12cc27a425b80ba13342f18895004a0854106807901fa096424c86710b9a0c6426d83cd04b60a2c267425b83f6043c1e6828b164623748228b5684b30de44c0849f02561f7412c824d904a257a07dc025042a083402e807901fa13342f1889504260de43bf8981093e04ac3ee83191cc6096434582df02d220942bf891912b6254c2ce88ea80f3124402e84cd0bc62254249898106f201e42ba887d0fd61f3405d8701017e0fcc715825a80f3124c01282150b32017426685e3112a2604247820d145a084c0fd8379079a0564798860700f20c64087812101f605645e58743049903ee62c85e31f1204bc1b940798426083426685cd05e20c3c26e902b1cc500961bc805d099a178c18f83170cb6174c2e682ef06ea21f46388671130203ec24f802500f20aea285c19f0ead01e61bc8981093e2f2c1f185171f2100962f185d3055e1764090865b099a196401284f50952137c35180cf069601e412740258cb2173433881270356077401280bf07aa04bc26b886e804b009442c868a8953133427a85b5205635ea07dc05d099a0c5c2e98c710b9a19c42f18895130221f42ec837909ba142c24883170bb2173433885d70cb60f342548598800f073c70c8e6b01f6001a26dc9ed13aa136a054c291015201142cb476d9e623b9413d8d6880eb01d451444dd89ba21e23b0c0cd06f91b765578a011e922dea303cb9f11762bea2cbc0c10fc516562ec899489af35b47cd84151f11129e5cf8afb094e282a254c7dd073a056405f812f1f11115652c89f110990716709829c82b305640e28b968853135c2f48aae8577093c15d824a849b05647c588ad179907161d283a916e505661d383a916c501963ec8255106d0176032805d17f6084c12640e18982351a02ec05d093a38cc4af806500ba056410a805d00ca05640fd85e301c226045d189c3022a1a842cb85ae81c30174032815906f2178c44a86e9047e13cc4c080e082b311544dd807707c903f607e814a81c307140ac40759e6e3d4413c8d6c80cb125c02ec06513da01d402e89bb041a01944f6807500ba26ec10a80c3050238ac21480ef13aa03843bf86e91551038612680e1137607ec2f184a90b4621f4374895314ca256c0878941208a24d2254c24d0b3226ec0e285e310fa0f344c08760849b0bb445a8222838b03f484d405d80ca27b414080c10bc6132402e82ed17f60d5c5028205112a09b202ec06513da0384247814d0932132406182811c5610a407789d50bc6195c43e889509ea16642da898100ba1d844af406580ca0bb41118bfb0426071445a420b899213d20e2c06509920bb45fd8205140a178c44a886b05aa0586126883d17f101961bc80650022008405e81df0eda04c424c8065002200841bc80bd03be1db452b813080cb12a40e2816100ca0c642e68671107617642e6881f093d01ce1d487e680cb05840e2820b0dba16544c58379214a10a42f1887d13d2269c3bf822f13161b742f184f3214a432c039810f09e20a2c33888950b96092c25c81fb1646101c0328a2b13d5082e0b081c5093e294c10a820b062e17343034a53838a0de42cc89810b2a27ca0b0c16106321734338816106320bc40e2849f21360c642e685d30bb2)) (q (ReplayFast.packedGroup 6 0x193c10e887f010e025c3ec406180c201dc00183391301018603b837900060ce403085770ace214c05480a680c301dc1bc800306720cbc589895f17962b8c5148061099a02a42e8857511060c3c5e88b7f0da21b4c364873b10ee0bac61d8bb507ce02c2030c00306722b8c4af807716260cbc4e1806111060c3c5e886d10da61b2439d887705d62ed41f380fd016302c45e0406180060ce44af89c303b228a4571807716260de419785e30ad607b45bf809101fa2f043e6831103ee04545d1848f0036018468d82591a3107de6d0899b1a1107b62b5895f13860764571832f099603f45e083fd0d522ae47ee806101d205346f940fd886205bc08a834517461b4424786c910ee2ed2054c21b0e02090c2d640a78b5e257a03bc0a900ee178c30282ae80ef02a4106852906c215dc16c82a5009a093403b85c10df6029a054c2ed084602a407e82150ce903f605485e30c0a000c19c8179179502a603b81f701fa02a411040fd85da0d844b380cd01fa10e421d8235004e07b407c42218ad60d8430287230ad6000c12582210ad6000c4e085c10b5a090c45983e48443000c2b58221049742bc294422186c2178c2b587cd0b82000c19c8077021e2f2c5d18bc1179e0d4480f87050e5e3a5c2a18b5883ef000c05b822103ee08f42d541f780ee0bb41b084230c0a000c19c825b01f2092c124848f05aa17e444881f7102d092e5f0824a84b72fe407e87ce84430d842f1877d112908664a98ad517562d2c0a082ac83af05b40fb81a591a61bca0b6c8d31fd901de30285e300ee0abc3d0807700060ce45fa810180122f2a03bce3302021e84176836103ae08642c7858d11220fbc24b852905da0d8421180f90de61c541a5807682031e8417684230c0a178c12d816d041a0b642bb81a5158a14a4715804d049214dc4148535044204020b6c36105da096c2c788910b1a1e84001816d0c0a0ce41f7826d0ab614a4736802b01f20b5c2e084051a4e31540308b0916fd096e44382198f420bb41b081d7084620cc104c34b0b55071610a8b530bc60d9c2bd82190e32084410483c30baa172416988210389093e5aa8b2107d62d120d2c263041a14a4176836111863fb406082d10d3e0a6c0d288c6849b0bb41068265052e0b44461424b845222420b6c16d0df9091e583895315aa21dc5d5423985820b1211ac3ef112101de03b824883db0a7c52441d7845a0acc448415f8a1220bc3b1853a82af10ec27640fd819a1d844b5407992a62e5c5db8b07170a26da030cbb512be05045714043941218bc64a40198a863a5a001c01906ce0da430b86150006018403a804300f20ac41de83ad05ba2ae40468663063608fc24e836106f22604248814d049901e6030800300f200641b383690c2a055c1b9838101f9055e24c8061000601d402183c708ae01e400c836706d2182c30a85e3091e1fac2fc84590cc6176c18d81ed0a2616942ac8b5c80eb085455985d70635010e021849d00c2010c001807900320d841bc85e313020f8c07e849104260c2c2fc807481fb0c6c17782ba8087018403c80190c2a0dcc02183cd1cae085415d40438932018400c861500f2010c36f837318aa0aec2f1860b182e0c2c352848f0bf1010e10a81a7008503662f186a50635018603080190c2e0da41b3807901fa127406c40fd8562411c16e909d1faa029400a82ba81b300641b4836106f20d9c03c8003100a018407e89810c2a055c2d685a5092205341f28f3500ee08e418d815f025e198c2ca8439031210044af837901b2054a0afcf6709ae3c4c7168325155d055e5bb80aa81fb018424d80fc80c32014001807900320da41b086170c2a055c33885f10b96173423f831b00c20e440af8e4f1fb1057e1bc8f9103ae08d47ae8dc919ae057c49642358356053441241d79f060f7c66c41ab923e0e2c492406180c20e8a0abc01906c20da41b3800301fa166430a81571fb2427414541578b3226041bc81ab213a05647f18156835716644c0837913e505760ac859882af35a47ae8dc91d4a057412d40fd800600641b0837906d2185c07e8089010e02f44c087b703be301a001c01906d2000c18a823500f206ac1a44097989e3cda021c6e316ee01ec15d400380320c5403c836106f20d9c1b486170c1618542f18e65035627a411a83d9093a16b42d282bb0e9608e455380770922032438a813102ae17e408185490202379c3d880031302010c4af8379012e03660eb85170835025e1bc84f509aa145c2cf40439f123bac7cd8d6d1e6e010c06c8c4f012d08d600c8615046a011c1a9423580320c541b481ab13d201e415d41ab80320c5403c860b0c2a178c09684970932123c2fc8b77048e01ec15d847703e501e600c836106f21dfc03c8491130205340d5823507c6093211ac1ab00f2006430a85ad092205343bf836113020de411a823f049908d618d89e507c906ae03c801906d2185c30a85ad0b4a0d841b387a103561dfc30585e3061a0c543a58beb02ae0f8c02a824b0262040c414415793822604248904707ca01dc098810302ae16bc03841ab892e01e600c836106ce0da430a80790356093c1c08234872f012c03d4381842a084c1e683d307262d7211ac5830efe3b4c18d83cd0bb21734178823516b9093e1b4831500aa27041c041ab80320d841b483670efe160c03c898106f2) (ReplayFast.packedGroup 6 0x1d1c05581830cba30740b584e50e923ba42ad8750812f011c294809700c102ae22f8926808f018431b801b8156006c2f184cd026e018400d80ab008e138405c81af0c760bf2023c18500c2178c00d8369099a02ac023812b0612043c2ff83390ba205e60bc8b9716e62eac5e38bc3176e0fac3a984fd0e0a1bfc39d900f0aa633fc73041858156006c023812b0626155c17a40ab8036011c189836900c202ac16c81b68157006c0238061015605be1a384e1033e0a5c22240ab80c2006c1b484cd008e04ac0878339065e1efc3e080f91a9e11b438286ff0e121cec36290910e1619cc07d817b02de0e1c123818505d202ac43b8bb1174e30ec508418592322c2c57f85e90eb105ee5498ad513c22b3461d8ade82df05bc4a9891905d202aa0b7c163055a05045d88ba7142230ec57f40f995762e3c5c38b9b172e2bec07c906d05d213ba07ccabb173e282c7a48afa81cb0b642bb8815022e22245d940479c66011c00d836900c2039429480cf0639039600d804700c213841b48641047a0b3c2d540cf89c205ec2ec85cd049502b628e88ad09f22f32055c90d126a255c4a489410bd213e42248c78808f006c1b48061099a31d402382ed0a52081411e85d10d2216ac1ab82cf1c4e122a049ce791d11011e00d8369099a31d419c8047040a085410982411cc640ac01480e507aa02b2023c01b06d21334030831d0b9a0bc4815825b0379006e0da801a804b08bc5b082c88037018400d831306220c2401284230156033c07c8bf906421bcc07f8715008e092416e8bff0696024c2758750819f02ac00d80cf00c2125c00f834721162882055c02500360c24188831300c202ac07c87bf034902ae00d831306220c24012842302da2f840b78f1f0672033c05580610162069424b802b0812007c62a818511d624d44ab895311ae02442a183a71ae506160c28b73133a2de460d81d90a8637f20c2c185074e034460a89bc81a307647568d351bea1d0404880d0830b26dc50f82ad043505be0b6898b150a0d64315899904910096030803b00363c7c08780cf0156018419c87670f7e01c414f82210f1e00944c281119a9e0eac23886ff0d8a0a6c0ec8d20804b0ce4067801b00c2043c3df80710f1e088414f80ab004a125c00f8109874e04244c389bf137a26bc4c689b30bd213ec2a182e9089e1462084c1d9012211ec69a4025804a125c8454025892e288400f401b819e0ce4030802508460d841768529029a08141098241012e006c08483c10dce130427084b702221a741f241098e8e060c0c280ad87ca127a00dc36105da14a43a382050426108c084814d0846018400d80ad072608aa084c18301cb132424b8398804b0ce406780ab00c2009401d80318f7e00c4038403b86420d1c27084c11316118417984b711160602018c7bf006226fc01d89a8806307640188a37171e282c5b18afb20da0fac0b780910e2d01ae2e489de807700c44c389bd133a26dc4d7898d068226ca018c1151a1208840488a44804b0ce40678061006202c401280708063033c26480310296042424b8c2680630ce406780b100c2009426480ab007608141098241092e007c0188043025e003c60b8187034d00c603080cf0162009419c803b0482125c00f8a2d060e08cc11e8205099202ac2ff85e313161a3414586df182e00c435285ab0c3a01ac1264031860e08f4120820500c217fc2f186df182e1a940c384f10b563edc30e8cef044a073c018403b8992033c0588061015617fc19c85e300760c742ec85cd0216125c0fa801f04b603940d3c18f04dd03960218243047620c413185ab09ea27840ec8c730ac100ee05586151112125c00f803b01ca069c137c9bd0a8626da0d3d04f031d039602182430d3500ee00f826f0992262c159868d0b9611fc5f186df18aa305c2d6862b045e061c126803b00d7150c5858bcd17762b6c5bc8c3d144500ee6ed8f9119de01ac0a88e071a46385401d8dee819f018410a85731cca2224072831100aa1f0423e81311cee204c01080ce81cb0854559850700c215cc444822f029a13dc2ab83390a52069c16088eb121a255c4a4894112b624642f4844905d203947a442c1956639942b985c90bae175440d904f021a0acc1608043025e19dc24f42c187c60dca159c44503be02f41e241a79566175c2ea8e650ae6069c1df83730492206c16e904f021a0bec1e5879b03be010a156c98f17550a7e4db8ad5176e10c4583429b930e26bc525898c804b006c2708497004902b629483c10cb902ae72e8737213a02ac05682490182005411741b78e1e15dc0db82a4852f172c4eb4025804a0a7a131c98712d21f444d7425b89e2111212ccc6f20721892126cb73176e2c1c56a8bc7187a287a125c84b13ad08d63db879b106e2074218889a8443279c47589e112d210c450c421d8ac615942878402843702440ec8d1083ef0ddc31241ed8516007a0e2c2dd0d8505c62b585e302e222cc49f89c082e315ac79a40fd81fa17da016c02d080205c207ec5d50d45038623d839c816315ac2298060815316141618622814f138426080e10645025e11e811680ef07640cb4061812e018410a8ab30b9e155c5fa8077038a214204bc003067201dc03082150aae260455985d70ae61b8c5fa8e6506f209c404b832b1a3628a44e1888316fe02446a54097842a)))) (q (q (q (ReplayFast.packedGroup 6 0x432112c141029a38f20f8c22903e22242111c003151908867bd84111acd087e602869682871aec3668224827304e40018a42827304e41988a9a827304e44f7821f0cce2cd209cc21f166a15cc0a18b3704422ce427e8b3d0bbe0be459d86b10afe126459289210232088c574893f026604e439e86bd0e06089617f85b90bf904e64c9827502862cdc27e854d0faa2c5c04883eb1a1204e4599422384aa2dbc34b4221967a087c59a85850d61087e28a801f1679050e59e858b16762cf45f4801e8077004401d40f781ee050a10dc65506bd07ae04685730cae25f42d241c386761f8a0b0c1c3037e03fc4ff405383d6133410f860506ca31c410d805303ba1a44045856b112a0584361844c82c315ac0b0421f83d609ac4508a2d0b1215ac2d3421b83d6000c10f42198776048a107c1fd041d08561bc80ba82e707f40b9421383fa0b8c12a88ad203a1cac39990910d660dfc1a1420f800628ca106c003067508164758255123107d61f08cd883e7007c49640138026281a0f6c5ed04b507a60c186f283af0af480c41cf9b4e32ec0a88dfa837b355447541b7825e022c79f806580ca22fa0dac8cd126224bc22e88f0835f0b8c4b741ab8ae61b8c1e483b4834f09ec79341a58cda109a0cfcad913bd06364df811b173d061e6a18e96830b07f44f3417b90d2115a0bcc3a914a105ae1d4816a82e30ac40b7c3cd051505ae2f38ff519661c1426a873502d6188a0b6c3f70f8905ae2bf853282c315742d2412d8d761b3c0964131843e07ac1f4412d8d2e1144332412b891a127a093c2cd0561049604e8ae082430ff41f682690baa097208fc585183904461d58470821f15ac631410b81220fac6bf4109926624ec1d28924820f22ac0d540fb823216ca011c015004503e628783fa81bf030c3fd40238046037a073c18b09c5039627e87c881c3317c75340d985ee2122068c089011a12ea067c4390a7902f60a88df6817311cc0a2884109c6233a058c011069502b62c289fa8157130425c40a796c602445054097887e07ca04acaf707d62c0a03cc94f07d624d203acb73176e0fac5e3406b84ca01ac04a4061809e0a4202ec05d1586179c56d405d8bd217ac5d7400380ba000c030842301e501c662d8a4a80bb01842a580038006018202ac5750b0a302c4bf40459faa16b2018c2dd0b51000e001801b867e1fac431400f8e1a121a001c01b00063cf400d8003001e006c018822302422fec10982050846426c02285f50dc213942464045803600c41768a0517f60854111810f040a003c3ad860506d2178c0228b6902f100c600d80030036015479e8030807702f403d403987ca07b2018c00f008a006c01c8215042601740958031183a05ac27281ff0b261e4436b4031821e07ec0b780f91a9e11b438286ff0e5e4244018803b01f5017626683690632398c17880cf205500e600d800f099a17fc1b485e3063e0c5c09381210b9a0bbc012884b04b6186401c81be80ab03945024045801e0da42f184cd112900e602282950489003e00d80030072006c00782ed140a2fec109822306c2015438a874680ab015400d800f17f6084c1028423014d00e602a801b001e2fec109820505da0d8421186050bc6130c39f8f3d007217d46f681068073006c00782ed140a2fec10a822306c2084c09290cb040a2fe4211873f00aa1b9c0fd881b13ae125c27080e108f600e41f380e71fd6115410c89e1130e2abc56d84f901220e9c22340558036000c00d800f17f6081421182230426015437082ed140a0d840b685e319d6156c60e40558036000c79e805d00aa003c17683610036088c5fd8205140a069410a817080bb125c02ac49f00aa006c00784790445015600d85e3001e0bb45fd8205140a088c1b088950349003e00d80030c6e003a026c377112d011e02e8bc680770eac056403195aa2f1c5838f49143d003e01d8f3d001e011c3df801b0062043c02a820d06ce26ec026820e80ab01e403882210f1e044407c4031808e003c00d8bdb093e1f6c018400f801e043c0238497003e12643df84c90e1e01c4110829f0f1e0e9c02a81fb015a1cac39886c50d0e0a6c0ec8c7c80ab1264007810f046a1efc09680550bb217342eb86630c76101c0704055801e043c023801b09321efc264870f00e20a7c24b801f0f1e0e9c1108f1f1a4e04b418b861500ea096431d840700aa422c23d807b01a20b7413140558932125c02a801e80eb125c00f849909920154845807b09ea0b7430d85a880ab043c3c7829f1e3e04244c5840708f620fa007c49709921c3c00d84990f7e011c03880551cba003c2e6810b029a096c144823f10c203041bb8153031a322c4c3400f80aa084c1028047003612643df84c90e1e01c42ff83190c2a0e4403a847f001e172c12d8f55051101d600d83190c2a0e441028071182e1b7c06c814b051216041cf8a2d03f601c44d38be303d2169434989c7049a2094056872b0e66424439c86b301f605ec08f8371070a104414289e680ab132400d831b02c2173417780250e89011e00d8215008e01d42b98e6516ee01542d281310042122a023c215003601d423d8e64803738cc030801b0bc6011c176809708b6206c6754097808e0bb41b08423003601842f18097016225840eb8d8113d2069204bc04705da0d8421180610036178c2948215012e) (ReplayFast.packedGroup 6 0xe7c0558b5481a315cc50985810451031e6f08ddd07c23242062c5730a5608a403087c2815731ec13780450156031417f86bf0dde105c33380a6818b0b8455d40ab81561e22058cc7b1256256c49a894f11ae23fc4a0901f074a02ae38286a710c9027e4df89b307d6267203cc07912b5021e1988ade80cb297c292404b8042004402280070ae60e442928e650a0a012c10583ce80430044003849d04de363c24b83d90a2a000c0998021067637146e18dc71b3e091c0714021800631ea008c03f0ae6169432b843b057e00442d08e6d0a0208c47cb80648023027c32b85730b4a204c003849700061354272848b093a02240088021010e09bc09a80c5037208f43ba8dbe813f011401f8dad0ae616942d6843b05b202c405584e50696048c043809e816315cc2d2843b0b5a011424c8235047a02c41ca40ab8ae616b416c82dd0b4a10ec26a8045007e02ac062834b00c206dc2b985ad0b4a10ec1a582d9008a00fc6d685df127e027a055c57300cb055c2d24045800e01141a387110fd600fc2b98784808b001c388803f0ae6011424e86b1046a26d421d88fd0b41011602281230432096c5a94045807e011473686670ae601944ee83c90149019602280070e2200fc2b98e6d099608cc2134045800e1c443f584cb007e15cc0328045084e03240d0839314ce00b412b8667205e0db44c08315180e270a022c573008901960038711007e15cc2ef87cd008a0682003c5730b5a019411e826f0156169427880070bbe031c49f82cf20a6092a063c4f30ae616b4032823d04de08fc5eb8c71042e00fc1438667000602ac07885a5136a13c4003836d13161bac34290310c9a0d7c10d85230bb217341d883b7025502ae2b985ad09e613c400380650fd60344001823d07fe04bc046808701123dfc7be8f7b1cde0884251885e813f04bc3ec87b7117e21bc085889a800f15cc04f85230d6216b40039055017610e44e5400784de15cc04f852317c613cc278849d0b5a03c44da86b10926019401f85df179239a40ea9015194205340c4837d03be10e4155818b127e068c1d18006813f01942b985c9215e19c2032c5730b5a03c40ef80651566173c2b984f31792124c24e800309e2177c333814d0d6215fc7328be3073e39b427b85d504de126401f893f035a068c0f68379021a02ac04f81ab01b6031c07280fd12ba2e8472d8b1081fb0b8407e8af91c3a2c1207ec371033a07d44fb40e581ea240451e824d13a5031e0638a3481b70de409c814903e9031e55e8a9505c6396c77d8908818b39b401f857f09161fac02488bf10de226c072888e80cb15cc063865700061ac401f8e6d01e20b540ef85df127e0b6455985c909ee0cbc27880650b22048c4af849709220312032c57f0b4214f431387ff117e20dc032836f035d031e73685730a4a39942838be3057503165d18a8d1626396c5da409f818a031c2d0408b926a30d446b403f8cae07ac01f81c50cd501be29880da805b022c016806e8137399c1af402d8aea13141fe80fd02ea14442b2802d0d86026c7ee406f813e01ba075c20f15a9027e26285750116180c04f8037096603ac30885c51fd903ae30184c50aea0fd404681f70c31027e2f18e72811701bc1fa808b120501be2ba8203098a027c2ba806f085e2ae42ba806f098a180c30c80eb0d3501be2ba806f040504862ba85a680df170c037809f098a15d449b8ab8813f15d41b1812105b20a34152829d013e1bdc2d4428d852215d426283630c06186463885bf02420a5c1468202852f0b642e283630c1e15d4150842d013e0aa42d4429187ea023416d82b0824313140688121098a180c1b185751ae212da090c1210b7e00da137c32f052209bc4869015121d09be1488003066209ba14acc7b10850a461978289202a000c19a833714690a2600187ca83eb3e440fa8f8c84df0cbc3e586710bda2402134c5ed17d223e447981e511ee1efc19f80f508ca23c2131c49d11dd09762f6816a84b715cc79a424d9496303c7a4424b93023d7a124c35513b1091e2a386f8848b107c1e642358ae61ac400e9015087632840c44233886e0622115c94712890846337816683f30d7412941f786961a6a0bfc4af123e26440898a40815b192437b8c8880bb134c1b5885d1c42173c10840499c6607dc4de8003150e08ac5e78003150e02b458582331736123c0248baf1776113c0bf81fb03f22f0c55984f715b60174633417f800608cc5cd8a8702fe0c143608639091e2ebc0fb89bd02fe255c0ec816302822b6a119c003150e288c0fb89bd046608d40ec8956846b07dc4de817f060a1b04343879316f215d426588c88467000c543817f03f607e45e18e6515b60e7c69f41f7815a2c2c1b28605099a31c45e181f70b8a1f7a0fbcbcf015a2c2c3028365099a31c45e18e33116e08cc1ab805303ed08ce119860d0fbd07de0018a87015a2c2c3028365099a31c45e18e33144607f40bf833b18561f7a056ce33179e000c543817f015a2f0c0fc82530d724244511833d15b63f047a48251179a277c2b585c911120132056c573179e288c0018a87067a05fc56d88890dc609ac0568bcd04aa3d2436886d30d7a1cec12981fb156613dc2e4854f0afe07da119c621059d05fe0018a90805b05fc016422b8226255a114c4391bce100c74e802b002e15a2086c5d50bae)) (q (ReplayFast.packedGroup 6 0x414c84ab089e124c43840018006000402e87ad0fe221cc08d87f7101901ce001800100ba020403f80730f5a1fc427f887280e7000c02e808100fe01cc0cc80c703b21e1a039c0030f461ea4039876a800300bc000856710050006017809510720d8c17c807d00ba03540008dea812b017404a802f0f71025603e8499005e020403f8885013e1b5434384ff0129027e05980958006200a03ec0db00ba1ed4040807f017e1c84344819903b21e6202ec081010a0254266805d0d5a403c848873900fa02ac44c883505320d9444085e1000e22544538389117901f604a80d680bb025402e87d700fe020c00388a70db6027a02ec09501ae025402e886d01c6021403f8899018a1c74377873b00fa22f41c688a7082e0e9c1d5869510a901f604a8389017901760718605012a34e403f808301460174453807d1132031438e873b071222f41328be5055d01f6051807d02fa3ff42588a7f07ea097a071c095106a025405586d50e3e031406dc89901af00bc46240c5812a02fe04080850532031205dc0bf0745025605d809481a700bc6dc40bb86d6280c05d800301a502ee042807f01061814301876f01762f9c06b8bee81771dbc85a86030c0a028c82f80db049209cc05d80cd080d036e3b7808501063114625862d188d0256042807f010602543b7866117ce311482f862d1b1d0256001849d0932124c0698365012a036c3f440958102021404a87e1000e1fcc1d4889d0fe200bc401409581c609bc08c84ad012a209c017883881c701fc04187710ef602cc36986af0db60386003878c81b71e1c438882301661b443648a4b1015035e665902c81ab41443b740d38002147a068c0c70d061af438180d1023611b42dc826f05fd03460088cdb0fd9031e040807f09fe066c08a8010818b12ac440844f091e223205ec007114d02ae059809f80061ff204ac67b016501ce08c84ac80db181410a40658126073a030c52f064d017e43b812d0d8d01460708f448097004410f803e808b001c5db4041857e075a01fc91912361274013802f1226001c48a8003002200fc3df80371222245c0fe8072807f126448c4037804e38cc01b85750ad6237c47484fb11b6124c17088e30bd6010473f803e80831bfc3728449007f12644704037804e38cc24988e3006e239c47685ed093205ac47040379c66410c4764027800e07ca010c0210fe9008e0138022806b07f427d82e304aa094c215901d0d7e1ae402086af0e76424436d827f0a9e154c78580d70322104c15b8435039a4202019c7c702a237941ee8dd4805f13846d883470f4a1384003802f0932228c24e8c090fca1a14315801f01da05c2017c32109c213040018049005e00d40f280330b9612dc01b8377058e0a2419d8aad1e1100d601780030f4a1644165848b0c5603b40e1403380060cec1448f74805f000c19087a509c213043138629005e172c2c88593096e275c29e8037030200a41588404805f03c427084c10c4e18a42e582bf096e10e43d284e10dd61a145ca89d6805b03ac4f04021805a25b2008c00711f2240447f801111f612642c58268802323fc13188ff0926126447a825d11e5001e00880070cae0d1c0108e6d0a0200bc2e582310a7d00be00380110982195c27a84df0d460d2a010c0110982001c01f857309ea137c0c44011808a00fc0308581005e0254249857300420044032804b0d560ca47d780071d6e00cc6ed8cef02b608ac24c83cf04de3dcc0018ab303f60e7c2ef85fb184a0b7c601893f0dda23540da84fd07d63bec49c402f8ae600cc017803500223bd201ac04b008a00fc030858104de00840038f6f1d4233440ad82ab00d900ce0308021008a000c5ba402f809602542498021008a00fc0308581000e12646eb8c8f1b463fcc0a58d8d02aa01b41f08dd88023011403080950926008424c8ff30296018404a8499008a177c2e785d70042172461280511fe6141444f85210096001c0088c8f1b46363401a8dae802315cc01f8007008a004402580950a0e14040308521004217242828499113e177c2e785d7184a00bc028809f01563fcc28a803300be02c60a78cb680bf056c05e40338066320465b8c9f1982064c0e380d504ea09ec2a88cc88067034c02f8033006a35040c981a8806b00d40c58183031d00ce68e81930066425471d868f039101b6491892907d6247202fc0d31d6a37dc042843303a63a4435a806d054e18fc323906b0e4a03dc2a2805f045e3a52055c04319de376c0558ec11b0a39240588efe815731040558d791d6e3bcc058c193006902ae6918dfd1c0e064c212409f812a00842e48061093201142ef85cf0bae3094028802f1fe6141444f803f0b02012c003809f0926052a04fcce9013e3ac46eb81931ae9027e75881a91c6d018604a8493004215cc2918003093200fc022839b0a5607ec137804b0022001c2d68d8f05160184099817f02721f0c48e8a3f101e2c5204ac04b0042011401f80ab049e0a2c01f8045000e00446c780ab013e000c27a84c918f6185c010826f073e3fcc72b80c70162296c5b68b63103221940628094818f31ec07a8bbd173e20644328b0f018b0b7c33381e881630fac53d8b8f10ca0b8456640ab807e011400185730b4a16b406880070022363c27a84c918f604cc2bf802104de012c05880c7168a265c5908a4d018a) (ReplayFast.packedGroup 6 0xcfc3cb87a101be102a03bcc7d16d901a6006800314f50116006800314f601141cf805b0006039c00683d904de2e3c0ec8e4100fe19445f682e105ce19bc38481630d1201dc0e581770cf219a40a38481093d0116006804500b60034001826f01ce2e3c09983a9041a36f202dc00d136500ce0528080801b124c0068095093207644d080af204e260a006c0af093202740018133092609bc0068b8100fe19bc0b181670276019c55f82e11c820e7c1ef8032801b09bc24c80af013a031402d8069017e19bc3868163028204f409f8ab51306396c722875d0b62112437f87090b6e0b94344807702ee19e433f800d0e4e0e84318848308661362062c26f093202bc04e81670cde02fe04e826f0d76314c3668e45156902be001849314da25c40ec8a2f028212641378a6101ce0d3c66d409d822604644d0409b800e252a030c007158d00d60018c86804f30642ee85e30f96314200fc0070006007c527801f006a124c55280270272409c24c8b30806b001c2cc4025972e124c0178b8b1706113c5cb893b0006298c2ee8029156e053417081410bd6026c5c98035004a01847044035956e24ec01a8b8280a715bc2cd816c805b1b5c6c78439187e31a2015c575099600bc08f84e905263732014c7bf0b7a00b4014857d1a721fe2014c5bd0bda17d42f980c5005e2534003802d015e012404b80030bca00a400f802b0752150c28c82e1024a2874561402b95aa2eac64382e10eba00f2014c02d0bda17d4017894d000e17cc2de80c5015e00a456a8bab204e00f2014c5bd0bda17d42f980c5005e2534003802d015e012404b8029013a2ec43948a248053031401783d9010a00b42f685f5129a001c2f98049012e16f40578029073e014c81b803d0512046415a844b030900a62ff85bd10fa15d43f58fd9005206c438884e7120500a600285751fb217fc2de887d00060db40108a6f0052037401540af8092025c00185ff146629c407a887d1c662744057897906da014c1cf803d000a1d3c26a8a6e815f40dc51d824d0079014e23580530e0900b62f685f30092001c04b85f5005e253406280030bca00b45198a71150229ec6d280f514b60fac71989d1020a28ec7fa87050dfe002437780af017d00b671985ed000e03142fa80c7158600b4068c0fb0079031e2f6802f0be6012400380970bea25340628c2d0d723d3401e40c5800e00bc00185ed0be617d42de85ff00922e3c5348b8715762e5c27c87730d7203143fb82af18f503162f685f3009200bc5c78abb0bea2e1c0018a69172e13e43b986b910ea282a04bc4f909fa2f1a012c5ff012e009205fc9b712f226bc3bb898680e72aac03984951aa502f600185ff01b2102202cc2e104de314c02c86b909aa1b144bb8626806b12041124001800200d2006c001001902b627380ac81732114089803c816724f41d38178814b12642f68515014a02141ec86710486027c0b740a5800602cc51780030166029404282b10172216c52a40b98e621c1c39590911c66000c05989cd010a177415887bf14aa03d41d38f49147212643ef80b914c102ce04280a50a8638cc05e81fd092602ca05ece33010a02942a187bf017a285c79489da817b02140528543202a0cbc27c80ab120a0c0424c8ab4814b2efc0018a77014a2efc56440a585c22efc80a832f0f7e38cc0428bb9142a07f415880a5203902ce47289db044a283a055c1fd18c2258a052c3a716d5027e31d87eb1205026e2f686710b16150411b85aa812b07644d6408b84de0c02042c081000e007c24e8bb7092e2e3c248800314f62e9c7198a19007a020e0fe80fa81032f044a88493175212640018a7d172211241378acf05c217ac0a0890b001d01fe08c814280f309e413e8eca80e72aac465827b1da101760178bca8097001c0ae8365099a00245cb88a916e601d45db8145113a1c140b486ef082e023c0df81dd093e19f4080403d9c66012c00389530006004461081bd007a01cc4ad890d09f6273c35f80538e761f52027d043009100f6001800711d6254c4af802f129e004401e804b011624d40018007037a235c4a9895f005e00444ad807909f6340c2238941074e125c495404b80fe000c0038e33037a13344af801118421e6c025811701020d9402e8053009d02064af802f129e047c4a4844f0006001c0de89530022308401f837b05c6094c18180488097000400180071c6606f44758953002230843ca895b001200fc102803503f20e14025407f8006001c71981bd11d6254c4af802f129e0044610893500e6256c03e8009007d01f61298dc1187501ce71988eb000e254c4af802f129e000c008803d823e2524227837b121a00f4024405d912a0834615404f80ba0d9426982dd05aa01cc0278057208d01ce07c856f04ce04c432a83f70c69017616c8d328057000c265861f0c3600bc2de8fe5083a00ac00b8e1b014a0304136809b06d90006000807300ba000c3dd405d80e600043b8807300020174040807f03b2044c0ca86830d7a0ccc3de407380e601f43bc80e100fe020c36d875f10e901f6039805d010201fc04181d904de044c14181950d061af41998007102101ce001805d00fa124c06884990fd1017602e87a700ba000c3d180010f3e01fc0418073138a258a039c1fd000e1eba000c07d093201f4040808500e61a0c34086bd201e))) (q (q (ReplayFast.packedGroup 6 0xcc4a68029009a188c26a84a50e361cb431d8007004e000c02c863d0f56012c5344059825e0822026c039005e003401a802b00520fac019894d013e18ec2068007004e000c2bf85930b16188442380490e7a1cb4381885b003e013409786d718f604444d48e330fb6029c14a404d87d6001c01388470e7a1cb42068d950f5625d46d2804b83fa38cc5054033807200d40038027092206cc60e801f00d201242bf8543134900ae017800d0072001c013802b0afe162c2c28049006a0fac423873d0e5a216c031402b892e000c01c85a50aee001c013856b006a13ec30a848f005e003400f803d051200cc2e685f30092216c2a1872b201e1ce461b825100963f140b48fed0056224a025c5b9089e29c428d8a10806700e4144840d0ad600bc08e800d006a0fac7b78039041900c620685ff0062012c2e48029184622e2018c585023e15ac206802f009a00a40198165006202b2026c5850ad6103401785ff0e4601340198625069a02a2026c5850b9217cc4ef804917c20a24106806e809700bc035804d0c76012a015c4fb003200ac227805913ce278417185eb00e1016622784fb03fa01f43948a92805729c457f8a1103fa01f200cc0190922007c28a8059005e047c60e81b3091e00ac00680350afe01240ac85430aaa1f9c5b140598032124400f848f174600f4144830104450066248801f0a2a0164300856b023e0174514838f091e036406b80bf1746270c006815904460174514811b0dea0b64087870500921cbc00c4059806a07ec248801f00d201745148577071e035c00682d9053a0a94128808f00b20ac45bf4069806a007c28a8003005e30740d9848f001a15fc02485431c6600ac0ac855503a100ae60e859303fe00aa02ec1fd0445016627d83eb186e0e9c1eb4035806a2f4202ac543003d00d600180f5010e00d44df8adf00aa2e7c0c6846f0d821c1c017901f0019015600180f515be021c02a88bf005e123c264800d1762113c0038069004e2894394809701e6012202ac00301ea2c3c01a89bf005e02e40064035800e0154587800301ea308401a8a25004e07f412986b90d8a00f402e803d00aa2c3c00180f5184200d4512802703fa094c35c86c5099a0774274805880bb2c3c45f867d00b32ec45258ade80ab133403480070012009a029c2d903b5012e2b882610b120872023c003150501061d2801e806b17fc0634027979600f40018a81004e26dc56a80350e262eaa01ac0031502009c4db803d15aa0ccc36086870d7e1cec08981d900ba307424784e5001a065c2bf85850b1601642518965178d009e106800300ba009c583804100b602640258bab00ea00f401a8ad5029a02d2013c5ff018e0cf431b802715aa287c19e803d175609340298bc6804f017419e803515aa083402a8bab0bea047c12c804700ea009c797405586e2287c19e803d00062a041268a4b178e1b1c05486cf0b92067a029c58502420b54029805480c315d4030404b86ca13340528605017e01a43b28491091e012a04fc6cb0c4e189402484d50afe0d6a020c56b011500e601c80db093a02f201cc03909ce127401d809f008211d204fc49d202a090471580db013e007c24c8e3301c20394073860901d63d6c77e8d8301a6078411d81e31e41034e06d809f093a007c24c83a5082600947dc856d01a503ae04f84991c66127400f860901b60cb432983a501a6140c01240e781ca036c7cf40e5893238cc24e801f01b638ac80a824101c2027c0728fa1065a35bc2088f9d022e034a072c3db0c1235e47798f59082a07840f1823b1e35038607280e107b635e4779827d1eb103860708f5281cb35dc7ab827d1de1036e04f849d0932001c1e6409f8bda027a01cc00715a617b424c849d0c76027c1e680db007216b401d86130dae3f8c27a40e383fa0c12070ceed04fa35ba06fcca90946338a06ec36b115d015e1e680570026132c2be81a481b7036c121901481b7127424c83cd017b0a2c00f40ad805e02b2013c027017900b6013802c81b3009c21e40a9804e02a206bc0270f99035601383b2818f009c15740c5804e1d3205fc02710f902be01386d8814b009c44a409d804e300a04dc02703cd02560138c3e8117009c49f4085804e0dd2040c02717b101a6013813680c3009c30c4059826631ec144820d1b89013e262800c80671614311400d8006013c006800714e90036019800c809f003404080a500c2001c02784990019013e0068081014a013c2f68b8b092604645d28cf900b1013e0068081014a026a006c027010217fc02782af0019013e5e0800314f601a458182e3000e2edc50c81fd009e2db404283a7011640740948bbd0a860dec024408b8006106203bc0270fbd01a6013800d000e1f7c5db4063892e007a02dc027206d013e0278b03007a009c040800304de00342ff81e71432016c2478ba714f6001c5db81fd04a61ae43628a4b1599016e0138081000629ec04285ff001a2e3c01e81e71432001c5db81fd0115013e013800d03762df45db400d801a026c0068033007901161d4801e801b0214013826f001a016c02284c900d2044c0038bb700ee018c5b68577026e2c0c34b86bf01021cbc42d804e80c701dc2be8045010234e40314077801a001c5db805b03b201a40898045000609bc50c81fd060a1afc360872f0d0e3e2c024807702f6) (ReplayFast.packedGroup 6 0x6c003802900ee011a014c099000e024401e801b06f20f3422080291f11003604c807f00622f74009800d0296008a00ec0690039019604c8039135500f604c803c805707640154043810e36a2011c04300460192021c0b5012602c4021403780820464035400d806e0032015c26f005501ce13780d880a309bc028405f84de017a000c26f000101c61378f0680d709bc720406784de2192031c26f1215015e137882a80a702dc006404d84760032024c0b3001900ee121800c806b0904006403187ca02f2016cdd90047376c04b8c8e801702640488007005a2f8c0268023001500b601180911fc602f2011ce330045009e01380299f06023c7c640279e2635b477582271ea1007e0138029011e007c66f402999ba021c7cd40279f0e335c04b8f888047003400d802d06f2008c01380910132001c05780bd047238ac1218241005202ec7c6808f1f2100a600d8379005220047c1402d801a009c056809100360d9405e904b0476150429f86450069008e04884f109e6009c01181dd0059008e044808d0076008a016c509015a0fc429c402783ba02b40488099000e0f343c5802d004e0fc4062815e805b032c1e6809b0146015c15140278132001c04883cd005a00c4013402d815a02640038091079a000c58084f309e2014c024802d0382022c7ee80cd045a182c04e853f0baa20b2029c1a30132001c04883cd002640b4038402d8132001c04883cd0f16000c58084f309e200b4024c615048a0702016c02d010a0704018c3d100b100b6305802d067d00be1378dd908da1c243398167005e007c6ea402f84de376404b8166804f03a404a828e801b02940064023806201d200ec06b0171005605180dd00a500360018099001a04cc00d858704de36fa006c00d04de00ba006c26f0122009c715803b099a026400d8003002a0074006836502c2077404f80c900c61d8431587ee803b024400d839705023d7a00ac0911c56133404c801b000600541cb8be3018203bc0b0836b06ca20043c1802304d500560488e2b099a0264001800d06ca05840ee809f002a023c7b9401580ce0244069400d8122026400d8379001a08fc024809f019202ec7b4400d8036024471584cd013201fc0018015144e27fc8458cad018603fc0818d8f02c201f4053801d0019005604f801b06f2024471584cd01421e0410080a71fd637a406a801504e201cc40080c88143027c0488e2b01b6035c6f480a081b7006c1bc80910b4603267ae808f1ecd02860488e2b01ae3fac00a80a1013e006c1bc80911c56026400180c91eba35746dd8a73082a272408c89f88193006c0488e2b10020324039840f04d609c42af82b881af006c1bc807f1b1e06e40a9897b081e0322017c091005d018e1bc806316c1034e7b4839719a1008e01180ca819321ec5584023840e008a057c0ad0a1900de5808309015d006601b8018817322c400c401d803a0062059c5fb003102b62f78018815300e44d140a78c2a26c2027c56f009d025620f8094814b0064663814c813f09bc7b840998932006201cc0190072000c5358abd01061c4c4a14091893a0062041c06f00ff124c00c406f80362e2202ec2e305c22a52024c0190a4e19c2011c4b5004500f60598578806b17540404031806200d401e8049010e036c65740499f46128c73d403d812e023c06f4035806a025c0478ce6806b33ec0438fa6806302e4242801f01c100be6688f73012e3dc2015c11900fe0842013cca10033001c041800300362a3401582890032006c0138b7f005e38cc514805d042604a401a87a1014900ae07180030132009c01e801b006200644e18b7f012200bc015403d803638cc514402b83fa00f414481130506029c15a806e8033213c001801b003200d4144803d013e009c5468a29015a00aa00cc0d701321e840138289007a027c00c84970036012405284f90152034a04fc01b0446006424b8c210192039402e82530d7e1cbc04f87a1003628a44608027006a000401540e58062038e00d8b128193028c06480a3018e2f745f18632813f009c02480a50ea9017600d8a2900ba009a041c497003101c62698060803301c400380271c66000c00d803d013228a400c8083176901c600d8ba280df01243258034801b01c4740800c809f013c03784208033006404f40e19d1a3eec2518fb881b733cc2518cfa81b3046405340d7803628a203cc43900f1034e0fe8c6101c5012e025810881a301141c140b999fa286c65840b59d6632dc04b8eb68163025c05840ad951a02a608989c2814f038c62f8172814b012402a8026813f001c013409980362a3200fc3dd003d025e1f0801e811f0f6c00f408787be007a03ec4a109d901e62508406801b12e4006407589760032038c4bd001901be1fe800c80db0fe4006406b898e0032034c6030019018e0f781f0804b00945cc40598bfe01b2026c171003d012e28a810680670ac416c836c805300a40198d4d04ee355a019c079034d00be1d3801e80533b2c6a082791da9006e00d8028805707f415a80e3073e1afc06486af011e049c1424029805e003401c80290056123c5b3844f1c6628040018a5b000e009c3df803509f6219a015c039000e009c001802914b638cc50081fd005500c603b8026805700e40018b6314b600640688b66805300e4018802f001a00e401a83eb0056)) (q (ReplayFast.packedGroup 4 0x46c170807100ce01a41cf80bf000a013c03680210065004e0098099001e0ac401d86ed026600b2009c099001a002c3d084cb00fe0ac401d813300622f7400980610296008c00c827506da1e5c1c98020802b02642698014801f003400b82e1001e024402a801f01a2026427c801b015638cc506401f803e0264041401f801e024402a800d002e01140288019001e024400b800d002304641708010801f003c00d800712a9003e04c8007004a003400b801b000e003c03f8bac801f17a417084490282018c00740178036001c56b80170132006c55e40178036003400b8027109e00a41cf801f13c500a6158803b07c9009e00d800d004e007c1d58ab0804f006c71989e2802f00340228055030e005a00fc073121d005e00d890e80230114035400d80920264003809100220f34006801b017a00ec71580530b5a1ba4309801f09ea009c35b807b002e3a0404c8091000e00441e6800d0266006c52e85870f85009e04c8091000e00441e680bd00a600ec2d6861300360034374801f09ea31cc34d8e2b009a00d4719852d0c8a14fc01385d50102110200fc00b1316269c2d0401181320034099801b01220ac401d85870059003604c80110036001c04880290fd615d419f82b100b626d4024803b08820de4380801f013a2f4c067800c8053) (q (ReplayFast.packedGroup 3 0x8a007c00f0022006c0104011803600340078bc515ba00444ac4029813201ba013c099097d009604c894280470264506402181322e7200fc0991579006604c8ba0802f0264012401381322bf2002c099002600141e6800d0266007c01c811b008a005c02b81fd0031005e04c80390236005a00fc01b000a007c46c801b133e003401b82e11311007e00d80648027006c4dc80990266234400280a90026255404c813311a2001405483cd001a005e0ec80670b7200ba009c099001e0034025804116be0764015800b00850016009801b13720264007801301520014568800b00fe0ac40a6803b0266008c4834005801a) (ReplayFast.packedGroup 2 0x122000c003807f0002006c008800d12aa2eb48138ad68003003c3d0800b000a000400e8887002a01e402c80c68003003c00287a100120044022801b001a0174035811912ba23b43ce8001007d004600d800f0016001400687a1002e009400f8019099a01fc03b8029004e004c126805f06d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29905 : (runProg 6 (evenMask 217) (s29905,get4 s29905 0) p29905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h32 h35 h64 h76 h79 h84 h91 h96 h99 h104 h108 h112 h116 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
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
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have good : Claims4 f s29905 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4310 u63 63),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),(R Z5266 u60 60),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1914,Z6176,Z1914,Z1914⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7204,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4583 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5406 u60 60),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2189,(R (R Z6724 u35 35) u99 99),Z2189,Z2189⟩,⟨Z3451,(R (R (R Z7378 u35 35) u99 99) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4798 u63 63) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1312 u58 58),(R Z5558 u63 63),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2535 121),Z6889,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,Z7569,Z3708,Z3708⟩⟩,⟨⟨(R Z646 u79 79),(R Z4956 u91 91),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u32 Z1612 32),Z5753,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2849 u56 56) u63 63),Z7026,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨(R Z4006 u76 76),(R Z7768 u116 116),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4376,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,(R Z5302 u63 63),Z932,Z932⟩,⟨(R Z1971 u104 104),Z6304,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3257,(R Z7255 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z290,Z4678,Z290,Z290⟩,⟨Z1126,(R Z5450 u91 91),Z1126,Z1126⟩,⟨Z2295,Z6758,Z2295,Z2295⟩,⟨Z3506,(R (R Z7446 u35 35) u99 99),Z3506,Z3506⟩⟩,⟨⟨Z472,(R Z4840 u76 76),Z472,Z472⟩,⟨Z1346,(R Z5661 u60 60),Z1346,Z1346⟩,⟨Z2596,(R Z6912 u104 104),Z2596,Z2596⟩,⟨Z3741,(R (R Z7625 u104 104) u116 116),Z3741,Z3741⟩⟩,⟨⟨Z680,Z5013,Z680,Z680⟩,⟨Z1714,(R Z5785 u63 63),Z1714,Z1714⟩,⟨Z2877,Z7073,Z2877,Z2877⟩,⟨Z4056,(R (R (R Z7801 u35 35) u99 99) u116 116),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4476,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1010 84),Z5353,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z2054 u48 48) u56 56),(R (R Z6468 u35 35) u99 99),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3352,Z7280,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4729 u60 60) u63 63),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z5477 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R (R Z6799 u35 35) u99 99),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3569,(R Z7486 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z503,(R (R Z4866 u60 60) u76 76),Z503,Z503⟩,⟨Z1464,Z5682,Z1464,Z1464⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z6952 u35 35) u99 99),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3808,(R (R Z7672 u35 35) u99 99),Z3808,Z3808⟩⟩,⟨⟨Z703,(R Z5053 u63 63),Z703,Z703⟩,⟨Z1753,(R (R Z5837 u60 60) u63 63),Z1753,Z1753⟩,⟨(R u121 Z2951 121),Z7131,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4199⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4530,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1053,Z5374,Z1053,Z1053⟩,⟨(R u121 Z2126 121),(R Z6584 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3413,Z7332,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z342 7),(R Z4774 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),(R (R Z5505 u63 63) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2430 112),(R (R Z6856 u35 35) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3619,(R Z7526 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z563,Z4925,Z563,Z563⟩,⟨(R u126 Z1533 126),Z5713,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2766,(R (R Z6994 u35 35) u99 99),Z2766,Z2766⟩,⟨Z3881,Z7735,Z3881,Z3881⟩⟩,⟨⟨Z811,(R (R Z5220 u60 60) u91 91),Z811,Z811⟩,⟨Z1837,Z6008,Z1837,Z1837⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7161 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4328 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,Z5273,Z897,Z897⟩,⟨Z1922,(R (R Z6208 u35 35) u99 99),Z1922,Z1922⟩,⟨(R u126 Z3198 126),(R (R Z7220 u35 35) u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4604,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1104,(R Z5413 u60 60),Z1104,Z1104⟩,⟨(R u108 Z2222 108),Z6733,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3458,(R Z7386 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4808 u76 76) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,(R Z5576 u63 63),Z1317,Z1317⟩,⟨(R u121 Z2544 121),(R (R Z6894 u35 35) u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3715,(R (R Z7590 u35 35) u99 99),Z3715,Z3715⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4965 u63 63) u91 91),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1623 32),(R Z5760 u63 63),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u120 Z2855 120),Z7043,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R Z4012 u76 76),(R Z7774 u116 116),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4392,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z944 84),(R (R Z5312 u60 60) u63 63),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1976 u104 104),(R Z6332 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z3261 u128 128),(R Z7260 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z296,(R Z4688 u60 60),Z296,Z296⟩,⟨(R u7 Z1132 7),(R Z5455 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6771,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3522,(R Z7456 u104 104),Z3522,Z3522⟩⟩,⟨⟨Z484,(R Z4845 u76 76),Z484,Z484⟩,⟨Z1358,Z5666,Z1358,Z1358⟩,⟨Z2611,Z6923,Z2611,Z2611⟩,⟨Z3763,Z7637,Z3763,Z3763⟩⟩,⟨⟨Z686,(R Z5019 u60 60),Z686,Z686⟩,⟨Z1726,(R Z5795 u63 63),Z1726,Z1726⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z7080 u116 116),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨Z4083,(R Z7815 u116 116),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4491,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5358,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u57 Z2086 57),Z6500,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,(R Z7290 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z328 71),(R Z4734 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5483 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R (R Z6822 u35 35) u99 99),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3575,Z7503,Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R (R Z4874 u60 60) u76 76),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5694,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2719,Z6972,Z2719,Z2719⟩,⟨Z3830,(R (R Z7690 u35 35) u99 99),Z3830,Z3830⟩⟩,⟨⟨(R u7 Z714 7),Z5197,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,(R Z5859 u63 63),Z1757,Z1757⟩,⟨(R u121 Z2955 121),Z7137,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4220⟩⟩,⟨⟨⟨Z156,Z4539,Z156,Z156⟩,⟨Z1067,(R Z5380 u60 60),Z1067,Z1067⟩,⟨Z2145,(R (R Z6632 u35 35) u99 99),Z2145,Z2145⟩,⟨Z3425,Z7347,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z362 71),(R Z4780 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),Z5523,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2439,(R (R Z6863 u35 35) u99 99),Z2439,Z2439⟩,⟨Z3670,Z7533,Z3670,Z3670⟩⟩,⟨⟨Z599,(R Z4935 u60 60),Z599,Z599⟩,⟨(R u126 Z1545 126),(R Z5724 u63 63),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2771,Z7001,Z2771,Z2771⟩,⟨(R Z3974 u76 76),(R (R Z7741 u35 35) u99 99),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5234 u63 63),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1876,Z6068,Z1876,Z1876⟩,⟨(R u57 Z3033 57),(R (R Z7181 u35 35) u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4347 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),(R Z5283 u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1928,Z6260,Z1928,Z1928⟩,⟨(R u126 Z3206 126),Z7229,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z267,Z4631,Z267,Z267⟩,⟨Z1114,(R Z5427 u91 91),Z1114,Z1114⟩,⟨(R u112 (R u108 Z2273 108) 112),Z6742,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3472,(R (R Z7404 u35 35) u99 99),Z3472,Z3472⟩⟩,⟨⟨Z444,(R Z4816 u76 76),Z444,Z444⟩,⟨Z1326,(R Z5583 u63 63),Z1326,Z1326⟩,⟨(R u121 Z2551 121),Z6902,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3721,Z7599,Z3721,Z3721⟩⟩,⟨⟨Z657,Z4992,Z657,Z657⟩,⟨(R Z1680 u35 35),(R Z5767 u63 63),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u120 Z2859 120),(R Z7048 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨(R Z4032 u76 76),(R (R (R Z7780 u35 35) u99 99) u116 116),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4404,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z997 84),(R Z5323 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1987 7),(R (R Z6376 u35 35) u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3321,Z7266,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z304 7),Z4696,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R (R Z5463 u63 63) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2332,(R Z6777 u116 116),Z2332,Z2332⟩,⟨Z3533,(R (R Z7468 u35 35) u99 99),Z3533,Z3533⟩⟩,⟨⟨(R Z488 u76 76),(R Z4850 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u32 Z1395 32),(R Z5671 u63 63),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2620,Z6936,Z2620,Z2620⟩,⟨Z3782,Z7652,Z3782,Z3782⟩⟩,⟨⟨Z692,(R Z5028 u63 63),Z692,Z692⟩,⟨Z1741,(R Z5812 u60 60),Z1741,Z1741⟩,⟨(R u57 Z2940 57),Z7089,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4103,(R (R Z7822 u35 35) u99 99),Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4500,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5363,Z1023,Z1023⟩,⟨(R u57 Z2100 57),(R (R Z6542 u35 35) u99 99),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3378,Z7298,Z3378,Z3378⟩⟩,⟨⟨Z334,(R Z4745 u76 76),Z334,Z334⟩,⟨(R u84 Z1209 84),(R Z5494 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u126 Z2393 126),(R (R Z6841 u35 35) u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3593,Z7512,Z3593,Z3593⟩⟩,⟨⟨Z548,(R (R Z4882 u63 63) u76 76),Z548,Z548⟩,⟨Z1484,(R Z5700 u60 60),Z1484,Z1484⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6980 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3839,(R Z7703 u116 116),Z3839,Z3839⟩⟩,⟨⟨(R u7 Z722 7),(R Z5206 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1761,(R (R Z5871 u60 60) u63 63),Z1761,Z1761⟩,⟨(R u121 Z2959 121),Z7146,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4236⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4555,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1074,(R Z5388 u60 60),Z1074,Z1074⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z6648 u35 35) u99 99) u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3437,(R (R Z7363 u35 35) u99 99),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z368 71),(R Z4788 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1271 121),Z5528,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R u108 Z2487 108) 112),(R (R Z6868 u35 35) u99 99),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3677,(R (R (R Z7547 u35 35) u99 99) u104 104),Z3677,Z3677⟩⟩,⟨⟨Z611,Z4944,Z611,Z611⟩,⟨(R u32 Z1554 32),Z5738,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u126 Z2807 126),Z7010,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R Z3983 u76 76),(R (R (R Z7749 u35 35) u99 99) u104 104),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩,⟨⟨(R u65 Z851 65),Z5250,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R Z6084 u104 104),Z1893,Z1893⟩,⟨(R u121 Z3047 121),Z7192,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4356 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z908,(R Z5290 u60 60),Z908,Z908⟩,⟨Z1957,(R Z6276 u104 104),Z1957,Z1957⟩,⟨(R (R u126 Z3210 126) u128 128),Z7248,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z284,(R Z4643 u60 60),Z284,Z284⟩,⟨Z1121,(R Z5444 u91 91),Z1121,Z1121⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6754,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3500,(R Z7421 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z456,(R (R Z4824 u60 60) u76 76),Z456,Z456⟩,⟨Z1337,Z5655,Z1337,Z1337⟩,⟨(R (R Z2581 u54 54) u58 58),Z6908,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3735,(R (R (R Z7613 u35 35) u99 99) u104 104),Z3735,Z3735⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5001 u63 63),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5778 u63 63),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2864,Z7062,Z2864,Z2864⟩,⟨(R (R Z4043 u60 60) u76 76),Z7786,(R (R Z4043 u60 60) u76 76),(R (R Z4043 u60 60) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4419 u63 63),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1002 84),Z5332,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2019 71),(R (R Z6424 u35 35) u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3337,(R (R (R Z7273 u35 35) u99 99) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z315 7),(R Z4707 u63 63),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R Z5469 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2344,Z6787,Z2344,Z2344⟩,⟨Z3563,(R Z7474 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R Z492 u76 76),(R Z4860 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u84 Z1435 84),Z5676,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6940,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3799,Z7661,Z3799,Z3799⟩⟩,⟨⟨Z699,(R Z5046 u63 63),Z699,Z699⟩,⟨Z1749,Z5828,Z1749,Z1749⟩,⟨(R u57 Z2947 57),Z7122,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4119 u63 63),(R (R Z7835 u104 104) u116 116),(R Z4119 u63 63),(R Z4119 u63 63)⟩⟩⟩,⟨⟨⟨Z88,(R Z4510 u63 63),Z88,Z88⟩,⟨Z1046,Z5369,Z1046,Z1046⟩,⟨(R u121 Z2119 121),Z6572,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,(R (R Z7313 u35 35) u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4750 u63 63) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5499 u91 91),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2425 u48 48) u63 63),(R (R Z6849 u35 35) u99 99),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3608,Z7522,Z3608,Z3608⟩⟩,⟨⟨Z554,(R (R Z4897 u63 63) u76 76),Z554,Z554⟩,⟨Z1496,(R (R Z5707 u60 60) u63 63),Z1496,Z1496⟩,⟨Z2757,Z6986,Z2757,Z2757⟩,⟨Z3861,(R (R (R Z7716 u35 35) u99 99) u116 116),Z3861,Z3861⟩⟩,⟨⟨(R u32 Z770 32),(R Z5212 u91 91),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1818,Z5996,Z1818,Z1818⟩,⟨(R u121 Z2963 121),(R (R (R Z7153 u35 35) u99 99) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4248 u60 60)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4571,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1079,Z5393,Z1079,Z1079⟩,⟨(R u108 Z2175 108),(R Z6666 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3445,Z7371,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z392 1),(R Z4793 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R Z5541 u63 63),Z1288,Z1288⟩,⟨(R u57 Z2509 57),Z6873,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3691,(R Z7555 u116 116),Z3691,Z3691⟩⟩,⟨⟨Z631,(R Z4950 u60 60),Z631,Z631⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5745 u60 60),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u126 Z2815 126),(R (R (R Z7020 u35 35) u99 99) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z3991 u76 76) u91 91),Z7756,(R (R Z3991 u76 76) u91 91),(R (R Z3991 u76 76) u91 91)⟩⟩,⟨⟨Z859,Z5258,Z859,Z859⟩,⟨Z1902,Z6136,Z1902,Z1902⟩,⟨(R Z3069 u91 91),Z7196,(R Z3069 u91 91),(R Z3069 u91 91)⟩,Z4300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4311 u63 63),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z888 u20 20),(R Z5267 u63 63),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1919,Z6184,Z1919,Z1919⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7205,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4584 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5407 u63 63),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2210 u35 35) u44 44),Z6725,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3454,(R (R (R Z7381 u35 35) u99 99) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4801 u76 76) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5564 u60 60),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2538 121),Z6890,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3710,(R (R Z7571 u35 35) u99 99),Z3710,Z3710⟩⟩,⟨⟨(R Z647 u79 79),(R Z4958 u91 91),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u32 Z1614 32),Z5755,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u120 Z2852 120),(R (R Z7029 u104 104) u116 116),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨(R Z4008 u76 76),(R (R Z7769 u35 35) u99 99),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4383,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R Z5305 u60 60),Z935,Z935⟩,⟨(R Z1972 u104 104),Z6316,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z3258 u128 128),Z7257,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z293,Z4679,Z293,Z293⟩,⟨Z1127,(R (R Z5452 u60 60) u91 91),Z1127,Z1127⟩,⟨Z2310,(R Z6759 u104 104),Z2310,Z2310⟩,⟨Z3517,Z7447,Z3517,Z3517⟩⟩,⟨⟨Z473,(R Z4841 u76 76),Z473,Z473⟩,⟨Z1347,(R Z5662 u63 63),Z1347,Z1347⟩,⟨(R Z2607 u116 116),(R Z6915 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3754,Z7633,Z3754,Z3754⟩⟩,⟨⟨Z681,Z5015,Z681,Z681⟩,⟨Z1717,(R (R Z5788 u60 60) u63 63),Z1717,Z1717⟩,⟨(R u120 Z2908 120),(R (R Z7075 u35 35) u99 99),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z4059,(R Z7803 u104 104),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4478,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1013 84),Z5354,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6470,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3353,(R Z7281 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4730 u60 60) u63 63),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R (R Z5479 u60 60) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2380 126),Z6800,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3570,Z7491,Z3570,Z3570⟩⟩,⟨⟨Z514,(R (R Z4867 u63 63) u76 76),Z514,Z514⟩,⟨(R (R Z1469 u30 30) u61 61),Z5683,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2669,Z6953,Z2669,Z2669⟩,⟨Z3809,(R Z7673 u104 104),Z3809,Z3809⟩⟩,⟨⟨Z704,(R (R Z5056 u60 60) u63 63),Z704,Z704⟩,⟨Z1754,(R Z5855 u60 60),Z1754,Z1754⟩,⟨(R u121 Z2952 121),(R Z7132 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4200⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4531,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,Z5376,Z1054,Z1054⟩,⟨(R u121 Z2128 121),Z6600,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3415,Z7335,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z343 7),(R Z4775 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5508 u60 60) u63 63) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2432 112),Z6857,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3620,Z7530,Z3620,Z3620⟩⟩,⟨⟨(R Z569 u44 44),Z4926,(R Z569 u44 44),(R Z569 u44 44)⟩,⟨(R u126 Z1535 126),(R Z5715 u60 60),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2767,Z6995,Z2767,Z2767⟩,⟨(R Z3895 u76 76),(R Z7736 u104 104),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5221 u63 63) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1859 108),(R Z6024 u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7162,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4331 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,(R Z5275 u60 60),Z899,Z899⟩,⟨Z1923,Z6210,Z1923,Z1923⟩,⟨(R u126 Z3199 126),Z7221,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4614 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z5414 u63 63),Z1105,Z1105⟩,⟨(R u108 Z2225 108),Z6738,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3469,Z7387,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4809 u76 76) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1319,(R Z5579 u60 60),Z1319,Z1319⟩,⟨(R u121 Z2547 121),Z6895,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3716,Z7591,Z3716,Z3716⟩⟩,⟨⟨Z652,Z4969,Z652,Z652⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5762,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u120 Z2856 120),Z7044,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨(R Z4018 u76 76),(R (R Z7776 u35 35) u99 99),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4399,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z947 84),(R Z5315 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1977,Z6362,Z1977,Z1977⟩,⟨Z3317,Z7262,Z3317,Z3317⟩⟩,⟨⟨Z297,(R Z4691 u63 63),Z297,Z297⟩,⟨(R u7 Z1135 7),(R Z5458 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6772 u35 35) u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3524,(R Z7459 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z485,(R (R Z4847 u60 60) u76 76),Z485,Z485⟩,⟨Z1363,Z5667,Z1363,Z1363⟩,⟨(R Z2612 u116 116),(R (R Z6925 u35 35) u99 99),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3775,(R Z7641 u116 116),Z3775,Z3775⟩⟩,⟨⟨Z689,(R Z5020 u63 63),Z689,Z689⟩,⟨Z1729,(R Z5805 u60 60),Z1729,Z1729⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z7085,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,⟨Z4084,(R (R (R Z7818 u35 35) u99 99) u104 104),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4492,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5359,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u57 Z2089 57),(R (R Z6508 u35 35) u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,Z7295,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z329 71),(R Z4739 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5484 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6823,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3579,(R (R Z7505 u35 35) u99 99),Z3579,Z3579⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4877 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1474,(R Z5696 u60 60),Z1474,Z1474⟩,⟨Z2735,Z6973,Z2735,Z2735⟩,⟨Z3833,Z7691,Z3833,Z3833⟩⟩,⟨⟨(R u7 Z716 7),Z5198,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R (R Z5862 u60 60) u63 63),Z1758,Z1758⟩,⟨(R u121 Z2956 121),(R (R Z7138 u35 35) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4222⟩⟩,⟨⟨⟨Z159,(R Z4546 u60 60),Z159,Z159⟩,⟨Z1070,(R Z5381 u63 63),Z1070,Z1070⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z6634 u35 35) u99 99) u104 104),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3427,Z7353,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4782 u60 60) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1254 57),Z5524,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2441,(R (R (R Z6864 u35 35) u99 99) u104 104),Z2441,Z2441⟩,⟨Z3671,(R Z7537 u116 116),Z3671,Z3671⟩⟩,⟨⟨Z602,(R Z4936 u63 63),Z602,Z602⟩,⟨(R u126 Z1546 126),Z5727,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7003,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨(R Z3975 u76 76),Z7742,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩,⟨⟨(R u65 Z843 65),Z5247,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R (R Z6076 u35 35) u99 99),Z1879,Z1879⟩,⟨(R u57 Z3034 57),Z7182,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4350 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R Z5284 u63 63),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1931,(R (R Z6268 u35 35) u99 99),Z1931,Z1931⟩,⟨(R u126 Z3207 126),Z7232,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z268,Z4634,Z268,Z268⟩,⟨Z1116,(R (R Z5429 u60 60) u91 91),Z1116,Z1116⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6743 u104 104),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3488,Z7405,Z3488,Z3488⟩⟩,⟨⟨Z452,(R Z4818 u76 76),Z452,Z452⟩,⟨Z1328,(R (R Z5586 u60 60) u63 63),Z1328,Z1328⟩,⟨Z2556,Z6903,Z2556,Z2556⟩,⟨Z3722,(R Z7603 u116 116),Z3722,Z3722⟩⟩,⟨⟨Z663,Z4993,Z663,Z663⟩,⟨(R u65 Z1692 65),Z5774,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2860 120),(R Z7051 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨(R Z4036 u76 76),(R Z7782 u104 104),(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4414 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z998 84),(R (R Z5325 u60 60) u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1992 7),Z6404,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3325,(R Z7267 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z305 7),(R Z4702 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R Z5464 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2336,Z6783,Z2336,Z2336⟩,⟨Z3534,(R (R (R Z7469 u35 35) u99 99) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R Z489 u76 76),(R Z4853 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1397,Z5672,Z1397,Z1397⟩,⟨(R Z2634 u35 35),Z6937,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3783,(R (R Z7653 u35 35) u99 99),Z3783,Z3783⟩⟩,⟨⟨Z693,(R Z5034 u60 60),Z693,Z693⟩,⟨Z1743,(R Z5813 u63 63),Z1743,Z1743⟩,⟨(R u57 Z2941 57),Z7101,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4114 u60 60),(R (R (R Z7824 u35 35) u99 99) u104 104),(R Z4114 u60 60),(R Z4114 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4506 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,Z5364,Z1025,Z1025⟩,⟨(R u121 Z2112 121),Z6546,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3380,(R (R Z7300 u35 35) u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z335 7),(R Z4746 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1212 120),(R Z5495 u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u126 Z2394 126),Z6842,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3594,Z7513,Z3594,Z3594⟩⟩,⟨⟨Z549,(R (R Z4892 u60 60) u76 76),Z549,Z549⟩,⟨Z1485,(R Z5701 u63 63),Z1485,Z1485⟩,⟨(R (R Z2744 u54 54) u61 61),Z6982,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3840,(R (R Z7705 u35 35) u99 99),Z3840,Z3840⟩⟩,⟨⟨(R u7 Z723 7),(R Z5207 u63 63),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,Z5964,Z1762,Z1762⟩,⟨(R u121 Z2960 121),(R Z7147 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4239⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4559,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1075,(R Z5389 u63 63),Z1075,Z1075⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z6652 u35 35) u99 99),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3439,Z7364,Z3439,Z3439⟩⟩,⟨⟨(R Z386 u104 104),(R Z4789 u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1279 121),(R Z5530 u60 60),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 (R u108 Z2493 108) 112),(R Z6869 u104 104),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3679,(R (R (R Z7550 u35 35) u99 99) u116 116),Z3679,Z3679⟩⟩,⟨⟨Z620,Z4946,Z620,Z620⟩,⟨(R Z1579 u63 63),(R Z5741 u60 60),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7014 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨(R Z3984 u76 76),(R (R (R Z7752 u35 35) u99 99) u116 116),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨(R u65 Z853 65),Z5252,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,Z6112,Z1898,Z1898⟩,⟨(R u121 Z3055 121),Z7193,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4362 u60 60) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,(R Z5291 u63 63),Z909,Z909⟩,⟨Z1959,Z6284,Z1959,Z1959⟩,⟨Z3254,Z7249,Z3254,Z3254⟩⟩,⟨⟨Z286,(R Z4644 u60 60),Z286,Z286⟩,⟨Z1123,(R Z5445 u91 91),Z1123,Z1123⟩,⟨(R u108 Z2282 108),Z6755,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3501,Z7428,Z3501,Z3501⟩⟩,⟨⟨Z459,(R (R Z4825 u63 63) u76 76),Z459,Z459⟩,⟨Z1338,Z5657,Z1338,Z1338⟩,⟨(R (R Z2582 u54 54) u58 58),Z6909,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3737,(R (R (R Z7616 u35 35) u99 99) u116 116),Z3737,Z3737⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5008,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z5781 u60 60),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2865,Z7068,Z2865,Z2865⟩,⟨(R (R Z4044 u60 60) u76 76),(R (R Z7789 u104 104) u116 116),(R (R Z4044 u60 60) u76 76),(R (R Z4044 u60 60) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4470,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1004 84),(R Z5338 u60 60),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2023 71),Z6448,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3339,(R (R Z7275 u35 35) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z317 7),(R Z4714 u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R (R Z5471 u60 60) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2345,(R Z6788 u104 104),Z2345,Z2345⟩,⟨Z3564,Z7476,Z3564,Z3564⟩⟩,⟨⟨Z493,(R Z4862 u76 76),Z493,Z493⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R Z5678 u60 60),(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R Z2661 u116 116),Z6949,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3801,(R (R Z7667 u35 35) u99 99),Z3801,Z3801⟩⟩,⟨⟨Z700,Z5047,Z700,Z700⟩,⟨Z1750,(R Z5830 u60 60),Z1750,Z1750⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7128,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4191,(R (R Z7846 u104 104) u116 116),Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4514,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R Z5371 u60 60),Z1047,Z1047⟩,⟨(R u121 Z2121 121),(R (R Z6576 u35 35) u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3386,Z7314,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4769 u76 76) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1224 120),(R (R Z5501 u60 60) u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6850,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3610,Z7523,Z3610,Z3610⟩⟩,⟨⟨Z557,(R (R Z4899 u60 60) u76 76),Z557,Z557⟩,⟨Z1497,Z5708,Z1497,Z1497⟩,⟨Z2758,(R Z6990 u116 116),Z2758,Z2758⟩,⟨Z3866,(R (R Z7725 u104 104) u116 116),Z3866,Z3866⟩⟩,⟨⟨(R Z780 u48 48),(R Z5214 u91 91),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1830,(R (R Z6002 u35 35) u99 99),Z1830,Z1830⟩,⟨(R u121 Z2964 121),(R (R (R Z7156 u35 35) u99 99) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4251 u63 63)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4574,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1082,(R Z5395 u60 60),Z1082,Z1082⟩,⟨(R u108 Z2177 108),Z6715,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3446,(R Z7372 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z398 1),(R Z4794 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,(R Z5549 u60 60),Z1302,Z1302⟩,⟨(R u57 Z2512 57),(R Z6875 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3694,Z7556,Z3694,Z3694⟩⟩,⟨⟨Z632,(R Z4951 u63 63),Z632,Z632⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5748 u60 60),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u126 Z2816 126),(R Z7022 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3995 u76 76),(R Z7757 u116 116),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩,⟨⟨Z864,Z5259,Z864,Z864⟩,⟨Z1903,(R (R Z6144 u35 35) u99 99),Z1903,Z1903⟩,⟨(R u108 Z3107 108),(R Z7197 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4306 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4322 u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),Z5268,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1920,Z6196,Z1920,Z1920⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7209,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4587 u63 63),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5408,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2212 u44 44),(R Z6726 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3455,(R Z7383 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4805 u76 76) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5565 u63 63),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2541 121),Z6892,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3712,Z7572,Z3712,Z3712⟩⟩,⟨⟨(R Z649 u79 79),(R Z4962 u91 91),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5757,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u120 Z2853 120),(R Z7034 u116 116),(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨(R Z4010 u76 76),Z7770,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4384,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),(R Z5308 u60 60),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1973 u104 104),Z6326,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z3259 u128 128),(R (R Z7258 u35 35) u99 99),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z294,(R Z4686 u60 60),Z294,Z294⟩,⟨Z1128,(R (R Z5453 u63 63) u91 91),Z1128,Z1128⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6762 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3519,Z7453,Z3519,Z3519⟩⟩,⟨⟨Z476,(R Z4843 u76 76),Z476,Z476⟩,⟨Z1349,Z5663,Z1349,Z1349⟩,⟨(R Z2608 u116 116),Z6920,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3756,Z7634,Z3756,Z3756⟩⟩,⟨⟨Z683,Z5016,Z683,Z683⟩,⟨Z1723,Z5790,Z1723,Z1723⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z7076,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,⟨Z4060,(R Z7806 u116 116),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4480,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),Z5355,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6472,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3355,Z7282,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4731 u60 60) u63 63),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R (R Z5480 u63 63) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2382 126),(R (R Z6811 u35 35) u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3572,Z7495,Z3572,Z3572⟩⟩,⟨⟨Z515,(R Z4868 u76 76),Z515,Z515⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5685 u60 60),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2688 u20 20) u56 56) u60 60),(R Z6957 u116 116),(R (R (R Z2688 u20 20) u56 56) u60 60),(R (R (R Z2688 u20 20) u56 56) u60 60)⟩,⟨Z3823,(R Z7676 u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z707 7),(R Z5193 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1755,(R Z5856 u63 63),Z1755,Z1755⟩,⟨(R u121 Z2953 121),Z7134,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4211⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4532,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1058,Z5377,Z1058,Z1058⟩,⟨Z2131,(R (R Z6602 u35 35) u99 99),Z2131,Z2131⟩,⟨Z3422,(R (R Z7336 u35 35) u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z344 7),(R Z4776 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1244 57),Z5521,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 Z2433 112),(R Z6858 u104 104),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3621,Z7531,Z3621,Z3621⟩⟩,⟨⟨(R Z571 u44 44),Z4927,(R Z571 u44 44),(R Z571 u44 44)⟩,⟨(R u126 Z1536 126),(R Z5716 u63 63),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2769,(R Z6996 u104 104),Z2769,Z2769⟩,⟨Z3955,Z7738,Z3955,Z3955⟩⟩,⟨⟨(R u1 Z817 1),Z5223,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6054,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z3018,(R (R Z7165 u104 104) u116 116),Z3018,Z3018⟩,Z4271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4339 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),(R Z5276 u63 63),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1924,Z6224,Z1924,Z1924⟩,⟨(R u126 Z3204 126),(R Z7225 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4615 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R (R Z5417 u60 60) u63 63),Z1108,Z1108⟩,⟨(R Z2241 u99 99),Z6739,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3470,(R (R Z7390 u104 104) u116 116),Z3470,Z3470⟩⟩,⟨⟨Z436,(R (R (R Z4811 u60 60) u76 76) u91 91),Z436,Z436⟩,⟨Z1320,(R Z5580 u63 63),Z1320,Z1320⟩,⟨(R u121 Z2548 121),(R Z6896 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3718,(R Z7595 u116 116),Z3718,Z3718⟩⟩,⟨⟨Z653,(R Z4977 u60 60),Z653,Z653⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5764,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u120 Z2857 120),(R (R Z7046 u35 35) u99 99),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z4027 u76 76),(R (R (R Z7777 u35 35) u99 99) u104 104),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4400,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z950 84),(R Z5317 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1981 7),Z6368,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3318,(R Z7263 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z298,Z4694,Z298,Z298⟩,⟨(R u7 Z1137 7),(R Z5460 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2321 u61 61),Z6773,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3527,Z7462,Z3527,Z3527⟩⟩,⟨⟨Z486,(R (R Z4848 u63 63) u76 76),Z486,Z486⟩,⟨Z1364,Z5668,Z1364,Z1364⟩,⟨Z2613,Z6926,Z2613,Z2613⟩,⟨Z3778,(R (R Z7645 u35 35) u99 99),Z3778,Z3778⟩⟩,⟨⟨Z690,Z5021,Z690,Z690⟩,⟨Z1739,(R Z5806 u63 63),Z1739,Z1739⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z7087,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,⟨Z4091,(R (R Z7820 u35 35) u99 99),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4498,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5361 u60 60),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u57 Z2091 57),Z6512,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3375,Z7296,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z332 71),(R Z4740 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R (R Z5486 u60 60) u91 91),Z1182,Z1182⟩,⟨(R u126 (R u112 Z2390 112) 126),(R (R Z6832 u35 35) u99 99),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3589,Z7506,Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z4879 u76 76),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨Z1475,(R Z5697 u63 63),Z1475,Z1475⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6975 u35 35) u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3835,(R (R Z7698 u35 35) u99 99),Z3835,Z3835⟩⟩,⟨⟨(R u7 Z719 7),Z5200,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1759,(R Z5864 u60 60),Z1759,Z1759⟩,⟨(R u121 Z2957 121),Z7139,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4224⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4547 u60 60),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1072,Z5382,Z1072,Z1072⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z6636 u35 35) u99 99) u104 104),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3428,Z7356,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4783 u63 63) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1268 121),Z5526,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2453 u79 79),(R (R Z6866 u35 35) u99 99),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3674,(R (R Z7539 u35 35) u99 99),Z3674,Z3674⟩⟩,⟨⟨Z606,Z4940,Z606,Z606⟩,⟨(R Z1547 u96 96),(R Z5730 u60 60),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2803 126),(R Z7007 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z3976 u76 76),(R Z7743 u104 104),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R u65 Z847 65),Z5248,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,Z6078,Z1885,Z1885⟩,⟨(R u121 Z3045 121),Z7185,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4352 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),Z5287,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1937,Z6270,Z1937,Z1937⟩,⟨(R u126 Z3208 126),(R Z7236 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z269,Z4636,Z269,Z269⟩,⟨Z1118,(R (R Z5430 u63 63) u91 91),Z1118,Z1118⟩,⟨(R u108 Z2276 108),(R Z6746 u116 116),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3491,(R (R Z7416 u35 35) u99 99),Z3491,Z3491⟩⟩,⟨⟨Z453,(R Z4820 u76 76),Z453,Z453⟩,⟨Z1331,Z5653,Z1331,Z1331⟩,⟨Z2560,Z6905,Z2560,Z2560⟩,⟨Z3724,(R (R Z7605 u35 35) u99 99),Z3724,Z3724⟩⟩,⟨⟨(R Z673 u30 30),Z4996,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1694 65),Z5775,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2862,Z7059,Z2862,Z2862⟩,⟨(R (R Z4041 u60 60) u76 76),Z7784,(R (R Z4041 u60 60) u76 76),(R (R Z4041 u60 60) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4415 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z999 84),(R (R Z5326 u63 63) u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1993 7),Z6412,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3326,(R Z7270 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z308 7),(R Z4703 u60 60),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),(R Z5465 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2339,Z6784,Z2339,Z2339⟩,⟨Z3545,(R (R Z7471 u35 35) u99 99),Z3545,Z3545⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4857 u60 60) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u32 Z1400 32),Z5674,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2652,Z6938,Z2652,Z2652⟩,⟨Z3789,Z7654,Z3789,Z3789⟩⟩,⟨⟨Z695,Z5043,Z695,Z695⟩,⟨Z1744,(R (R Z5816 u60 60) u63 63),Z1744,Z1744⟩,⟨(R u57 Z2945 57),Z7112,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4115 u60 60),(R (R (R (R Z7825 u35 35) u99 99) u104 104) u116 116),(R Z4115 u60 60),(R Z4115 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4507 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,Z5365,Z1032,Z1032⟩,⟨(R u121 Z2115 121),Z6548,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3382,Z7301,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z336 7),(R Z4747 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5497 u60 60) u91 91),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2401,(R Z6843 u104 104),Z2401,Z2401⟩,⟨Z3595,(R (R Z7515 u35 35) u99 99),Z3595,Z3595⟩⟩,⟨⟨Z551,(R (R Z4893 u63 63) u76 76),Z551,Z551⟩,⟨Z1487,(R Z5703 u60 60),Z1487,Z1487⟩,⟨Z2749,Z6983,Z2749,Z2749⟩,⟨Z3841,(R (R Z7712 u35 35) u99 99),Z3841,Z3841⟩⟩,⟨⟨(R u7 Z725 7),(R Z5210 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,Z5980,Z1763,Z1763⟩,⟨(R u121 Z2961 121),(R Z7150 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4246 u60 60)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4566,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1076,Z5391,Z1076,Z1076⟩,⟨(R u108 Z2164 108),(R Z6654 u104 104),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3441,Z7367,Z3441,Z3441⟩⟩,⟨⟨Z387,(R Z4790 u76 76),Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z5531 u63 63),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),Z6871,(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,⟨Z3689,(R Z7552 u104 104),Z3689,Z3689⟩⟩,⟨⟨Z621,Z4947,Z621,Z621⟩,⟨Z1594,(R Z5742 u63 63),Z1594,Z1594⟩,⟨(R u126 (R u120 Z2812 120) 126),(R (R Z7016 u35 35) u99 99),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨(R Z3988 u76 76),(R (R Z7753 u35 35) u99 99),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5256 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,Z6114,Z1899,Z1899⟩,⟨(R u121 Z3056 121),Z7194,(R u121 Z3056 121),(R u121 Z3056 121)⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4364 u60 60) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z910,Z5298,Z910,Z910⟩,⟨Z1960,Z6296,Z1960,Z1960⟩,⟨Z3255,Z7251,Z3255,Z3255⟩⟩,⟨⟨Z288,(R Z4646 u63 63),Z288,Z288⟩,⟨Z1124,(R Z5446 u91 91),Z1124,Z1124⟩,⟨(R u112 (R u108 Z2285 108) 112),Z6756,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3503,Z7438,Z3503,Z3503⟩⟩,⟨⟨Z461,(R Z4838 u76 76),Z461,Z461⟩,⟨Z1339,Z5658,Z1339,Z1339⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6910 u35 35) u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3738,(R Z7618 u104 104),Z3738,Z3738⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5010 u60 60),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1706 u99 99),(R Z5782 u63 63),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2868,Z7071,Z2868,Z2868⟩,⟨(R (R Z4045 u63 63) u76 76),(R (R Z7797 u35 35) u99 99),(R (R Z4045 u63 63) u76 76),(R (R Z4045 u63 63) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4472,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1007 84),(R Z5339 u63 63),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6456,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z3341,(R (R (R Z7276 u35 35) u99 99) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z318 71),(R Z4715 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R (R Z5472 u63 63) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2346,(R Z6791 u116 116),Z2346,Z2346⟩,⟨Z3566,Z7478,Z3566,Z3566⟩⟩,⟨⟨Z497,(R Z4863 u76 76),Z497,Z497⟩,⟨Z1447,(R Z5679 u63 63),Z1447,Z1447⟩,⟨(R (R Z2662 u99 99) u116 116),Z6950,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3805,(R (R (R Z7668 u35 35) u99 99) u104 104),Z3805,Z3805⟩⟩,⟨⟨Z701,(R Z5049 u60 60),Z701,Z701⟩,⟨Z1751,(R Z5833 u60 60),Z1751,Z1751⟩,⟨(R u121 Z2949 121),Z7129,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4520,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R Z5372 u63 63),Z1049,Z1049⟩,⟨(R u121 Z2123 121),Z6578,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3388,(R (R Z7325 u35 35) u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z340 7),(R Z4772 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5502 u63 63) u91 91),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u112 Z2428 112),(R Z6851 u104 104),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3613,(R (R Z7524 u35 35) u99 99),Z3613,Z3613⟩⟩,⟨⟨Z558,(R (R Z4900 u63 63) u76 76),Z558,Z558⟩,⟨Z1498,Z5709,Z1498,Z1498⟩,⟨Z2761,Z6992,Z2761,Z2761⟩,⟨Z3868,Z7733,Z3868,Z3868⟩⟩,⟨⟨(R u112 Z799 112),(R Z5216 u91 91),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1831,(R (R Z6004 u35 35) u99 99),Z1831,Z1831⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7158 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨Z194,Z4575,Z194,Z194⟩,⟨Z1088,(R Z5396 u63 63),Z1088,Z1088⟩,⟨Z2180,Z6716,Z2180,Z2180⟩,⟨Z3447,(R Z7375 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z415 65),(R Z4795 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5550 u63 63),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2518 57),(R Z6881 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3696,(R (R Z7559 u104 104) u116 116),Z3696,Z3696⟩⟩,⟨⟨Z635,(R Z4954 u91 91),Z635,Z635⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5749 u63 63),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u126 Z2818 126),Z7024,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4002 u76 76),(R (R Z7761 u104 104) u116 116),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨Z882,Z5262,Z882,Z882⟩,⟨Z1905,Z6146,Z1905,Z1905⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7200 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4307 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4324 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),Z5269,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1921,Z6200,Z1921,Z1921⟩,⟨(R u126 Z3197 126),(R Z7213 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4603,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R Z5410 u60 60),Z1103,Z1103⟩,⟨(R (R Z2213 u35 35) u44 44),Z6731,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3456,Z7385,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4807 u76 76) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,(R Z5575 u60 60),Z1316,Z1316⟩,⟨(R u121 Z2542 121),Z6893,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3713,Z7582,Z3713,Z3713⟩⟩,⟨⟨Z650,(R (R Z4964 u60 60) u91 91),Z650,Z650⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5759 u60 60),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u120 Z2854 120),Z7038,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨(R Z4011 u76 76),(R Z7771 u104 104),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4391,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),(R Z5309 u63 63),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1974 u104 104),Z6328,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z3260 u128 128),Z7259,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z295,(R Z4687 u60 60),Z295,Z295⟩,⟨Z1129,(R Z5454 u91 91),Z1129,Z1129⟩,⟨(R (R Z2318 u46 46) u61 61),Z6764,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3521,Z7455,Z3521,Z3521⟩⟩,⟨⟨Z483,(R Z4844 u76 76),Z483,Z483⟩,⟨Z1351,Z5664,Z1351,Z1351⟩,⟨(R Z2610 u116 116),Z6922,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3757,(R (R Z7636 u35 35) u99 99),Z3757,Z3757⟩⟩,⟨⟨Z684,Z5017,Z684,Z684⟩,⟨Z1724,(R Z5794 u60 60),Z1724,Z1724⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7077 u104 104),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R Z4063 u91 91),(R Z7809 u104 104),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4490,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5357,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2083,Z6484,Z2083,Z2083⟩,⟨Z3357,(R (R Z7285 u104 104) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4732 u60 60) u63 63),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R Z5482 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2384 126),Z6812,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3574,Z7502,Z3574,Z3574⟩⟩,⟨⟨Z519,(R Z4872 u76 76),Z519,Z519⟩,⟨(R (R Z1471 u30 30) u61 61),Z5693,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2692 u20 20) u56 56) u60 60),Z6965,(R (R (R Z2692 u20 20) u56 56) u60 60),(R (R (R Z2692 u20 20) u56 56) u60 60)⟩,⟨Z3825,Z7688,Z3825,Z3825⟩⟩,⟨⟨(R u7 Z710 7),Z5196,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1756,(R Z5858 u60 60),Z1756,Z1756⟩,⟨(R u121 Z2954 121),(R Z7135 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4215⟩⟩,⟨⟨⟨Z141,Z4534,Z141,Z141⟩,⟨Z1060,Z5378,Z1060,Z1060⟩,⟨Z2136,(R (R Z6604 u35 35) u99 99),Z2136,Z2136⟩,⟨Z3424,Z7337,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z361 71),(R Z4779 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),Z5522,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u112 Z2435 112),Z6860,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3627,(R (R Z7532 u35 35) u99 99),Z3627,Z3627⟩⟩,⟨⟨(R Z572 u44 44),Z4933,(R Z572 u44 44),(R Z572 u44 44)⟩,⟨(R u126 Z1544 126),(R Z5723 u60 60),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2770,(R Z6999 u116 116),Z2770,Z2770⟩,⟨(R Z3967 u60 60),(R Z7739 u116 116),(R Z3967 u60 60),(R Z3967 u60 60)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5233 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6056,Z1871,Z1871⟩,⟨(R u57 Z3032 57),Z7179,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4346 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),Z5277,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1925,Z6248,Z1925,Z1925⟩,⟨(R u126 Z3205 126),Z7227,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z247,(R Z4616 u60 60),Z247,Z247⟩,⟨Z1110,(R Z5419 u91 91),Z1110,Z1110⟩,⟨(R u112 (R u108 Z2269 108) 112),(R (R Z6741 u35 35) u99 99),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3471,Z7401,Z3471,Z3471⟩⟩,⟨⟨Z440,(R (R (R Z4812 u63 63) u76 76) u91 91),Z440,Z440⟩,⟨Z1322,(R Z5582 u60 60),Z1322,Z1322⟩,⟨(R u121 Z2550 121),Z6901,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3719,(R (R Z7598 u35 35) u99 99),Z3719,Z3719⟩⟩,⟨⟨Z654,Z4991,Z654,Z654⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z5766 u60 60),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R u120 Z2858 120),Z7047,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z4030 u76 76),(R (R Z7779 u35 35) u99 99),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨Z35,Z4403,Z35,Z35⟩,⟨(R Z969 u91 91),(R Z5319 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1986 7),Z6370,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3319,(R (R Z7265 u35 35) u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z302 7),Z4695,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),(R (R Z5462 u60 60) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2330,(R Z6774 u104 104),Z2330,Z2330⟩,⟨Z3531,(R Z7463 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R Z487 u76 76),(R Z4849 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1394,(R Z5670 u60 60),Z1394,Z1394⟩,⟨Z2617,Z6935,Z2617,Z2617⟩,⟨Z3780,Z7646,Z3780,Z3780⟩⟩,⟨⟨Z691,(R Z5027 u60 60),Z691,Z691⟩,⟨Z1740,(R Z5809 u60 60),Z1740,Z1740⟩,⟨(R u57 Z2939 57),(R (R Z7088 u35 35) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4099,(R (R (R Z7821 u35 35) u99 99) u116 116),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4499,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5362 u63 63),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u57 Z2095 57),Z6536,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3376,Z7297,Z3376,Z3376⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4743 u76 76),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5487 u63 63) u91 91),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u126 Z2391 126),Z6839,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3591,(R Z7510 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z547,(R (R Z4881 u60 60) u76 76),Z547,Z547⟩,⟨Z1476,Z5698,Z1476,Z1476⟩,⟨(R (R Z2741 u54 54) u61 61),Z6976,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3837,Z7699,Z3837,Z3837⟩⟩,⟨⟨(R u7 Z720 7),Z5204,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1760,(R (R Z5868 u60 60) u63 63),Z1760,Z1760⟩,⟨(R u121 Z2958 121),(R (R Z7145 u35 35) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4235⟩⟩,⟨⟨⟨Z163,(R Z4548 u60 60),Z163,Z163⟩,⟨Z1073,Z5386,Z1073,Z1073⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z6644 u35 35) u99 99),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3433,(R Z7360 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z366 71),(R Z4787 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),Z5527,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 (R u108 Z2481 108) 112),(R (R (R Z6867 u35 35) u99 99) u116 116),(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,⟨Z3675,(R (R Z7546 u35 35) u99 99),Z3675,Z3675⟩⟩,⟨⟨Z609,Z4942,Z609,Z609⟩,⟨Z1553,(R Z5731 u63 63),Z1553,Z1553⟩,⟨(R u126 Z2806 126),(R (R Z7009 u35 35) u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R Z3982 u76 76),(R (R Z7748 u35 35) u99 99),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩,⟨⟨(R u65 Z849 65),Z5249,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,Z6080,Z1888,Z1888⟩,⟨(R u121 Z3046 121),(R Z7186 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4354 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),Z5288,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6272,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z3209 126),Z7242,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z270,(R Z4642 u60 60),Z270,Z270⟩,⟨Z1119,(R Z5443 u91 91),Z1119,Z1119⟩,⟨(R u112 (R u108 Z2279 108) 112),Z6749,(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3498,Z7417,Z3498,Z3498⟩⟩,⟨⟨Z455,(R Z4822 u76 76),Z455,Z455⟩,⟨Z1336,Z5654,Z1336,Z1336⟩,⟨Z2576,Z6906,Z2576,Z2576⟩,⟨Z3733,(R (R Z7612 u35 35) u99 99),Z3733,Z3733⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5000 u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z5777 u60 60),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2863,(R (R Z7061 u35 35) u99 99),Z2863,Z2863⟩,⟨(R (R Z4042 u60 60) u76 76),(R Z7785 u116 116),(R (R Z4042 u60 60) u76 76),(R (R Z4042 u60 60) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4416 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1001 84),Z5328,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2018 71),Z6416,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3331,(R (R Z7272 u35 35) u99 99),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z309 7),(R Z4704 u60 60),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R Z5467 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2342,(R (R Z6786 u35 35) u99 99),Z2342,Z2342⟩,⟨Z3546,(R (R (R Z7472 u35 35) u99 99) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z491,(R (R Z4858 u63 63) u76 76),Z491,Z491⟩,⟨(R u32 Z1406 32),Z5675,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2657,(R (R Z6939 u35 35) u99 99),Z2657,Z2657⟩,⟨Z3795,(R Z7658 u116 116),Z3795,Z3795⟩⟩,⟨⟨Z696,(R Z5045 u60 60),Z696,Z696⟩,⟨Z1746,(R Z5826 u60 60),Z1746,Z1746⟩,⟨(R u57 Z2946 57),Z7118,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4116 u60 60),(R (R (R Z7830 u35 35) u99 99) u116 116),(R Z4116 u60 60),(R Z4116 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4508 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,Z5367,Z1044,Z1044⟩,⟨(R u121 Z2117 121),(R Z6552 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,Z7308,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4749 u60 60) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),(R (R Z5498 u63 63) u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2412,Z6848,Z2412,Z2412⟩,⟨Z3596,(R Z7520 u116 116),Z3596,Z3596⟩⟩,⟨⟨Z552,(R (R Z4896 u60 60) u76 76),Z552,Z552⟩,⟨Z1495,(R Z5704 u63 63),Z1495,Z1495⟩,⟨Z2755,(R (R Z6985 u35 35) u99 99),Z2755,Z2755⟩,⟨Z3854,(R (R (R Z7713 u35 35) u99 99) u104 104),Z3854,Z3854⟩⟩,⟨⟨Z758,(R Z5211 u91 91),Z758,Z758⟩,⟨Z1764,Z5992,Z1764,Z1764⟩,⟨(R u121 Z2962 121),(R (R Z7152 u35 35) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4247 u60 60)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4567,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1077,Z5392,Z1077,Z1077⟩,⟨(R u108 Z2166 108),(R Z6656 u104 104),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3443,(R (R Z7370 u35 35) u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z389 1),(R Z4791 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u91 91),(R Z5540 u60 60),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2507,(R Z6872 u116 116),Z2507,Z2507⟩,⟨Z3690,Z7554,Z3690,Z3690⟩⟩,⟨⟨Z625,Z4948,Z625,Z625⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5743,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R (R Z7017 u35 35) u99 99) u104 104),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R (R Z3990 u76 76) u91 91),(R Z7754 u104 104),(R (R Z3990 u76 76) u91 91),(R (R Z3990 u76 76) u91 91)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5257 u63 63),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1900,Z6130,Z1900,Z1900⟩,⟨(R u121 Z3058 121),(R (R Z7195 u35 35) u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4368 u63 63) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,(R Z5301 u60 60),Z915,Z915⟩,⟨Z1969,Z6300,Z1969,Z1969⟩,⟨Z3256,(R Z7252 u104 104),Z3256,Z3256⟩⟩,⟨⟨Z289,Z4675,Z289,Z289⟩,⟨Z1125,(R Z5448 u91 91),Z1125,Z1125⟩,⟨(R u108 (R Z2292 u76 76) 108),(R (R Z6757 u35 35) u99 99),(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3505,Z7444,Z3505,Z3505⟩⟩,⟨⟨Z462,(R Z4839 u76 76),Z462,Z462⟩,⟨Z1340,Z5659,Z1340,Z1340⟩,⟨(R (R Z2586 u54 54) u58 58),Z6911,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3739,Z7620,Z3739,Z3739⟩⟩,⟨⟨Z679,(R Z5011 u63 63),Z679,Z679⟩,⟨Z1712,(R Z5784 u60 60),Z1712,Z1712⟩,⟨Z2869,Z7072,Z2869,Z2869⟩,⟨Z4055,(R (R (R Z7798 u35 35) u99 99) u104 104),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4474,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1008 84),Z5352,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2052 u48 48),Z6460,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3351,(R Z7278 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z319 71),(R Z4716 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R Z5473 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2347,Z6796,Z2347,Z2347⟩,⟨Z3568,(R Z7480 u104 104),Z3568,Z3568⟩⟩,⟨⟨Z500,(R Z4864 u76 76),Z500,Z500⟩,⟨Z1461,Z5681,Z1461,Z1461⟩,⟨(R (R Z2663 u99 99) u116 116),Z6951,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3806,(R (R (R Z7671 u35 35) u99 99) u116 116),Z3806,Z3806⟩⟩,⟨⟨Z702,(R Z5052 u60 60),Z702,Z702⟩,⟨Z1752,(R Z5834 u63 63),Z1752,Z1752⟩,⟨(R u121 Z2950 121),(R (R Z7130 u35 35) u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4524,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,Z5373,Z1051,Z1051⟩,⟨(R u121 Z2125 121),Z6580,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3412,Z7326,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z341 7),(R Z4773 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R (R Z5504 u60 60) u91 91),Z1235,Z1235⟩,⟨(R u112 Z2429 112),(R Z6854 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3615,Z7525,Z3615,Z3615⟩⟩,⟨⟨Z560,(R (R (R Z4903 u60 60) u63 63) u76 76),Z560,Z560⟩,⟨Z1499,Z5712,Z1499,Z1499⟩,⟨Z2764,Z6993,Z2764,Z2764⟩,⟨Z3875,(R (R Z7734 u35 35) u99 99),Z3875,Z3875⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z5218 u91 91),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1834,Z6006,Z1834,Z1834⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7160,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4266⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4582 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5404,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2187,Z6723,Z2187,Z2187⟩,⟨Z3449,(R (R Z7377 u35 35) u99 99),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4797 u60 60) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5557 u60 60),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2521 57),Z6887,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3707,(R Z7564 u116 116),Z3707,Z3707⟩⟩,⟨⟨Z644,(R Z4955 u91 91),Z644,Z644⟩,⟨(R u32 Z1611 32),(R (R Z5752 u60 60) u63 63),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2825,(R Z7025 u116 116),Z2825,Z2825⟩,⟨(R Z4004 u76 76),(R Z7766 u116 116),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨(R Z885 u20 20),Z5263,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1911,(R Z6152 u104 104),Z1911,Z1911⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7203,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4308 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29905 ok29905)
