import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s30978 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126452897726488) (lf 8191102054232423186464) (lf 90117)) (node (lf 12013838499) (lf 1008900880973791256) (lf 12013838499) (lf 12013838499)) (node (lf 118210990497987) (lf 8486367063997741006900) (lf 118210990497987) (lf 118210990497987)) (node (lf 1974509) (lf 9150611998930776129622) (lf 1974509) (lf 1974509))) (node (node (lf 352267) (lf 963869285364187188) (lf 936857586492899398) (lf 352267)) (node (lf 11745468587) (lf 1008926169741606936) (lf 11745468587) (lf 11745468587)) (node (lf 16040714443) (lf 8265042165009354391606) (lf 16040714443) (lf 16040714443)) (node (lf 1117028512710705334) (lf 747672310840082440) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14161191059) (lf 8456192011) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607889) (lf 9150449837458353291292) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287348809) (lf 8456339514) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244321) (lf 91268860657676) (lf 3244321) (lf 3244321))) (node (node (lf 88521223397525) (lf 1035945571099918422) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362559543) (lf 1080958476085575724) (lf 4362559543) (lf 4362559543)) (node (lf 141302345375905) (lf 1035933475868033088) (lf 141302345375905) (lf 141302345375905)) (node (lf 3457381) (lf 122055723565076) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1138823) (lf 963856091224653852) (lf 114359947362336) (lf 1138823)) (node (lf 99517413499043) (lf 100059450884120) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852103) (lf 1080962874132234292) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192058031) (lf 1026943868799320160) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 774704907479523466) (lf 98965107228724) (lf 999906875724726340) (lf 774704907479523466)) (node (lf 103915728511141) (lf 774704902915325980) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085524113) (lf 8486466144289054965814) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523735135) (lf 12349145096) (lf 8523735135) (lf 8523735135))) (node (node (lf 12147990677) (lf 1035933474257108999) (lf 12147990677) (lf 12147990677)) (node (lf 169328347856932) (lf 8412679153700431380508) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245001371) (lf 123153758814266) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522861) (lf 909804096448970764) (lf 3522861) (lf 3522861))) (node (node (lf 2214846491) (lf 119855223881739) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 900814491930394668) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007363) (lf 8855401035659521736776) (lf 15504007363) (lf 15504007363)) (node (lf 3359091) (lf 8191120063133374562326) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630618117) (lf 819749693805658123) (lf 108862657576996) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 126450682773528) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 110514207752328) (lf 9150593965840568942644) (lf 110514207752328) (lf 110514207752328)) (node (lf 1153054011731837104) (lf 5534689829625983565832) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1433759) (lf 1035927978913873974) (lf 14898937944) (lf 1433759)) (node (lf 3154468903) (lf 8412526031313100505116) (lf 3154468903) (lf 3154468903)) (node (lf 1728659) (lf 1026920779055136822) (lf 1728659) (lf 1728659)) (node (lf 3482023) (lf 122054918258696) (lf 3482023) (lf 3482023))) (node (node (lf 18143619768341) (lf 1008916276754251848) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405351) (lf 9150620974244193681436) (lf 3691405351) (lf 3691405351)) (node (lf 69825498701911) (lf 8486403099391829803072) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277119) (lf 6051225691885624573972) (lf 3277119) (lf 3277119))) (node (node (lf 1318945) (lf 1117018059967332363) (lf 1318945) (lf 1318945)) (node (lf 5570601027) (lf 1008900882987483180) (lf 5570601027) (lf 5570601027)) (node (lf 61029808136231) (lf 1117002667207360584) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441023) (lf 1071939182068957206) (lf 3441023) (lf 3441023)))) (node (node (node (lf 319495) (lf 1116987274916986924) (lf 909828291207708714) (lf 319495)) (node (lf 12416508041) (lf 1035937872303685656) (lf 12416508041) (lf 12416508041)) (node (lf 1695823) (lf 1026920777309962294) (lf 1695823) (lf 1695823)) (node (lf 135255098540210) (lf 675614716802023432) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 11879456909) (lf 117656804573242) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446929) (lf 85767007715356) (lf 62126769446929) (lf 62126769446929)) (node (lf 47834326425623) (lf 109956263641146) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260687) (lf 7305604284502109274124) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 125351037075467) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526455) (lf 7379517379178834346028) (lf 12953526455) (lf 12953526455)) (node (lf 1008928926708908190) (lf 9150548936441364922432) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457353) (lf 7305676346494193844244) (lf 3457353) (lf 3457353))) (node (node (lf 123708011454621) (lf 85765799510040) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490495683) (lf 864790088797077556) (lf 13490495683) (lf 13490495683)) (node (lf 1108016365720617126) (lf 1117018059967332428) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 9328607256) (lf 765696604954247194) (lf 9328607256) (lf 9328607256))))) (node (node (node (node (lf 155659) (lf 9060728856) (lf 7674638256163890004000) (lf 155659)) (node (lf 15235080355) (lf 94566456066072) (lf 15235080355) (lf 15235080355)) (node (lf 127008023060679) (lf 900818886621462580) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177901) (lf 1080981566769725526) (lf 16175177901) (lf 16175177901))) (node (node (lf 1400971) (lf 1008905281637974068) (lf 13557497930) (lf 1400971)) (node (lf 1417261) (lf 1080987063388209176) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 900819989488533558) (lf 1712209) (lf 1712209)) (node (lf 206716307161176) (lf 828755799051681800) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013756563) (lf 105562176585792) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 8043681221830785957916) (lf 3959857203) (lf 3959857203)) (node (lf 48934106505241) (lf 1117010363385823290) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211559) (lf 8191120057635816423436) (lf 3211559) (lf 3211559))) (node (node (lf 103914386186389) (lf 117656804900950) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523358263) (lf 864785691555921964) (lf 8523358263) (lf 8523358263)) (node (lf 1153045214564843680) (lf 963880277192048712) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3424615) (lf 6051252714582900473878) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1204363) (lf 1008892084880637963) (lf 1071944679627096096) (lf 1204363)) (node (lf 11611185285) (lf 963870381587218456) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 8265105214304626065460) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974385) (lf 1080987064327864416) (lf 1974385) (lf 1974385))) (node (node (lf 81605370723245044590002182) (lf 100064886734902) (lf 114362497499206) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 8486276978811053899804) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322158224) (lf 8412697182392592056374) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249018049) (lf 107761266884616) (lf 17249018049) (lf 17249018049))) (node (node (lf 47830433718291) (lf 1080969471201902603) (lf 47830433718291) (lf 47830433718291)) (node (lf 101716973740181) (lf 8486484144393913319452) (lf 101716973740181) (lf 101716973740181)) (node (lf 122060489179290) (lf 125352782102586) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309873) (lf 9395961868) (lf 3309873) (lf 3309873))) (node (node (lf 2080595991) (lf 1035951068658057312) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 1035922479140929580) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 8412697192288196706376) (lf 1876069) (lf 1876069)) (node (lf 3408249) (lf 936849887629803542) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074084997) (lf 94567328596012) (lf 891813892429758502) (lf 11074084997)) (node (lf 15503515811) (lf 900825483422728216) (lf 15503515811) (lf 15503515811)) (node (lf 50033081294923) (lf 1026919679543509044) (lf 50033081294923) (lf 50033081294923)) (node (lf 1153054011597390000) (lf 7305577260705321746440) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1140957193) (lf 1116992772206690358) (lf 1140957193) (lf 1140957193)) (node (lf 909359) (lf 810733703289798684) (lf 909359) (lf 909359)) (node (lf 14698569923) (lf 1080963974583681078) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 6272559594774731063308) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233367) (lf 1035937874786959432) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802102669479) (lf 810742494819418156) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364418639) (lf 963875879145537600) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408193) (lf 7453178241490100633620) (lf 3408193) (lf 3408193))) (node (node (lf 35736342700049) (lf 1080990363466727526) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161584323) (lf 9150666019036560490540) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012120989734) (lf 1117010363385823308) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 9060728843) (lf 6272613645666841002010) (lf 9060728843) (lf 9060728843)))) (node (node (node (lf 1368199) (lf 819754091852234763) (lf 11409227818) (lf 1368199)) (node (lf 12416589961) (lf 119852807847960) (lf 12416589961) (lf 12416589961)) (node (lf 5302214727) (lf 7379562420672666271798) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 7453178234893030866952) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940553) (lf 123151745236999) (lf 14026940553) (lf 14026940553)) (node (lf 106114751783085) (lf 1026906483658801180) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215052822) (lf 1026930672914726970) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3162391) (lf 8191048000041778364428) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 131950724382796) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 8486322023603420708908) (lf 16711622837) (lf 16711622837)) (node (lf 6510338129) (lf 8855419045659984740416) (lf 6510338129) (lf 6510338129)) (node (lf 3359063) (lf 101165002588180) (lf 3359063) (lf 3359063))) (node (node (lf 1008911880453079196) (lf 981870486713761816) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490495621) (lf 1008905279020417076) (lf 13490495621) (lf 13490495621)) (node (lf 16040960171) (lf 1117024657037197388) (lf 16040960171) (lf 16040960171)) (node (lf 109960223064088) (lf 101165405241370) (lf 109960223064088) (lf 109960223064088))))) (node (node (node (node (lf 548883) (lf 810733704162213916) (lf 909828290536620064) (lf 548883)) (node (lf 1351717) (lf 900818886352863256) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 8486403092794760036404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856897103) (lf 9150593986731289870426) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 80999653353768227677749252) (lf 1035926879402246196) (lf 1507416) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1117019159478976536) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 1026920777310109750) (lf 62128917192781) (lf 62128917192781)) (node (lf 140754200477880) (lf 7453277314084833198088) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 29138736029715) (lf 963875882433953856) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282405043) (lf 900805695837372444) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769369) (lf 1035947767908483130) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326247) (lf 792710506137124876) (lf 3326247) (lf 3326247))) (node (node (lf 103914654638221) (lf 1008926172627337306) (lf 103914654638221) (lf 103914654638221)) (node (lf 8523309111) (lf 8486367059599694495788) (lf 8523309111) (lf 8523309111)) (node (lf 6778806339) (lf 1035937872303718472) (lf 6778806339) (lf 6778806339)) (node (lf 3342703) (lf 8191075027137100775446) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597587) (lf 1080949681804935196) (lf 765702102512386084) (lf 1597587)) (node (lf 15369281669) (lf 100064014286872) (lf 15369281669) (lf 15369281669)) (node (lf 12101424440460528091144) (lf 963869284760207412) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 202317723467824) (lf 9150666049822886068324) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1433745) (lf 100064618446902) (lf 122059079008326) (lf 1433745)) (node (lf 8707709976289488486540) (lf 6715425576528734748700) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1080987069898621072) (lf 981884782781349942) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1157561459784024256) (lf 108860778528776) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 84023517438318590189256710) (lf 105562176995392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 8412724189696705167388) (lf 101716973625493) (lf 101716973625493)) (node (lf 745501) (lf 1117024657037197370) (lf 745501) (lf 745501)) (node (lf 3473717) (lf 5682272796012252938260) (lf 3473717) (lf 3473717))) (node (node (lf 778271) (lf 1117015860944044043) (lf 778271) (lf 778271)) (node (lf 869298094524989600) (lf 8265105209906579554348) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 195719848296484) (lf 9150593976835685220424) (lf 195719848296484) (lf 195719848296484)) (node (lf 3506553) (lf 882787996242837526) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221601413) (lf 963864887586111532) (lf 8191246172719034187814) (lf 13221601413)) (node (lf 127005875298467) (lf 1026926274868150296) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698504387) (lf 9150666023434607001652) (lf 14698504387) (lf 14698504387)) (node (lf 679987) (lf 81372987424776) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 100064014286859) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 819740899189112860) (lf 11745452199) (lf 11745452199)) (node (lf 1720468) (lf 963875879145439290) (lf 1720468) (lf 1720468)) (node (lf 3178765) (lf 675616915825278988) (lf 3178765) (lf 3178765))) (node (node (lf 48929945329673) (lf 1117002668079775816) (lf 48929945329673) (lf 48929945329673)) (node (lf 1107986675685277862) (lf 8043591158634331406380) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123710025195679) (lf 1035933474257207360) (lf 123710025195679) (lf 123710025195679)) (node (lf 3547567) (lf 6272613642368306118676) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919820304) (lf 126453166358630) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235342531) (lf 7084369478396991160372) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 1080983764853276748) (lf 135805726941383) (lf 135805726941383)) (node (lf 94560952975371) (lf 7453205266386399789082) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 9740205138888510980100) (lf 864790093561856052) (lf 12349472816) (lf 9740205138888510980100)) (node (lf 101166211170440) (lf 8456339480) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449731143) (lf 8265006136212335362102) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 7305631303900850290696) (lf 8523800631) (lf 8523800631))) (node (node (lf 7674638256168252833928) (lf 125353654517818) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460909) (lf 85770363158556) (lf 12953460909) (lf 12953460909)) (node (lf 122609976533143) (lf 109959619084346) (lf 122609976533143) (lf 122609976533143)) (node (lf 3408153) (lf 828750301761896460) (lf 3408153) (lf 3408153))) (node (node (lf 981871590588432522) (lf 8456339463) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1414162721943142426) (lf 864785690750566444) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332689952801) (lf 8855446067257749012544) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178845) (lf 891794095985967124) (lf 3178845) (lf 3178845))) (node (node (lf 1335331) (lf 1116978477548142616) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1116991671687921716) (lf 1630279) (lf 1630279)) (node (lf 16040878251) (lf 9150566962934502342742) (lf 16040878251) (lf 16040878251)) (node (lf 117656804573208) (lf 108861986488346) (lf 117656804573208) (lf 117656804573208))))) (node (node (node (node (lf 1138821) (lf 85771235573788) (lf 891800693055733792) (lf 1138821)) (node (lf 55528894275589) (lf 1026919677798285336) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646665) (lf 981883680853688372) (lf 1646665) (lf 1646665)) (node (lf 13503584176538181550126) (lf 1080983765792981082) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 95118293049477) (lf 1080962875944468532) (lf 891820484265033796) (lf 95118293049477)) (node (lf 1351106279510409228) (lf 6715389547731715719196) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123709085573321) (lf 100064014467126) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105581) (lf 891813890416492552) (lf 2105581) (lf 2105581))) (node (node (lf 99516339626131) (lf 981890281211904064) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 1080949679992700956) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 1026943867054456890) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 101164465717260) (lf 3309867) (lf 3309867))) (node (node (lf 846764701413228684) (lf 1117012563415990362) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11732417493144888000542) (lf 7896107278036934131756) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1876195) (lf 8043744296414825070664) (lf 1876195) (lf 1876195)) (node (lf 3457393) (lf 747680007421476886) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1409359877) (lf 85770362912779) (lf 96768029491236) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 117653516009496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455598217) (lf 981883683269722164) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507191877809) (lf 1117019159881777254) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695883) (lf 1008906381149601846) (lf 13959364688) (lf 1695883)) (node (lf 3288719403) (lf 810733699934355484) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 9150593966940080570422) (lf 5839151123) (lf 5839151123)) (node (lf 3227907) (lf 114358336749576) (lf 3227907) (lf 3227907))) (node (node (lf 963857191810515078) (lf 963880277192015879) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 828761849185206420) (lf 1008892086894460956) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1567305452923486236) (lf 7896107289032050409536) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3391803) (lf 7305586274501646270484) (lf 3391803) (lf 3391803))) (node (node (lf 10671579287) (lf 123154631475296) (lf 10671579287) (lf 10671579287)) (node (lf 1153027619828400288) (lf 981879285223211052) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 129757741858980) (lf 1026930674659786824) (lf 129757741858980) (lf 129757741858980)) (node (lf 3416479) (lf 936831191771381782) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7231862348606289805445) (lf 1008900883859898412) (lf 122056931524646) (lf 7231862348606289805445)) (node (lf 12416508069) (lf 105561572507672) (lf 12416508069) (lf 12416508069)) (node (lf 44535388872717) (lf 100060658876470) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 6272568599774962565128) (lf 2023603) (lf 2023603))) (node (node (lf 5436088337) (lf 109960223064122) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688749) (lf 9150404801462079504412) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775721043) (lf 1035933474257109050) (lf 52232775721043) (lf 52232775721043)) (node (lf 3293453) (lf 6125012663782550487052) (lf 3293453) (lf 3293453))) (node (node (lf 10330573015638421438472) (lf 119852807847947) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1107986125593821334) (lf 9150395803058917769260) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245099679) (lf 8265105220901695832128) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293511) (lf 6272631656766815633428) (lf 3293511) (lf 3293511))) (node (node (lf 123705863954589) (lf 136347898544139) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613893) (lf 8264961099116549947444) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846534) (lf 1035951066443415628) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 100064618266648) (lf 6272640667264605274138) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 900799099506311300) (lf 900818886352863243) (lf 122057602613296) (lf 900799099506311300)) (node (lf 25841543503907) (lf 1035945568885194776) (lf 25841543503907) (lf 25841543503907)) (node (lf 14966989007) (lf 9150449851752004452406) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 87970057289736) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 136348502523962) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607917) (lf 8043645193033766928412) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568553951382) (lf 125351037075514) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277083) (lf 828752500785184780) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 981902375839809622) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058221) (lf 981879282807029804) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738332016672) (lf 9150611986836148224064) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3514795) (lf 111060607123476) (lf 3514795) (lf 3514795))) (node (node (lf 3422871587) (lf 94561892663320) (lf 3422871587) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 7896071253637961613364) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857723248810) (lf 8855446079352376918102) (lf 130857723248810) (lf 130857723248810)) (node (lf 123154631229464) (lf 114359544709146) (lf 123154631229464) (lf 123154631229464)))))) (node (node (node (node (node (lf 155653) (lf 131950455947288) (lf 91270202834976) (lf 155653)) (node (lf 15235063971) (lf 1026915279751708696) (lf 15235063971) (lf 15235063971)) (node (lf 127007083520195) (lf 8855301945472603127860) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941733) (lf 1026938371241181270) (lf 1941733) (lf 1941733))) (node (node (lf 614411) (lf 981883683873701940) (lf 108863999901766) (lf 614411)) (node (lf 11611234467) (lf 119855223881752) (lf 11611234467) (lf 11611234467)) (node (lf 14966972615) (lf 8412616117599299239990) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 8191102041038283653128) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 9329164346) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 864776898818342940) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769431) (lf 1008923970718318650) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277089) (lf 6494019602851450667020) (lf 3277089) (lf 3277089))) (node (node (lf 88521223397517) (lf 1080981567373705302) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362559535) (lf 1116987273641410604) (lf 4362559535) (lf 4362559535)) (node (lf 140752589668560) (lf 9150666030031676768320) (lf 140752589668560) (lf 140752589668560)) (node (lf 3539301) (lf 6051225692985136201750) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1204359) (lf 981870490002604060) (lf 8781587015776552484896) (lf 1204359)) (node (lf 125905692565667) (lf 864791188308672536) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 1116991671688069172) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911055) (lf 9150621011627589025888) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907278172292) (lf 98964502642699) (lf 13154058308) (lf 774704907278172292)) (node (lf 97318390243469) (lf 8043555121041219354652) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178546321) (lf 8855401025763917086774) (lf 132505178546321) (lf 132505178546321)) (node (lf 1720444884563640414) (lf 7305793433487435923464) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12147925125) (lf 1035933476472012864) (lf 12147925125) (lf 12147925125)) (node (lf 169328347856916) (lf 9150548916650155622428) (lf 169328347856916) (lf 169328347856916)) (node (lf 120410684874907) (lf 1035953265466703930) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178801) (lf 111060070252556) (lf 3178801) (lf 3178801))) (node (node (lf 2214846487) (lf 119856096591962) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171377) (lf 963864884029259820) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 9150548940839411433544) (lf 15504007331) (lf 15504007331)) (node (lf 3391859) (lf 7305703369191469744150) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483200005) (lf 819749699509993516) (lf 114360215797796) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 131948912001048) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362699792520) (lf 1008905281033994292) (lf 114362699792520) (lf 114362699792520)) (node (lf 1085498367919390896) (lf 5682263782215928414216) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1695903) (lf 1035927976698888203) (lf 15972810840) (lf 1695903)) (node (lf 385067) (lf 8486313007608072929308) (lf 385067) (lf 385067)) (node (lf 14698602707) (lf 8855473083357955145782) (lf 14698602707) (lf 14698602707)) (node (lf 3514795) (lf 130851011411976) (lf 3514795) (lf 3514795))) (node (node (lf 13745439023113) (lf 1026930675263766600) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691307031) (lf 1035913684658733084) (lf 3691307031) (lf 3691307031)) (node (lf 69825498701903) (lf 8855337980866691924032) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309887) (lf 6272586620770541846548) (lf 3309887) (lf 3309887))) (node (node (lf 35736342732825) (lf 1117018061242564708) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033746499) (lf 1026915281496997932) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219142) (lf 1008923970718318668) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473791) (lf 122055857782806) (lf 3473791) (lf 3473791)))) (node (node (node (lf 581639) (lf 94566456066055) (lf 101166478983210) (lf 581639)) (node (lf 12416589989) (lf 1117002666804314136) (lf 12416589989) (lf 12416589989)) (node (lf 5436465223) (lf 1035927976698921014) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 8191029983444245594120) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 117653516009483) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 963856087936090140) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641372183) (lf 963880277192015930) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 7453178237092054122508) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897477251082) (lf 126452897726540) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 136902151184567) (lf 819749695282135084) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008928926440472734) (lf 963875881829974080) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490121) (lf 765693306419363860) (lf 3490121) (lf 3490121))) (node (node (lf 123708011454609) (lf 900805692213133336) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571876035) (lf 900818886352912436) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870067985174806694) (lf 125352782102604) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 105562176487448) (lf 8191120065332397817882) (lf 105562176487448) (lf 105562176487448))))) (node (node (node (node (lf 286731) (lf 8455913483) (lf 792721501253402656) (lf 286731)) (node (lf 12013887651) (lf 819754091852234776) (lf 12013887651) (lf 12013887651)) (node (lf 118211393151171) (lf 7896107282434980642868) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906676909) (lf 1117010363788755030) (lf 15906676909) (lf 15906676909))) (node (node (lf 1663115) (lf 1008905279020367883) (lf 114361558040656) (lf 1663115)) (node (lf 26941055131685) (lf 1117015860944044056) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434573) (lf 963870381587398710) (lf 62127843434573) (lf 62127843434573)) (node (lf 25233924184) (lf 765686709349597192) (lf 25233924184) (lf 25233924184))) (node (node (lf 14161240211) (lf 105558217064459) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 8265042150715703230492) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882073) (lf 117656200593466) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227943) (lf 93467883945996) (lf 3227943) (lf 3227943))) (node (node (lf 103914386186381) (lf 117656200593419) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523358239) (lf 7896071249239915102252) (lf 8523358239) (lf 8523358239)) (node (lf 140752589553824) (lf 981894675969966152) (lf 140752589553824) (lf 140752589553824)) (node (lf 3457383) (lf 6272613643467817746454) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335435) (lf 1026906486276390940) (lf 122056528871456) (lf 1335435)) (node (lf 15369347237) (lf 1008906378532012056) (lf 15369347237) (lf 15369347237)) (node (lf 48933166948361) (lf 8486466143189543338036) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856716849) (lf 1117015861346893920) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187979) (lf 864791188308672523) (lf 999907975236354118) (lf 1187979)) (node (lf 6936768500368374268044) (lf 8855211860285916020764) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1080978823360086160) (lf 8486484158687564480566) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17248952545) (lf 7674737322161552801800) (lf 17248952545) (lf 17248952545))) (node (node (lf 47830836387863) (lf 1116998269764829248) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996995733) (lf 8855419025868775440412) (lf 103915996995733) (lf 103915996995733)) (node (lf 120410617757850) (lf 1080990361923141690) (lf 120410617757850) (lf 120410617757850)) (node (lf 3375413) (lf 1071933684510818316) (lf 3375413) (lf 3375413))) (node (node (lf 253979) (lf 1035951066443415563) (lf 253979) (lf 253979)) (node (lf 141300197695665) (lf 1080958476085723180) (lf 141300197695665) (lf 141300197695665)) (node (lf 195719848542276) (lf 981894678385999944) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424633) (lf 101165136805910) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221568645) (lf 864785695783780396) (lf 936849888703545382) (lf 13221568645)) (node (lf 12282355879) (lf 105558217064472) (lf 12282355879) (lf 12282355879)) (node (lf 50032947060803) (lf 8855473082258443518004) (lf 50032947060803) (lf 50032947060803)) (node (lf 974947) (lf 7674512142180183867400) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 1116992771199516683) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 819740897981153308) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 1116992771602710582) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 81373255860236) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346057) (lf 1080973870792310856) (lf 48929945346057) (lf 48929945346057)) (node (lf 100617327796375) (lf 7084360466799689891884) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364418591) (lf 981890277923455040) (lf 69825364418591) (lf 69825364418591)) (node (lf 3440961) (lf 693635712381304852) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293657) (lf 1117019160485757030) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235326147) (lf 1080958477025542188) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 117656200593484) (lf 131407143526599) (lf 131407143526599)) (node (lf 85770966892568) (lf 6493974574551758274586) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1630343) (lf 819754097556504628) (lf 891813893100847152) (lf 1630343)) (node (lf 828759099600830600) (lf 123151745384472) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6375989323) (lf 864791189114060854) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 693629115311538184) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879587985) (lf 123151745237003) (lf 11879587985) (lf 11879587985)) (node (lf 12953460911) (lf 1035913683047759900) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038389123694614) (lf 1035937872303685690) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3227927) (lf 84671790792716) (lf 3227927) (lf 3227927))) (node (node (lf 711654513434574986) (lf 136348502523980) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 16711688377) (lf 8855256905078282829868) (lf 16711688377) (lf 16711688377)) (node (lf 6510338081) (lf 9150566950839874437184) (lf 6510338081) (lf 6510338081)) (node (lf 3408215) (lf 999900282278887444) (lf 3408215) (lf 3408215))) (node (node (lf 8265006124671624773776) (lf 1008892084880637976) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907571875973) (lf 1026919677798334516) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906660555) (lf 131949851967564) (lf 15906660555) (lf 15906660555)) (node (lf 109955994812427) (lf 999900282681540634) (lf 109955994812427) (lf 109955994812427))))) (node (node (node (node (lf 548899) (lf 819740903148535836) (lf 101165807894560) (lf 548899)) (node (lf 55528894275619) (lf 98961147199512) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466154191170060422) (lf 8855337974269622157364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574799) (lf 1008926171754922074) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81000833945388945089052676) (lf 1035926877187244043) (lf 14899675230) (lf 81000833945388945089052676)) (node (lf 1351106279510458404) (lf 126452293746712) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62128917192777) (lf 1035927976699068470) (lf 62128917192777) (lf 62128917192777)) (node (lf 140754200477880) (lf 792708307113869320) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 29139004497941) (lf 963875879145439243) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170915) (lf 981870486714155036) (lf 12148170915) (lf 12148170915)) (node (lf 66526426767385) (lf 1080983764853276730) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195179) (lf 96766418878476) (lf 3195179) (lf 3195179))) (node (node (lf 103914386137229) (lf 1026940571136852058) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523309103) (lf 9150449846254446313516) (lf 8523309103) (lf 8523309103)) (node (lf 6778806307) (lf 1080973869248512072) (lf 6778806307) (lf 6778806307)) (node (lf 3375473) (lf 87970996813846) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597603) (lf 1116978478555529244) (lf 93469494558756) (lf 1597603)) (node (lf 99517413499013) (lf 105557411708952) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614661) (lf 8265123228703135580212) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192107185) (lf 1080989263351119972) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695889) (lf 100064886882358) (lf 130855172161606) (lf 1695889)) (node (lf 8707709974640019669132) (lf 810733698726395932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 8412724203990356328502) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 909801897425715208) (lf 3162371) (lf 3162371))) (node (node (lf 118209782145171) (lf 105561572507659) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996881045) (lf 8486511165991677591580) (lf 103915996881045) (lf 103915996881045)) (node (lf 794701) (lf 131949851967546) (lf 794701) (lf 794701)) (node (lf 3522869) (lf 5903633724897170210836) (lf 3522869) (lf 3522869))) (node (node (lf 10805829787) (lf 1117015862219309152) (lf 10805829787) (lf 10805829787)) (node (lf 1153027620096901296) (lf 8412679162496524402732) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 125909316706469) (lf 1008916276150272072) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539321) (lf 891795195497594902) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074183301) (lf 981879282806915083) (lf 108862791794726) (lf 11074183301)) (node (lf 127005875364007) (lf 1035933474257109016) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982089117834) (lf 1080962875072053300) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1666396739890462770) (lf 5682272789415183171592) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473609) (lf 100064887291958) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 8043600157037493141532) (lf 16040452267) (lf 16040452267)) (node (lf 14094467220) (lf 981890277923356730) (lf 14094467220) (lf 14094467220)) (node (lf 3195149) (lf 82472767504396) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233353) (lf 109960223506504) (lf 48930482233353) (lf 48930482233353)) (node (lf 1107986675685277846) (lf 8264952087519248678956) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123710025162959) (lf 1080969471202000960) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162439) (lf 828750302298767380) (lf 3162439) (lf 3162439))) (node (node (lf 87046201075363972919787536) (lf 1117024658043895920) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161633475) (lf 7379517383576880857140) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 1117012562409111628) (lf 135805726941351) (lf 135805726941351)) (node (lf 94567328481304) (lf 7674566195271317061658) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 9731907717) (lf 864790088797028363) (lf 108863462883376) (lf 9731907717)) (node (lf 101166882275464) (lf 981902372551442456) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449862223) (lf 8412580088802280210486) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 7674566185375712411656) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 126450682773515) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 7379562406379015110684) (lf 11879686289) (lf 11879686289)) (node (lf 135804116066455) (lf 117653516156986) (lf 135804116066455) (lf 135804116066455)) (node (lf 3490073) (lf 7305631306099873546252) (lf 3490073) (lf 3490073))) (node (node (lf 1286173) (lf 9060728908) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 900814488306401324) (lf 12953559221) (lf 12953559221)) (node (lf 6510288977) (lf 9150593972437638709312) (lf 6510288977) (lf 6510288977)) (node (lf 3195229) (lf 8191246162823429537812) (lf 3195229) (lf 3195229))) (node (node (lf 2617548835) (lf 85770362912792) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 98964502691892) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040681643) (lf 981902374967394390) (lf 16040681643) (lf 16040681643)) (node (lf 119855827861528) (lf 909811793030365210) (lf 119855827861528) (lf 119855827861528))))) (node (node (node (node (lf 1204357) (lf 864776894657298443) (lf 8191246169420499304480) (lf 1204357)) (node (lf 11611185315) (lf 1080962874132037656) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453701) (lf 1008905279020564532) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194343) (lf 1117012562812010586) (lf 16175194343) (lf 16175194343))) (node (node (lf 6346382602072256233604) (lf 1116991672695062580) (lf 108864805060676) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 774704901707366428) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595529) (lf 8043744286519220420662) (lf 132505178595529) (lf 132505178595529)) (node (lf 2105533) (lf 936849886690279432) (lf 2105533) (lf 2105533))) (node (node (lf 10537312403) (lf 1008911878707740736) (lf 10537312403) (lf 10537312403)) (node (lf 819754100241744018) (lf 1116978477548535836) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12765570287405265141786) (lf 1035951066443415610) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3391789) (lf 12349177868) (lf 3391789) (lf 3391789))) (node (node (lf 846763051944411276) (lf 1117012563684425818) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11732696716321784971294) (lf 8265042159511796252716) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 15369789635) (lf 8265105225299742343240) (lf 15369789635) (lf 15369789635)) (node (lf 3482023) (lf 8191102048734865047574) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 85771236130844) (lf 891813892295540772) (lf 2483101701)) (node (lf 1368103) (lf 119852807700504) (lf 1368103) (lf 1368103)) (node (lf 114362699792580) (lf 8412724202890844700724) (lf 114362699792580) (lf 114362699792580)) (node (lf 132507057660081) (lf 1117024657439916144) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302663) (lf 1008906381418037302) (lf 1071971067906162768) (lf 1302663)) (node (lf 3288719399) (lf 7896017197248293535772) (lf 3288719399) (lf 3288719399)) (node (lf 1761491) (lf 1008906380545622070) (lf 1761491) (lf 1761491)) (node (lf 3260675) (lf 999873890375893000) (lf 3260675) (lf 3260675))) (node (node (lf 963870385950048390) (lf 963880280480464968) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 846776247694688404) (lf 8486529180390187106332) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1826911) (lf 8043681241621995257920) (lf 1826911) (lf 1826911)) (node (lf 3440955) (lf 7453160227091591118868) (lf 3440955) (lf 3440955))) (node (node (lf 14966579355) (lf 1035953267681312868) (lf 14966579355) (lf 14966579355)) (node (lf 9445602263833815416992) (lf 8486511174787770613804) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1062975421309026468) (lf 1035937873914544200) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359103) (lf 114359276273686) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1105927) (lf 1035922481355735084) (lf 828759099868315690) (lf 1105927)) (node (lf 11208532105) (lf 109956263641112) (lf 11208532105) (lf 11208532105)) (node (lf 5436448781) (lf 963870381587251254) (lf 5436448781) (lf 5436448781)) (node (lf 1859795) (lf 6493929528659879837704) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 109955995090955) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446959) (lf 819740902544556060) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232775721031) (lf 1080969471201902650) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162383) (lf 6272586616372495335436) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 119856096297036) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 810742499382820908) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008928926708973774) (lf 8412679173491640680512) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3342663) (lf 6272640663966070390804) (lf 3342663) (lf 3342663))) (node (node (lf 123708011454623) (lf 136348771008632) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530236715075) (lf 8412535051706494795828) (lf 55530236715075) (lf 55530236715075)) (node (lf 1108016365720846502) (lf 1117015860944044108) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 100064886702104) (lf 6494019610548032061466) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 1138699) (lf 98965106819124) (lf 891820490707484740) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 1080981565829988376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 900819986133090358) (lf 16040730831) (lf 16040730831)) (node (lf 16577781975) (lf 738665111585325064) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 136347495383051) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 8265006121918684200988) (lf 12953460881) (lf 12953460881)) (node (lf 1108003719927611542) (lf 126450682921018) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293467) (lf 738667310608580620) (lf 3293467) (lf 3293467))) (node (node (lf 18143888187405) (lf 1008923973335646294) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058205) (lf 1008900880973905964) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490641) (lf 1026926276613275712) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375461) (lf 114359142055956) (lf 3375461) (lf 3375461))) (node (node (lf 6644097059) (lf 864785690750451736) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768226848774) (lf 8043645206227906461748) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130857723052202) (lf 9150593984532266614870) (lf 130857723052202) (lf 130857723052202)) (node (lf 125353386082328) (lf 999883785980543002) (lf 125353386082328) (lf 125353386082328)))))) (node (node (node (node (node (lf 286725) (lf 131948911722507) (lf 765699903489130528) (lf 286725)) (node (lf 11476983971) (lf 1080958476085461016) (lf 11476983971) (lf 11476983971)) (node (lf 118211393167559) (lf 9150449850652492824628) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941677) (lf 9150621006130030886998) (lf 1941677) (lf 1941677))) (node (node (lf 1155211) (lf 981883684142137396) (lf 999907981276201030) (lf 1155211)) (node (lf 11745452195) (lf 1026943867054456856) (lf 11745452195) (lf 11745452195)) (node (lf 16040714439) (lf 8855337975369133785142) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161176) (lf 91268592222216) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013723795) (lf 900825487650652224) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 900805692481929244) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 1026938369496236090) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293473) (lf 828755799320117260) (lf 3293473) (lf 3293473))) (node (node (lf 103914654638235) (lf 1080981565829988363) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362559519) (lf 94566456180780) (lf 4362559519) (lf 4362559519)) (node (lf 123709957996704) (lf 1080969472141819968) (lf 123709957996704) (lf 123709957996704)) (node (lf 3359079) (lf 6272586621870053474326) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335431) (lf 1008892084880637959) (lf 999887084515426336) (lf 1335431)) (node (lf 125906229436579) (lf 900819985864507416) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964745) (lf 98964502839348) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 1035951068054077536) (lf 16040911023) (lf 16040911023))) (node (node (lf 253963) (lf 100064618299446) (lf 111063962566726) (lf 253963)) (node (lf 130304007577765) (lf 8264916049926136627228) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353681) (lf 963870384271835190) (lf 132506252353681) (lf 132506252353681)) (node (lf 17249018097) (lf 7674728314962298044424) (lf 17249018097) (lf 17249018097))) (node (node (lf 810733704834072708) (lf 1035933474257109003) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1387137825643986964) (lf 8265123215508996046876) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122060489244874) (lf 1080989262411497530) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211569) (lf 8781587004781436207116) (lf 3211569) (lf 3211569))) (node (node (lf 270367) (lf 1026943869403299936) (lf 270367) (lf 270367)) (node (lf 106115557171361) (lf 981879282807177260) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859779) (lf 963880279876485192) (lf 1859779) (lf 1859779)) (node (lf 3252619) (lf 792716003695263766) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 94561892663303) (lf 11006574628) (lf 9463472261)) (node (lf 11745419427) (lf 136347495383064) (lf 11745419427) (lf 11745419427)) (node (lf 114362699776136) (lf 8855464075059188760628) (lf 114362699776136) (lf 114362699776136)) (node (lf 9445818464107209818288) (lf 5903624711100845686792) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1695919) (lf 1035927979182309430) (lf 130856782774366) (lf 1695919)) (node (lf 385063) (lf 8855247889082935050268) (lf 385063) (lf 385063)) (node (lf 14430134467) (lf 9150620988537844842550) (lf 14430134467) (lf 14430134467)) (node (lf 3383707) (lf 5682263784414951669772) (lf 3383707) (lf 3383707))) (node (node (lf 48929945346069) (lf 1026930675532202056) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512780695877238806) (lf 9150666010240467468316) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701855) (lf 9150485886046581620800) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326271) (lf 6493947549655459119124) (lf 3326271) (lf 3326271))) (node (node (lf 53328528777241) (lf 125353386295396) (lf 53328528777241) (lf 53328528777241)) (node (lf 13356277955) (lf 9150620983040286703660) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219110) (lf 1026938369496236108) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 117656804573195) (lf 130851950936086) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 1122439) (lf 94566456066059) (lf 999900283755282474) (lf 1122439)) (node (lf 11879620745) (lf 109959619084312) (lf 11879620745) (lf 11879620745)) (node (lf 6376005711) (lf 1080963973643714614) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 82472499068936) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715081) (lf 117657073008698) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914795126800) (lf 981870486714007580) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215151174) (lf 981894675969933370) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195157) (lf 7674539165976971395084) (lf 3195157) (lf 3195157))) (node (node (lf 87421711769747) (lf 126450682920971) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622839) (lf 8043600165833586163756) (lf 16711622839) (lf 16711622839)) (node (lf 1004422578034032798) (lf 8265123235300205346880) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3391821) (lf 828759098391920660) (lf 3391821) (lf 3391821))) (node (node (lf 864779649745649808) (lf 85767007469592) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15369543875) (lf 98961147248692) (lf 15369543875) (lf 15369543875)) (node (lf 16040960227) (lf 1117019159478976588) (lf 16040960227) (lf 16040960227)) (node (lf 105557411430411) (lf 8191147086930162090010) (lf 105557411430411) (lf 105557411430411))))) (node (node (node (node (lf 548875) (lf 9329164312) (lf 96767761055776) (lf 548875)) (node (lf 15235113123) (lf 98959939239960) (lf 15235113123) (lf 15235113123)) (node (lf 127008023044291) (lf 8265042163909842763828) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 8412724223781565628506) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 1008905281906409524) (lf 13960151120) (lf 1155085)) (node (lf 26941055131661) (lf 123153758814232) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 981884780365316150) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303956299961) (lf 93467615510536) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 7748434236364146507923) (lf 105562445021248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 8412616103305648078876) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769417) (lf 1008926169741606970) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260711) (lf 828759097855049740) (lf 3260711) (lf 3260711))) (node (node (lf 88521223348365) (lf 117657073336406) (lf 88521223348365) (lf 88521223348365)) (node (lf 3959873583) (lf 8043645201829859950636) (lf 3959873583) (lf 3959873583)) (node (lf 1859683) (lf 1008916274136842312) (lf 1859683) (lf 1859683)) (node (lf 3244399) (lf 828750302432985110) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1597579) (lf 1035913683047514123) (lf 130852622024736) (lf 1597579)) (node (lf 12148056197) (lf 1026920777309929496) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852041) (lf 8855401024664405458996) (lf 48933703852041) (lf 48933703852041)) (node (lf 202317723713616) (lf 9150621013826612281444) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1187975) (lf 864791193341919286) (lf 13288276038) (lf 1187975)) (node (lf 8707709976289488486564) (lf 9150359765465805717532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1080987069898670224) (lf 8855419040162426601526) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17248952513) (lf 891787498916200456) (lf 17248952513) (lf 17248952513))) (node (node (lf 47832447000599) (lf 1116998268757737483) (lf 47832447000599) (lf 47832447000599)) (node (lf 99517816152213) (lf 9150566931048665137180) (lf 99517816152213) (lf 99517816152213)) (node (lf 794715) (lf 1117019159478976570) (lf 794715) (lf 794715)) (node (lf 3391797) (lf 122055186694156) (lf 3391797) (lf 3391797))) (node (node (lf 253975) (lf 1080987064931844192) (lf 253975) (lf 253975)) (node (lf 141300197695649) (lf 1116987273641558060) (lf 141300197695649) (lf 141300197695649)) (node (lf 195719848542244) (lf 8486511190180933402696) (lf 195719848542244) (lf 195719848542244)) (node (lf 3449251) (lf 999900282413105174) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 94563100622859) (lf 101166210547750) (lf 10000375941)) (node (lf 15503581351) (lf 963875879145439256) (lf 15503581351) (lf 15503581351)) (node (lf 13893198019) (lf 9150620987438333214772) (lf 13893198019) (lf 13893198019)) (node (lf 974899) (lf 666607517547266056) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 1116992772475125814) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 7084369465202851627036) (lf 11879702695) (lf 11879702695)) (node (lf 14161584277) (lf 900825483422728250) (lf 14161584277) (lf 14161584277)) (node (lf 3260681) (lf 5682272791614206427148) (lf 3260681) (lf 3260681))) (node (node (lf 18143619751945) (lf 1080973871060746312) (lf 18143619751945) (lf 18143619751945)) (node (lf 135801968320663) (lf 7379508371979579588652) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025195735) (lf 1008911876090331200) (lf 123710025195735) (lf 123710025195735)) (node (lf 3473729) (lf 8191048004439824875540) (lf 3473729) (lf 3473729))) (node (node (lf 87045020344130017658339344) (lf 126452897923174) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13624729795) (lf 1116987274044571692) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 1008926169741606988) (lf 131407143526567) (lf 131407143526567)) (node (lf 85771235328024) (lf 828750302701420570) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 9739988966106397196292) (lf 98959939239947) (lf 909828291610361904) (lf 9739988966106397196292)) (node (lf 101166882275492) (lf 125351037075480) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449731147) (lf 7896071254737473241142) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 84671522357256) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027071633) (lf 123154631229498) (lf 14027071633) (lf 14027071633)) (node (lf 16174686383) (lf 1080949679992553500) (lf 16174686383) (lf 16174686383)) (node (lf 122609976631495) (lf 1080973869248479290) (lf 122609976631495) (lf 122609976631495)) (node (lf 3277079) (lf 8781343810401557757964) (lf 3277079) (lf 3277079))) (node (node (lf 8043492070650799079562) (lf 136347495530507) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1116998273120780468) (lf 9150404810258172526636) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332690018385) (lf 8412724209487914467392) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227993) (lf 12349243412) (lf 3227993) (lf 3227993))) (node (node (lf 1008911880453079184) (lf 1026906483658555416) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15369543813) (lf 1035926877187293236) (lf 15369543813) (lf 15369543813)) (node (lf 15906463915) (lf 136347898544204) (lf 15906463915) (lf 15906463915)) (node (lf 109960491499544) (lf 12349292570) (lf 109960491499544) (lf 109960491499544))))) (node (node (node (node (lf 77978150488493595035746308) (lf 819740903416971292) (lf 999900283084193824) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 963869282075574296) (lf 29140078338053) (lf 29140078338053)) (node (lf 8486466157489772093574) (lf 900818889976905780) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 69826572574767) (lf 1026940570264436826) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81000834017446539126980612) (lf 1080962875676033076) (lf 15973417070) (lf 81000834017446539126980612)) (node (lf 1351106279510458380) (lf 136347898544152) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192721) (lf 1080963973643862070) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712122552) (lf 96766150443016) (lf 16712122552) (lf 16712122552))) (node (node (lf 29138736029701) (lf 963875882702389312) (lf 29138736029701) (lf 29138736029701)) (node (lf 12148170899) (lf 1008892084881031196) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210438467608) (lf 1117012562409111610) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3244331) (lf 891813890684928012) (lf 3244331) (lf 3244331))) (node (node (lf 720662262378037388) (lf 1035947767908483083) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8523309087) (lf 864785694911365164) (lf 8523309087) (lf 8523309087)) (node (lf 6913024067) (lf 1117002666804346952) (lf 6913024067) (lf 6913024067)) (node (lf 3408241) (lf 738672808166719510) (lf 3408241) (lf 3408241)))) (node (node (node (lf 7158066364012550996100) (lf 1116978477548142603) (lf 828759099465662500) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 109955995090968) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 8412697181293080428596) (lf 110514274869385) (lf 110514274869385)) (node (lf 141303419363537) (lf 1117018060370149476) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1302667) (lf 963870384875814966) (lf 13556711498) (lf 1302667)) (node (lf 8707709976289488437388) (lf 7084360458003596869660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 8486511180285328752694) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 111059801817096) (lf 3187075) (lf 3187075))) (node (node (lf 118209782210711) (lf 105562445430848) (lf 118209782210711) (lf 118209782210711)) (node (lf 846777897163571364) (lf 8855446047466539712540) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 794653) (lf 136347898544186) (lf 794653) (lf 794653)) (node (lf 3359031) (lf 6272568606372032331796) (lf 3359031) (lf 3359031))) (node (node (lf 10805829783) (lf 123154363039840) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620096901280) (lf 963864886713696300) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 130307497435301) (lf 8855464086054305038408) (lf 130307497435301) (lf 130307497435301)) (node (lf 3187075) (lf 108861718052886) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 981879286095626284) (lf 999890383050309670) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1080969471201902616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167996941) (lf 1116991672091082804) (lf 5167996941) (lf 5167996941)) (node (lf 2023651) (lf 5903633718300100444168) (lf 2023651) (lf 2023651))) (node (node (lf 5435957257) (lf 105562176487482) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 8264961085922410414108) (lf 16040452263) (lf 16040452263)) (node (lf 1605780) (lf 1008911876090232890) (lf 1605780) (lf 1605780)) (node (lf 3244301) (lf 5903651734897633214476) (lf 3244301) (lf 3244301))) (node (node (lf 10330573015638421454868) (lf 109960491941960) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076626847213796245654) (lf 8486313016404165951532) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025162911) (lf 1116998268757835840) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227975) (lf 7674566191972782178324) (lf 3227975) (lf 3227975))) (node (node (lf 87046201075363972785569808) (lf 131949851967499) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 15235375299) (lf 819754093328646196) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 119855223881804) (lf 131407143297191) (lf 131407143297191)) (node (lf 98965106622488) (lf 6272631660065350516762) (lf 98965106622488) (lf 98965106622488)))) (node (node (node (lf 13490004101) (lf 864790093830291508) (lf 936845485422542896) (lf 13490004101)) (node (lf 101166882259080) (lf 1008923970718318616) (lf 101166882259080) (lf 101166882259080)) (node (lf 14027448523) (lf 8486367065097252634678) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 720650713075810312) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 131950455947322) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 864776895462899740) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568553951430) (lf 119852807847994) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195163) (lf 7453205258689818394636) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236565) (lf 8456339467) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559213) (lf 94563100737580) (lf 12953559213) (lf 12953559213)) (node (lf 6510223393) (lf 1008911878103760960) (lf 6510223393) (lf 6510223393)) (node (lf 3318163) (lf 108861583835156) (lf 3318163) (lf 3318163))) (node (node (lf 2885984291) (lf 810742494416699416) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 7379562419573154644020) (lf 56630687899719) (lf 56630687899719)) (node (lf 15235375275) (lf 8412724221582542372950) (lf 15235375275) (lf 15235375275)) (node (lf 119856096296984) (lf 936833390794637338) (lf 119856096296984) (lf 119856096296984))))) (node (node (node (node (lf 1335429) (lf 900805696441352220) (lf 108862389141536) (lf 1335429)) (node (lf 12148056227) (lf 1116991671687872536) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964805) (lf 1026919677798481972) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194319) (lf 8486529217773582450784) (lf 16175194319) (lf 16175194319))) (node (node (lf 702640716170477700) (lf 1116991671687872523) (lf 936856480538820676) (lf 702640716170477700)) (node (lf 103915460059301) (lf 7084324429206577840156) (lf 103915460059301) (lf 103915460059301)) (node (lf 132506252353743) (lf 8265105215404137693238) (lf 132506252353743) (lf 132506252353743)) (node (lf 1941693) (lf 101164197281800) (lf 1941693) (lf 1941693))) (node (node (lf 12147925139) (lf 1008911876090232843) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 85770363306012) (lf 1482805) (lf 1482805)) (node (lf 122610245066955) (lf 1080987063388209210) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440941) (lf 891789697939456012) (lf 3440941) (lf 3440941))) (node (node (lf 846764701413179532) (lf 119855223881735) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1581121) (lf 8486403088396713525292) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 8412679177889687191624) (lf 15369789603) (lf 15369789603)) (node (lf 3506545) (lf 91269531746326) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1409392645) (lf 810742494416699403) (lf 101166076330020) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 123151745237016) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 936859236700815496) (lf 8486511179185817124916) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 141303419117745) (lf 7453115184498247565320) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1433735) (lf 1026920779659116598) (lf 122059750096976) (lf 1433735)) (node (lf 401455) (lf 8043591149838238384156) (lf 401455) (lf 401455)) (node (lf 1794259) (lf 8855464076158700388406) (lf 1794259) (lf 1794259)) (node (lf 3293443) (lf 9127526408) (lf 3293443) (lf 3293443))) (node (node (lf 963870386419851398) (lf 963880277192015883) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 846777897163456660) (lf 9150611967044938924060) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 53332690034775) (lf 8265042170506912530496) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473723) (lf 675621313871790100) (lf 3473723) (lf 3473723))) (node (node (lf 14966579351) (lf 1080989263955099748) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 8855446056262632734764) (lf 1597507) (lf 1597507)) (node (lf 129757741613220) (lf 9150666034429723279432) (lf 129757741613220) (lf 129757741613220)) (node (lf 3383707) (lf 999881586957287446) (lf 3383707) (lf 3383707)))) (node (node (node (lf 73735) (lf 1116987274648551468) (lf 792726998811541546) (lf 73735)) (node (lf 12416589991) (lf 963880277192015896) (lf 12416589991) (lf 12416589991)) (node (lf 5167947789) (lf 981884780365168694) (lf 5167947789) (lf 5167947789)) (node (lf 1859763) (lf 828744803935240200) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 5100748811) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446957) (lf 864776894657544220) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775720983) (lf 1116998268757737530) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211535) (lf 6493947545257412608012) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 123151745384459) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639157) (lf 819749694074175532) (lf 12416639157) (lf 12416639157)) (node (lf 8265145767599913156766) (lf 8486466149786613104704) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3408201) (lf 8191102047635353419796) (lf 3408201) (lf 3408201))) (node (node (lf 106113677893777) (lf 774704900767711256) (lf 106113677893777) (lf 106113677893777)) (node (lf 55530505150531) (lf 8855256909476329340980) (lf 55530505150531) (lf 55530505150531)) (node (lf 1071983720075411622) (lf 123153758814284) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 9060171800) (lf 828755800259641370) (lf 9060171800) (lf 9060171800)))) (node (node (node (lf 106507) (lf 98961147199499) (lf 936856486981271620) (lf 106507)) (node (lf 10994466657705893576714) (lf 1117010363385823256) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198023) (lf 7896107283534492270646) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 90169080578056) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 136348770959418) (lf 10403094675) (lf 10403094675)) (node (lf 16174817457) (lf 8412580074508629049372) (lf 16174817457) (lf 16174817457)) (node (lf 1108007568553853078) (lf 131948912148538) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178785) (lf 90169349013516) (lf 3178785) (lf 3178785))) (node (node (lf 2214830093) (lf 1008923973604081750) (lf 2214830093) (lf 2214830093)) (node (lf 12684992669) (lf 1026915279751823404) (lf 12684992669) (lf 12684992669)) (node (lf 123710025113761) (lf 8855473088855513284672) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391845) (lf 999880487445659668) (lf 3391845) (lf 3391845))) (node (node (lf 11208532131) (lf 900814488306286616) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 8265006135112823734324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129757540335786) (lf 1008923972731666518) (lf 129757540335786) (lf 129757540335786)) (node (lf 125351036649483) (lf 10335485978) (lf 125351036649483) (lf 125351036649483)))))) (node (node (node (node (node (lf 548869) (lf 136348502523928) (lf 8191120068630932701216) (lf 548869)) (node (lf 12013854883) (lf 1116987273641295896) (lf 12013854883) (lf 12013854883)) (node (lf 127007486189767) (lf 864790092957876276) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175177957) (lf 1035945570495938646) (lf 16175177957) (lf 16175177957))) (node (node (lf 1269899) (lf 1008905279020367879) (lf 13289062470) (lf 1269899)) (node (lf 783720904639398026) (lf 1035951066443415576) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 9150485880549023481910) (lf 16040845519) (lf 16040845519)) (node (lf 25233924214) (lf 6494019600652427411464) (lf 25233924214) (lf 25233924214))) (node (node (lf 14161207443) (lf 105558217064455) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 7896107269240841109532) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882121) (lf 1035945568885194810) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162407) (lf 765688908372852748) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 1117010364392734806) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523358267) (lf 7379562415175108132908) (lf 8523358267) (lf 8523358267)) (node (lf 140752589668512) (lf 1116998269160849472) (lf 140752589668512) (lf 140752589668512)) (node (lf 3408231) (lf 693636811892932630) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597575) (lf 1008892087498440732) (lf 10738139168) (lf 1597575)) (node (lf 12148121765) (lf 100060658843672) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852101) (lf 8043744285419708792884) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080995317645164718) (lf 9150666047623862812768) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 385055) (lf 100059450884107) (lf 936857580050448454) (lf 385055)) (node (lf 103915728511117) (lf 8412490002516081475612) (lf 103915728511117) (lf 103915728511117)) (node (lf 1080987069898670280) (lf 8265123229802647207990) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17249018081) (lf 882780299661443080) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237015) (lf 1080969472745799744) (lf 1237015) (lf 1237015)) (node (lf 169328347742228) (lf 8412697168098940895260) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489244826) (lf 1117018059967332410) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244337) (lf 999876089399148556) (lf 3244337) (lf 3244337))) (node (node (lf 6375612447) (lf 1026943867054456843) (lf 6375612447) (lf 6375612447)) (node (lf 106115557105825) (lf 1008900880974053420) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859747) (lf 8265123239698251857992) (lf 1859747) (lf 1859747)) (node (lf 3375481) (lf 891813891356016662) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000343173) (lf 94561892663307) (lf 93469628776486) (lf 10000343173)) (node (lf 12282290339) (lf 8456192024) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 9150611980239078457396) (lf 1663051) (lf 1663051)) (node (lf 1153054011731607728) (lf 828743704423596040) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7600842271574581133446) (lf 1080963975187660854) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 9150395794262824747036) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 1035927978309894198) (lf 14430134419) (lf 14430134419)) (node (lf 3178761) (lf 6051198665889813790732) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768329) (lf 1035937874518523976) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957911) (lf 1116978477951549468) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364451415) (lf 900825487046672448) (lf 69825364451415) (lf 69825364451415)) (node (lf 3350935) (lf 7305604288900155785236) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 125352782102539) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624713411) (lf 1035922480751755308) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238163494748198) (lf 1035945568885194828) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 123154362793995) (lf 6051252716781923729434) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1237127) (lf 94567329153068) (lf 12349423658) (lf 1237127)) (node (lf 12416491657) (lf 117653516156952) (lf 12416491657) (lf 12416491657)) (node (lf 7449747535) (lf 1116992771199549494) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 6493947543058389352456) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 119856096297018) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 1008892084880883740) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151126) (lf 1008916274136809530) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227925) (lf 693631314334793740) (lf 3227925) (lf 3227925))) (node (node (lf 120407194837147) (lf 131948912148491) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526453) (lf 8264961094718503436332) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 8412697187890150195264) (lf 1843297) (lf 1843297)) (node (lf 3178833) (lf 936849887495585812) (lf 3178833) (lf 3178833))) (node (node (lf 1008894837821505680) (lf 963856087935844376) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15369576645) (lf 981883680853540916) (lf 15369576645) (lf 15369576645)) (node (lf 16040960203) (lf 126452293746764) (lf 16040960203) (lf 16040960203)) (node (lf 109955994812423) (lf 909828290133966874) (lf 109955994812423) (lf 109955994812423))))) (node (node (node (node (lf 286739) (lf 774704907143184412) (lf 891813892027105312) (lf 286739)) (node (lf 8338730055520019054755) (lf 864790088797028376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 8412616116499787612212) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826572574823) (lf 8855446081551400173658) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 42334217805837) (lf 1026919677798285323) (lf 122058139484248) (lf 42334217805837)) (node (lf 24741897609229) (lf 125352782102552) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 1008906378532192310) (lf 62127843418185) (lf 62127843418185)) (node (lf 17181909238) (lf 7305703361494888349704) (lf 17181909238) (lf 17181909238))) (node (node (lf 1220629) (lf 963875879145439239) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 9150485866255372320796) (lf 3959873587) (lf 3959873587)) (node (lf 53332287234073) (lf 1026940568519524410) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309863) (lf 7674638245168773726220) (lf 3309863) (lf 3309863))) (node (node (lf 103914654638229) (lf 1008926169741606923) (lf 103914654638229) (lf 103914654638229)) (node (lf 3959873567) (lf 8265006130714777223212) (lf 3959873567) (lf 3959873567)) (node (lf 6913040483) (lf 1026930672914759752) (lf 6913040483) (lf 6913040483)) (node (lf 3285391) (lf 720658409657204758) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 1035913685531148316) (lf 828755800930730020) (lf 1335443)) (node (lf 15369412773) (lf 1116992771199516696) (lf 15369412773) (lf 15369412773)) (node (lf 12101460473106039095364) (lf 9150548929844295155764) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 202317723713584) (lf 1035953267077333092) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1302673) (lf 900819990092513334) (lf 1071965570348023878) (lf 1302673)) (node (lf 8707655931444491223180) (lf 774704906270769180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8855446076609906933904) (lf 9150566945342316298294) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17248821441) (lf 8191246156226359771144) (lf 17248821441) (lf 17248821441))) (node (node (lf 84022336846697872777953286) (lf 1116998270033264704) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447573) (lf 981870489130188828) (lf 103916265447573) (lf 103916265447573)) (node (lf 745549) (lf 126452293746746) (lf 745549) (lf 745549)) (node (lf 3424565) (lf 130851279847436) (lf 3424565) (lf 3424565))) (node (node (lf 6375596055) (lf 1117015861950873696) (lf 6375596055) (lf 6375596055)) (node (lf 141300197630113) (lf 94566456328236) (lf 141300197630113) (lf 141300197630113)) (node (lf 1603336999258325028) (lf 8855446071655795523656) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473785) (lf 12349259798) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074117765) (lf 963864884028997643) (lf 12349390886) (lf 11074117765)) (node (lf 15503646887) (lf 1008911876090232856) (lf 15503646887) (lf 15503646887)) (node (lf 14698537163) (lf 1035926878798266420) (lf 14698537163) (lf 14698537163)) (node (lf 811059) (lf 8191020976244990836744) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 100064618856502) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 7379517370382741323804) (lf 16040468655) (lf 16040468655)) (node (lf 1720516) (lf 105558217064506) (lf 1720516) (lf 1720516)) (node (lf 3293449) (lf 828744804203675660) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233365) (lf 1117002667811340360) (lf 48930482233365) (lf 48930482233365)) (node (lf 828762948696850582) (lf 810742496027377708) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123710025195727) (lf 1026926274868248640) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522881) (lf 6051252713483388846100) (lf 3522881) (lf 3522881))) (node (node (lf 87046200935750735069642768) (lf 126452293746699) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161600707) (lf 819754092120686644) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 1026940568519524428) (lf 127008828350631) (lf 127008828350631)) (node (lf 94567060045848) (lf 7305631313796454940698) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 79791760533807327459983364) (lf 98965375107124) (lf 101166881636400) (lf 79791760533807327459983364)) (node (lf 96768164659336) (lf 136347495530520) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989319) (lf 8043645207327418089526) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 828750301493461000) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027202705) (lf 125351036928011) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607919) (lf 1116978477548388380) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804653068487) (lf 1117002666804314170) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293463) (lf 6272613637970259607564) (lf 3293463) (lf 3293463))) (node (node (lf 981870491076804746) (lf 136348770959436) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 3959775259) (lf 819749698637578284) (lf 3959775259) (lf 3959775259)) (node (lf 53332690018337) (lf 8486511185782886891584) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490139) (lf 7453376399873705295892) (lf 3490139) (lf 3490139))) (node (node (lf 1008911880453062800) (lf 1035913683047514136) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1026930679425286276) (lf 1080962874132086836) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040878283) (lf 8855419057754612645974) (lf 16040878283) (lf 16040878283)) (node (lf 9060319256) (lf 891797394520850458) (lf 9060319256) (lf 9060319256))))) (node (node (node (node (lf 1106053) (lf 85765799510027) (lf 12349341728) (lf 1106053)) (node (lf 55528894341157) (lf 1008905279020367896) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 963869282075770932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13503584177088541343790) (lf 1035947769519194202) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 95118293082253) (lf 1080962874132037643) (lf 7674737355146901635140) (lf 95118293082253)) (node (lf 1351104630041640972) (lf 6641602571436743295004) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553310987325458780586000) (lf 1116992771199696950) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17181909176) (lf 882806691161735176) (lf 17181909176) (lf 17181909176))) (node (node (lf 10182728842672787832836) (lf 981890280943468608) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12282388643) (lf 1026906483658948636) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 119855223881786) (lf 1794139) (lf 1794139)) (node (lf 3260715) (lf 909828289194442764) (lf 3260715) (lf 3260715))) (node (node (lf 846764701413228692) (lf 1080983764853276683) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8523276335) (lf 900814488574951468) (lf 8523276335) (lf 8523276335)) (node (lf 15504023779) (lf 109959619117128) (lf 15504023779) (lf 15504023779)) (node (lf 3441009) (lf 828753600967917590) (lf 3441009) (lf 3441009)))) (node (node (node (lf 872488965) (lf 1116978478823964700) (lf 792723700276658212) (lf 872488965)) (node (lf 125906229436549) (lf 5100748824) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614601) (lf 8855419039062914973748) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303419363505) (lf 1080990362862747750) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1433739) (lf 981884783653765174) (lf 999913472794493008) (lf 1433739)) (node (lf 1433647) (lf 7379508363183486566428) (lf 1433647) (lf 1433647)) (node (lf 5839151171) (lf 8855446061760190873654) (lf 5839151171) (lf 5839151171)) (node (lf 3195139) (lf 936823495189987336) (lf 3195139) (lf 3195139))) (node (node (lf 819742003734659206) (lf 109960223096904) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 846777897163571348) (lf 9150593952646429409308) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 630813) (lf 900825483691229248) (lf 630813) (lf 630813)) (node (lf 3359035) (lf 828744804740546580) (lf 3359035) (lf 3359035))) (node (node (lf 14966595743) (lf 123153758814219) (lf 14966595743) (lf 14966595743)) (node (lf 1153027620096835744) (lf 8265123224305089069100) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 129757741859012) (lf 9150611991234194735176) (lf 129757741859012) (lf 129757741859012)) (node (lf 3219847) (lf 8781541974282720559126) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 1008900883591462956) (lf 11140792358) (lf 13221798021)) (node (lf 11879637157) (lf 1116998268757737496) (lf 11879637157) (lf 11879637157)) (node (lf 5436448837) (lf 900819985864540214) (lf 5436448837) (lf 5436448837)) (node (lf 2023635) (lf 6051207670890045292552) (lf 2023635) (lf 2023635))) (node (node (lf 3288604689) (lf 105557411708939) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 8412535038512355262492) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1026926274868150330) (lf 1761367) (lf 1761367)) (node (lf 3260685) (lf 6051225687487578062860) (lf 3260685) (lf 3260685))) (node (node (lf 10330573011789929414664) (lf 117656804573260) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1107986675685179542) (lf 8855247897879028072492) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610245099727) (lf 105561572606016) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260743) (lf 720657310145576980) (lf 3260743) (lf 3260743))) (node (node (lf 106113677910173) (lf 136348502573176) (lf 106113677910173) (lf 106113677910173)) (node (lf 8338874188302428700867) (lf 8043600170231632674868) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 1026943867054456908) (lf 135805189808295) (lf 135805189808295)) (node (lf 98965375057944) (lf 6493992588950267789338) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 13490069641) (lf 900818890580885556) (lf 11811881008) (lf 13490069641)) (node (lf 1400875) (lf 1026938369496236056) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 8855301946572114755638) (lf 14027448519) (lf 14027448519)) (node (lf 16712130775) (lf 8191075019440519381000) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 131948912001035) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 7896071240443822080028) (lf 106114751766673) (lf 106114751766673)) (node (lf 999917328870719638) (lf 123151745384506) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244315) (lf 8781370831999322030092) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236557) (lf 981902375571374166) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559197) (lf 963864884029112364) (lf 12953559197) (lf 12953559197)) (node (lf 53332287299617) (lf 8486529200181396406336) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490145) (lf 909808494495481876) (lf 3490145) (lf 3490145))) (node (node (lf 2886000675) (lf 819749693805658136) (lf 2886000675) (lf 2886000675)) (node (lf 56630687883331) (lf 864790089602433076) (lf 56630687883331) (lf 56630687883331)) (node (lf 130857723248842) (lf 8486511197877514797142) (lf 130857723248842) (lf 130857723248842)) (node (lf 123154362794008) (lf 8191291202118238208026) (lf 123154362794008) (lf 123154362794008))))) (node (node (node (node (lf 1597573) (lf 85771235721244) (lf 936836689329520672) (lf 1597573)) (node (lf 15369281699) (lf 98964502642712) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 1035926877187440692) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194287) (lf 9150612004428334268512) (lf 16175194287) (lf 16175194287))) (node (node (lf 774698310208405636) (lf 1116991672963498036) (lf 114362363281476) (lf 774698310208405636)) (node (lf 95119232770189) (lf 7379472334386467536924) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353737) (lf 8412679167994082541622) (lf 132506252353737) (lf 132506252353737)) (node (lf 17181802684) (lf 999900281473581064) (lf 17181802684) (lf 17181802684))) (node (node (lf 10537312389) (lf 1026926277217255488) (lf 10537312389) (lf 10537312389)) (node (lf 29140480991253) (lf 8043744272225569259548) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066907) (lf 1117015860944044090) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457325) (lf 108861046964236) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 119855828156506) (lf 1302559) (lf 1302559)) (node (lf 4362477601) (lf 8855337969871575646252) (lf 4362477601) (lf 4362477601)) (node (lf 1892579) (lf 8486466154184659615816) (lf 1892579) (lf 1892579)) (node (lf 3539313) (lf 765694405930991638) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2483134469) (lf 810742500255236140) (lf 12349374500) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 125351036928024) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 936859236700815496) (lf 8855446060660679245876) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1153054011731837136) (lf 76974940848136) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1695879) (lf 1026920779927552054) (lf 8781650092559614853200) (lf 1695879)) (node (lf 7449485359) (lf 8264952078723155656732) (lf 7449485359) (lf 7449485359)) (node (lf 1728707) (lf 9150611981338590085174) (lf 1728707) (lf 1728707)) (node (lf 3318163) (lf 1071931485487562760) (lf 3318163) (lf 3318163))) (node (node (lf 7896026205551422750854) (lf 981894678989979720) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 1026906485403975708) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 8412616123096857378880) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506491) (lf 8191029990041315360788) (lf 3506491) (lf 3506491))) (node (node (lf 999887088878043286) (lf 1117018060974129252) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4765294659) (lf 9150593961442522431532) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1080973870188331080) (lf 1892455) (lf 1892455)) (node (lf 3408255) (lf 10067050518) (lf 3408255) (lf 3408255)))) (node (node (node (lf 188423) (lf 1116987273641295883) (lf 96768432144426) (lf 188423)) (node (lf 11879637129) (lf 1008916274136809496) (lf 11879637129) (lf 11879637129)) (node (lf 12248998395249496195084) (lf 1008906378532044854) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1728691) (lf 7305586267904576503816) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 9328754746) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672337) (lf 900805692213379100) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 105561572507706) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244303) (lf 828747003226963980) (lf 3244303) (lf 3244303))) (node (node (lf 85231410240267290920763402) (lf 123154631229516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136901614297269) (lf 7084369473998944649260) (lf 136901614297269) (lf 136901614297269)) (node (lf 1008928926708973726) (lf 8855401031261475225664) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3424585) (lf 6494019607249497178132) (lf 3424585) (lf 3424585))) (node (node (lf 123705863938193) (lf 810733698323546136) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505183301) (lf 819754096684089396) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108012517094375590) (lf 1035953265466703948) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3892510731) (lf 7674611231267590848538) (lf 3892510731) (lf 3892510731)))) (node (node (node (lf 221195) (lf 98965375254580) (lf 13154844740) (lf 221195)) (node (lf 10994520702000933650442) (lf 117656200593432) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966972619) (lf 8043681236124437119030) (lf 14966972619) (lf 14966972619)) (node (lf 16577650871) (lf 6494001586253917896712) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 9060728890) (lf 12013707411) (lf 12013707411)) (node (lf 16174686353) (lf 8486367050803601473564) (lf 16174686353) (lf 16174686353)) (node (lf 9076798001593970114710) (lf 136347495530554) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211553) (lf 828753600296828940) (lf 3211553) (lf 3211553))) (node (node (lf 1946329101) (lf 1026938371845161046) (lf 1946329101) (lf 1946329101)) (node (lf 864795044384964764) (lf 1035922479140782124) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345490593) (lf 9150620994035402981440) (lf 141302345490593) (lf 141302345490593)) (node (lf 3424613) (lf 9932832788) (lf 3424613) (lf 3424613))) (node (node (lf 11476967587) (lf 94563100622872) (lf 11476967587) (lf 11476967587)) (node (lf 113812943986883) (lf 8412580087702768582708) (lf 113812943986883) (lf 113812943986883)) (node (lf 130857051963562) (lf 8486529212276024311894) (lf 130857051963562) (lf 130857051963562)) (node (lf 125353654517784) (lf 8781650062872800903194) (lf 125353654517784) (lf 125353654517784)))))))
set_option maxRecDepth 524288 in
private def p30978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9437347518f6a45ea359c7b50d651d3e3a8874e8e671d4439947218ea21c823bbc7790eed1dbe3bc876e8ec71de43b147818f361e2a3b0c79b0ec11dce3cd87808ca71ef432947718f7a1e123a3c7470f211c0e3c787028d771edc35d46b78f6e1ada329c7a10ca514e63b885388d771dcc29c40158d76005235cc6b900291ade35b80148d671acc00a515780c2455a8b3c0f900be459a8efc33100a604928eec6750d1d476e33b8692a23f014c88f512181124482229c08b08a5028e04280a284ab01a412a428781120a1a872c08921c910460358410826f019c09b413d80ce04f209fc067027d01e603280788137021404d40a1810a028209dc067027504e60338138a1af021c86b416d810e05b20b5c08702d505be043816e882701ac209441580d61052207c06b081d476633a9136a20f0f3488350cf80d2433a04ec18d0139475e0a981cea3ab06d4386c0670e19474e2d28034a3a31ac434f51cf852e4736398871f8f361c7a8c3c0d3230d472e1ba82aca3931a9c8e3c6770d1d471602280dd22d1027604280df0139105e0358416a38706dc2b251c18ac2158c3bac4c30a551d0e07684aa87731dd43a143b187721a6c1d8470f80fa0334148803f01211af600a86bd0e1d46fe04381bb236546f607e8034a377102427d50ef809643ba8dcc0cd22a908fe030823ea36f011406e916ea36b03bc23b80c6a36703bc23c80c6a3632b2c1c48adca35f0bac06351ad85da031a8d5c49f0c911d4e3a986c68f0f170c3d18786a2af0b048ab51a981120b2c063517181d6079a054c0a922e204c28d3c069059a031a367c3430d9d0e6e350839a8db702a436d87b50d8e01c28bdc6db01511b8e371823e8f471ee43d18652a2bf0e4466947278d961c9a377c14701a20aec367c05d0d9e1dd4387823d001e00148af46cf80ba1b3c377917a8e831e3c3a05163802a02a48b186b68e331dd438c51a3835601fc8d151a583fe0ac23adc7470eb5468e1cc815f0e861dd437d46dd8dba02a28d0c2cf0c7d1d2e3a583a0a33f1b2c36a427b86de09ea8cec08104f51ce63dc87388db31c643ba86d8a2ff021407082a322fd1d2e3d5874a8d7b1dd435e519b8cca1a1a3d5c7ad0f5546661848322a32f0c8c8cac10f09a1464e8a08320a32307841db518f86120c828b6c0df22d9463623d80c68d6b037435a514f815e02d48a7470b8f4a1c2a8c5c7010d971e94365518780c2461a39bc7bd0e6d46261909177a2821a1a389c71322ee0b92886c0472219461e01c806ca30b450c34346d38f6e1b4a391c72305c9027e042809ea307436c3bd518187b2133a8bfc04f01351c1e38487b70e251afe0f083ba813f038c04f46b5810a011404d40078e0e1c3c35a86bf0d8e1d6400346df8dbe02a2003c00700e11d563d28754a2fb03e4370517b80da000c097517981220b8c36991778f6e1c928bac08b22e711d406346e18dc202a2375c7a50dd545c637587a50dbd1b86370910b025d1ca635f8728800f001c1fc516f810a027a8b6c085031a453a374c7b50dd1454e03680a922a61b1a37cc78f0df145ae21983eea2d3021404e515da2ba1c1a8b3c1a9025d45963da87068deb1edc37a47538f6a1d4a8b1c7b70db9458637e81ce8e1b03ec09b46ed8dda1e3c386515f825e01b4374915d8f6a1b1a372c6ff0f6e1b928adc6bf0e1d45660f085888dc71c3c05486bf0dc505c60438170a2af07dc11e4171820605c28aac2e30e4702a439191538f6a1b6a8a8c3c70b6d453e026809a8f330d9434846c18d821e628a6c3e7099d4476117911ca297021c0b8514989061592896c4830b0508268968736840f081c10486608f770fc42c685e28d8b1b143dd5147861245163449143864645063d4872d8f721cb23b4c7690d8b1b143d38688a27f19cc1fa84e4a27b0c4419b513b821e0c8a89cc6790d520d8c34951378d4a1a3a89ac6650d1144ce1008034a26312ec897c12109a11cd63de8734a25b1ef4395512b860e0c8a379c6a906d61a4a361c6c30de544a60f0858a8e5f1ef43b443018f5a1cba177c30105de031a893c12d09cd072617081c90741449632a91238d4e1a3a258c6a30c5a1eec3de8792894f129c05984b0a24307fc14e8286a23f0cb407f8124a1f70f3487d511d86ce446e1b98334a23303ec09251178d4e1a5a88ac3750d3d444e05980c303cd44462108eb0a21f01ac208867b081d443603280e500f1442e3c786eca21302e405f803484030804101866089ef19ec27b806b08fa1042883c06b08fa103a882c6770ab53dce7be8f3f09be3dca881c6a90d2d07be33a869483d307bc05781e8a20303ac18150ff892e1d4c3da8766a1fb0b3c31350fb811611f422944fd89fa195c27b50f98b021a7a87bc57b0d3d43d6357869ea1e713e427b867b0abd43b604583c721d9157e23b806b08660f14208455b8abe030c2ad50f1836e15f423c8560a1df0194074843900f143b623a8452846f08dc1128034a1d719ac2888688a1d30df434f50e786ee1a7a872c205050d438e34385ad21c31ea43bec7b90ef9437e32f865703720d4a86ec4990942031a86dc7bd0f754366334850b0d11435e085816ca1ab19ac34450d3897e130401a50d185ba18c2867c20505a20952866d0cd18fa143464e50cd8a06141c64050cb85ba0a4a864c48f0926376a863c3f5085d) (ReplayFast.packedGroup 6 0x4b647ac834304b23d6a763cedb1f0a3f6c1a182911fb209647ea4811902220524c9c28901160064044802b11a73bbc7eb882ba3f208e2408c39110751ffe014801906ce049496387ff0f9a20441b787cd00520064092808910563d4479a81491ec520ae3e6808910563e2c0a29004905705040a78f9e9023022c04491f910220a2400c802b010e08e441582171e823f1c0a08f828fff00a400c8367024a0a24963808b010a0224015808711a6264c7628f451d9a3b540a087d723f208e43ff82171dad264e1b3815d25ae22140ae802900320494144808b010a022401587f523f2044c11c8993042e3d3c0bb8ec69e8b0a34147817b1f96098c7e34ec5810a021c762828d051e3d141318f40918b19ac33388c49e0702140448f0302f23d7a96fc7a90e5a463a777c085010e0a3c1458edc91a702244698eef02ee05e47a84eef91a602140448ec902ea3bba96ec1e103314b6e087819aa5b33cd41b78f30926b24d447e52d78116021c96b4fd7810a02240438ed71faa0a347eb4935926a233296bc4bd0a554b561bb80850112021c15583a903314b4e17882aaa59f0de496752d18d8218b27a1c609056124d61c889da91a7021404480871db63f240bd8f42915b24d44698387115924d61c0839112694b3e11382b2a59b47fc2fd52cb8116021c3ba52c9810a021c0cc52c7805202d409b52c587ce4852961c53111cd4b0633b92bf8d521a4a95ec53f11cd4aee105820d0cc14ae604f837d22d14ade2b180af09594ad607784aca56701840f986b2a56303e4054446b810611ac3a852af858a06c436f52ad81d64aae0db80c6a553121420a52a785960a6c952c1ff050d4a8e86992888093012403c52a1a186415c2e090aca53f16c4870868689df131427783d10cc14a762008034a527019c949529b8c5e4a6636087aea52f12ec27d529588a617fa949c06b09f94676146919c9f6310b42148fb0a33b024436c919ca5230f14267528f835203e40af528d8afa12a2364c6b70d9102a602f80a8a517015c01a52898b424a1e33e8660a50b120c20a526588fa4992941c31106f60cda154c2a901c245ba940c48721f949fe2c785aca4fb171493dc7710ef549e61b59102a4ef089c19a52758d521a7a939c4c30a4d49c607e816aa4df196c2db526d897a133a935c2d3224149a6300869ea4cf038c2565265879a1042931c657099d4986352869ea4bf181c324525d8e361e5292dc68f0caa16e292cc7330641259632785aa8a37151c28d437186e225924cac4bd09a50dc61b8852f132a495e25e84d0a4ab19fc1a952538d5a0bf432052518976134a927c3e709a949361b9822f0679492e3578582939f1aac34f49ab8d56127c2c5492589761342479c3730d3d224e1888338905b0dcc19b4371905a043c090889312ca14cc4d588f306e21cee39d83012331230e2cc85f686e3273c03f808106e20e4418488c3070e224c492835b06f61abc924c1e10769491e356869ea48b0f642d55243823e134a920c59d0b3600d291fc4bd0a4948f62c4923983be0764063482da47220b291dc0eb03c948e629b8964a46f048419d523585ba0a52919c22f066948c62cc85b8a45f0c241b8515b85e20eca3acc479094a031a005c0610eb21d548ad86df001608fa236c08308da1d423a9c0e300a245a20f5c0ed03d50fe61fc875300e148b62cf85f68aaf155c2618524a45706e4081816aa1af147c86b5229821205aa913c4c30a9a1492912c0fd036606040b551f98c0647e2911c6c700e14886028916ea3a7169c8e945cb8b961744330521f83ee0b041b7827f0e2a1c2c1a19156a43b0bc48b7521b87a20f3c330521986f60cd290bc3af074e1a7a90ac4bb099d484e1888334a423120c20b520f809a45ba906c57d03d9482e1d1869ea4130e4452c519f806e10a422c806f233e024a903c1bd026d458600b91688dd31ba48b052058b3216da31ec0c103c918ee31e863b0d3d480e2c785aea403031425441eb8afa07aa151c0e1009e0a8c8b751ff8c4e47f62cf85fca3f71874063413f81f604fa8fcc5990bf947de2cf85dea3eb18042fe51f3a316073a8f8c483081d1ed614787b4a3df116404951ed82f2045a376c477081d090e3768242a3d700cc1f751e9805e08e28f3c5fd0b32169c11c51e5878a105a8f1c52d02c147861008238a2bb45748ab51b58d9601c28bdc485078a10421e0c3c10b550efe1df83f8855f163c87142ab855e1a7415551798c0a0ab2389c2b90e2609f28b3c0df22dd44460178105066e08e23dec6cb00d91ee61e283ee8f6f181415847b5807e07d404886d904f91eb607681e687930f2c1e486608f4b1a9434b478b819a00fc148878a8f4303b4254479b86ae04e23c8c0fb23bd1e3e0a39166813b013404e43578cfe0d421a7c34f0cb20d5a3c5c07d22f11b8e03086e2800f018c00344f789ee13e213dc08104f51e2603591b48ddf068c3774785885a4442038c05d00e101b602e806c80df0174037415f80fe057a11ec0610479025603e809484fb020413e416180fe05821fcc06307f1024603e809087fb018c1fe43fb80c60fea0b1c07f02c50906030824084870184121413180be04c2097c05f025d024e03e809284ff020413f477f8f5a1e223afc7ad0ebd1de63d6877e8ecb1ee43b2471b8f721c6a35cc7a50d711db63d2876c8dcf)) (q (ReplayFast.packedGroup 6 0x1064969446d858e11b27e7c0ad22c13bce97f8fcf02f23bca97fc17b02ea3b8297ed2ff085a4bf403590aca60f194432684e4a60b051c79e53038cca1a8a97fc36325fe4c06286850f100d4bfe97e806500d63ab297ec42308424bee0328ebca5f3009c00b860707dd4bde05d802322954bd642e889b042e26fa979c72d06414bc62c785aa8fb71f6c34552ef842e16c296dc0bb015a07b496d4e99a0f63a62976c36524d50fe6009800507f14bae30385b6a5b7019c03292daa0f7108c214907aa5cb182c34f52e380d6019422150c592f249fa393c06b00ca3afc2e08eac85cb1c9c1724363a5ca0d8a828c0bf017601ac033856325c615827e1cfc320a225ec287893aa0a3141428489409f871fdc3f485010fe13abe0358067252d0d8e975836b00d23f0c82a80671f7a0d8c73192eb017602b40f69025028e0d947574fc3a0a2019c7e1505186c6137c731814b25d60d94035806920a23abe1a187d89cc701ac03380651d76398c26f8eae86c7019c03584fd25d625ec97692ef06c624443f880bb015a01940e581ed1ced0d8e1b190c511694bbe975836b00ce01ac27e897b12224bbc3f880bb015a019c0e581ed1f214bbe033806b09fa24444bd80bb015a07b43f881cb02964092976c06700d613f4034806520aa3a0c7cd814b0fe14bae9729092a5d319b4973c60f09614b9605f80bb00d6019c2b185610cee4b8e26184faa5c33a740a48e5ca5b74b6496d8e4700ce019496ec1411cb94b6e03392d900ca39ba96cd2d9028e053479b52d99ea6050c7c652d5828e4052969c0bf015a12a2862c06700ca0d0c7315059a0b242c42e090c4a57f14b43f9526b80d2019c1a7525985ae09ba907c9410fd2072c482500f80d6019c0328fa71d32051c80751fd8b2e177a11fc5f30bea1762003c007047d46ee0f982c7047d011602280dd00f1467600f8027005a00cc8c8d0d309a544568848410a1d7167c2ff50058c46167c2ec4719878e114a28fc51f2295003e1b7828d0e32057c001800f20091c6637d86f90e321b5c13d800501210e6e0d882c90735401615c919c9fb703fc00e831302493f6629090fa8c8f015422183ee8c87190c34c86469faf061c9384fd587da014c2dd4fcb831249c27e3c37d033206747d0c0fd22953e2e3d4877d0b553e1633386849f0712ec7b1c67f0cc13d7e35791148f3319e43cc43258c9e0c927adc67f09f13d661ef85aa9ea33d443b985ad0c96193c343914106493d4639887af064a3d3e32686869e8b12f42be8527244a495a7a1c69d0d3246427a0c69d0332483c0cb4f3b8b3247e493585f69e6b165c2db4f038cfe13d21f5c315023a0cea1f1c3e307d600d2777c05101453b5e045808923f93b261d98ec585ae18ba4dcc7790f2d25f633a92be92f349643c148cd8e5a0c9245bc08501124b4a459c15d010a02241788227055522a6113833c90a30f9c220415d82ba22a447688d3103214c442848a98a5a214696b88e69087419c78d828d20e1203639784e682bb1f4c40686af02ba1a4c408c0b9016e022c04486550cea203a0aec80d11a620443e98861106e0214043896f011e4b5c0ae899a901b2044406884282bb057476f484393664b5c296899a90470a44782480d8fa6203435480b9016a022404392d723b615747f5836f20c9203604580870a7614a43e986a9101a208c349482b891e18b2411c67712f225f429f898c901b203429d8823102b022c0438528901b205426b87d3258e02e405a85630112021c7f5839106de20340968fa09047208c4c885411345208e29e8547137120564158811119a1f4c42888d3102a0574411884290a31aa43e9808b010e22dc29586570d25208e042808711663b7a408c81110a2208c96b8ed490474b5c40fc8230a5e207a428c8d310a222ea42cc6070d3d214633588d306ee0214043819b021e04844469177233120fe3569268902314d440892d7107e14b4411483fa5ae021404383770336043c090852d0fea22143ed90ea901f17f42ff86010c4d1f6e3d4872d23311f4e96387db11523b2442192d710aa1f4c469852d10b11f4e96b885506ce20fc3e98087101e3b14089815d1e6204b449288509d930bc47644ed58a6e14c44ad4ec986ea24d604280890f6d23963b9873091530dac49a88a90cd623943d4868691cb1f6c424836b126a22a447288190e5a3b22766c375010a022417c8f429d930d9c3f0886f1d8f0c1c08983229d8b00a400c899386ce0492472c8d325aa23b410888e5021e0cc44378307064a1ccc3d990eb0fc123961ba87ff810a021c0cd47db86d624d496387db0ffe22a2469c377010a021c96e486b8cf646ea3ffc66b011600a400c808906ce1f8443783070ffe049440c811306461cac39792d711ce2494472850b025a12d42738f351e76146476247ff90de0c1c3f08085010e0ddc96481e111da43ac3d4872d25b60c8a3edc7ff0fb520ae45d8811a5ae14b445b47ff86ce0ddc96483a90ffe021404488111e160a4482f481186ce0ddc96483a90ffe0224819808b01120a2400c802b10551ffe1b789928fb70d9c14492c701160064044802b0ffe0ea440887db06de234a3edc3a900520064092808501123b1c43587db02263b24459c08f11653b1e0148019024a021404480871d8e05747818ed51d920a447664ed5a5ae1fd408988849d9b) (ReplayFast.packedGroup 6 0x49f60dd9270a41719841e491f38b4600d2362c6650d891bb61e286ec8f1f042c291914a8dd306a40a386e90f1d47b623f85210ac146ee1be91878d564c921a6c08b00ce0d341a582070cc20f5401a4fcf878e133a1a3c0fb068e04da7c5c1fd04a93bce2c7927f0c1e49f2773c6670b1e39c67c58686815302ec056818103cd000e0338003015239c42128fbe9ce3019c0328e648d8b1b14351446b8a2e15720d7c61b0bb9000e05492b108d602a420f8425214602a4001846b1ce2106421281af204e043c0a191bb021e06543e5817b02ea3b9a738ce71015211ac00181430afa4a4c3f884e3015210948604e7181524c2c235c0a925f6000c0a284df23d9073e08784d4835f4cbc05f80ad002e12a425592b9139d02a6738806b261239c4001806b015241cc77981cf000639c47e7814301a6043c20c80bf015a01ac034805b1f8611ac82990a50576461c363928d035e42c2235d25721d906be0d7846a9f9f01ac0338fb49de739c40358fca8ed314c43f942a785ba0e82054c2a7083201ac0548fc2854f01ac0878419004e005c7e583ef09a2196c13185b88323064434f41cf80d640740e782a689cb19a43b484e49ca3034472841cf834a106405f80ad095239c4001814d01a200e40e787bd8f7a1c020e7c5671ce2000c0a680d1017601ac01181cf02e63f3c0b58ef29f9f05cc7e751ed821e24943f851bba4ae4bda8b0c03d23d91bde08b86e70ded40661ec89949eff195c2684e5f80d601a433d85de9ca3051c8f9806c9c970eac905498183e608f23e2c60f0b851b3e989842e801319a43444003854e019c72586cf084a3efc20c80091302392c72891610d9e107c21287c50a764a4c8518f7f20ee4cbc72f800321f2051c81347c580d2415a367c06b00d2414c03580671f6a260403590730012392c72891610a76106403586cf0296051c7b890191cbe02a487c46cf8576392c0698009035e1b3a054d32f1f95000e237805b035e138c3e280d305761d4405486c7000601b2728d2fd1c970194750916100ca3af4004853b1ca2397c949841926524cbc73890f91c9539c603580651d61397e34d8e850b0d39460328e509c9f1abc34f83a50b0d260603289811ca2260472784251efd260600491bb054e01ac4c093090d3614ec20c80bf015a3a142c384a893031a6c29d9293083202fc056806b00ce01949868e850b0e12bc31c89811d5a397c73884dd0ade25ea4c0c06900d6177429d929300ce01949888e611d021c9c2718980a623019426d897b0ade39e2986c0651d414bf60359308a1174bf4212842321154bf6841842d210146ee8dd82a6a563019499992b0a377106405f80ad0c7612aa725c06700ca39e47258e649f97426c21590ac8eab107c21290a2854f01ac03282a70f0a1d549938eaa8eab109475c42a7a5f64cc49934009a5fa1d5498680092622108c21293352172106420f8425263e01ac851932f0d3e4cec98480bd017602b403480670746098c822902720ae3efc01d80d1028e068c03686c70d9a459438181cf054e0c0c31c90c30b8246ea153c2a71f963ca40bb8ffca66b0024988842508461d54986931f266a4cf48458e850b154cf63aa930d00124c442129335267601a4033902720ae3efc83b932b81a2051c0d1932aa67715f4742908ea673085c193933791ca16c299ad31f2666109420f84190d3e4cbc8515333884a4cc621190b8a623002403593111f854cae15d86cea6230024986932b0afa01ac80e806700d63ed40d1814701a201a49889052a65f02fc05692f909554cb64e982dd12554cae03590b0a63f01ac98f93270af642c2993c06b1f854c7e2118425218215ec85c400980d601940048eb100ca4ac675e806508423ae2742c023002e0cbc0c7812480134c343aa931f083215ec00480ad017e12ac03293271c7d002603480651d0a4bec035806526523ac420c80ad017e12ac97c90f700fa15f4033806500b6399473c84df0292068c06592b10c723b0c16384710b820022958c0650afa39e40338e6502923a54958932b1d1a0a343e7532b817a009414352b180ca15f473c80cb00ce39940a484df01760df47e58e6d256205dc876854d10414ca6035806500233ac420e8ea8801302a4004801107f94c9e05680172572027c992c6090d3d4ac6034806700ca39947428e791d6a39b426f82bb0346020c23492b0a64719ac990d17722553a1e1478e86a63f0194760531da28e1f7298dc32f0d3d4c36986931b2617108c985531b80ca3af497e8363135e144c3fb53198f521cb4895530d883202fc056806b00ca12a498c930d1f863aaa98cc419017e02b4254806b00ca3f0c756530d80d601943c24fc3a15210b485647558eaa393e0358f748eab1d5421289251efa02fc05d92570ac91d5649280651c9e10643aa8fc31c991d5603280671c821d547228e4b1c994c06290871883f707ec0fc86529c97052426f87f08eab15f472684211c9500263ab875522161b7c0048130a5fb159c986836325fa4c0420c806525a63ada98bc5970b714c5632d865509f54c4e3b187b0a6230b14367530f8cf63aba985c419017e02b4212930aa61b4bf49868419017e02b403584a921514c362128419017e02b497e930b895242e22f0c72d064d17762f086550bb9454e01b9152a613424497fc425210d41f620f907ca2c3))) (q (q (ReplayFast.packedGroup 6 0x1de418083270642043c327947909a5523e1ec84d4a39f0c1c8e7548d843a08b401a548b8cfa093c2d084030bbd5226204843aa90f1c6c3a45485898a16849eb472381b618ac15f8722a90716342d75481994e0e24709547f842e51b2a3ec05323d125f61b5897ca8f714cc5d2547987b216ba6f7c53f0a8237ba8e7c217239d29ce29f854114e551de39686f0a8eb0c0c13743ff87fe0f5aa39c121033951c623f855ca8df23942d7546d860e4312a35d21b082d51a60598562a8cf1b043a65465818612a211bc4c5046d518e083813aa8c303b40f6945f818612b2a2ec4c50cc1516e8b3945980a2066aa2bc3650d2951563368d9ea8a70b7431754518c1e18ba7c2d40d25323e12a27c4090885513612485dea88f19f4a23544b8c1a14ec98154498c0e16f2a23c4090bbd1be60e583a0802b1be400a5167832e459c0cd52878b2e4a1aa22c2310b79473e8e78320a887475487954418cce313aa1fc47f0ac550f600187e8a87742e48138571218150e620785dca86f19943358667198d50d60019433926e14cc4a054318a1a2842a17c49109263022a16c513181950ae117833aa85314cc612542782421352937c4cf0d3249ba613cc27187214f46184c278a8214fc6134a15942a285c2858c28a84b0ed413183b6942b14442818a14a7e74fcc299852d1831297628885030a1a2972964c0ab016a07b49644a5f94be142c2898d9a94bf297c2838a74a0eb15c483a54238d1219ac3348c6ca65b4cb442e54218a6614b4646541f8cd219ac64e541d8a6637b2a0dc665228945f602f917ca83307041d852e78cca4b9aa0bc67d049e165c2ed513b8966194489d54158c0e4982968c7af091e4b42a09c59d0b2e4452a08c5472605503e94d919aa81b183c316540b8bbe176c242840ea27744ec2695409994e14bc6475407a5de26e48685405842e1994a015141a2820c9aa01d19b25e7438c3d4864f25e525e63268978a803013404d53ff84360aca9fec5330a5a373a9fdd3fb0a5e14b46ed53fb9c2214cc6e953f98cfa168c33053f78a8e14fc6fd53f5a7ea38442988b36a7eb14b429a8b2ca7e7306c619c52f18654f8632d865727c14fc69f88abf0a6230ca9f8c52d0a6a2af29f5d3eb0a5a4fbe2998dd4a7db0c1c8a253eb9bba14bc70953e9a7d235342978d64a7d314b42998d4aa7cf0f4c26753e5a1a6133a9f1caf90a5a2bea9f0c2510bc543868708684a7bf0f1c9eec05507dd4f6e25e84cf078e0fbc02a84d0a7b3167410f85b8967b2cf429b8de0a7af19ec33053698c9a4da29ead3d5163614cc59b53d58a6e14d46ed53d3a7a244aa6ebcdd70a6614d458b53d1821e495a9e7d3cb279b353429b8afaa79714cc29a8af49baf375c29b8b30a7934f246ee853716714f26299853516394f1e71085331bc54f0e9e193c5983614dc55f53c38a6614d455c53c1983a14dc56053bf897a4ef602b93bb80a6134a9dcc60707a94ede5b78bb5025a28229dac7a9022617829d9c5410d454ec61fa850727621a223b8c7710f4d4ec63d787810b854ebe2c7866721c54eb617e83b2a757239419351a1a34219229d4c67d06a94e9e33b9136a71b19f49c65193842e43568c990d4a74b1a943cc51ad85fe46b29d1c67b081213d29d0c2170b1e0c1c4bc85aea73f199c343539d809e028a9cdc30706414e66352863ea72f084498b5395842e0c9a9c9c49f0c7d4e4612785e2a71f11d42c1538d849e177a9c5c6691ac54dc624f9370a71308ac1565193860e464a9c3c21b05594e16178807904dd4d661ba9358a6cb4d9434453838116434c26784d1078e046c01a5141a2821a2a99ec08b006a049499e51bd8116133c26883c723794e061b0834ea4eb0dd493a537f81fa04929bed2250b0d4dee0018952a6f3000c4a75377800624129bac6a70d3d4dce26280348e971d2c34453718d56160a9b7c2f5056945468cc914123350f561ea9150a6db08340ff85b8a6af4d9c3e0d3570f814dae32d865509e94da68c9868aa6930bc49a453678cda183c35153658bc21ea29b1c4c70cc14d863558588a6bf0bdc15a535d818207b2104d22f0412463a9adc3871a4d4d6617882b4a6334c6486a4235846a16ea9abc7ab23354d560d980c6a6a729341fa8a5290ef000c43b5351845616f29a7c22b0b714d363d48684a6970bc41d8534984560ad29a3c4930c614d1621a826ea6870bcc15a52b78cca19ac5ef400f857a003a888c0fb22211ba606886e88f8b19b43e252af80c24aba8ebc0d123ad458623c92b69f9703dc8b047558eaa3f2a79dc69d1e7547be06791ee8a3712d428d51ab8d5646aa8cfc0cf233d09ee161827aa3db06ec8f65341836a04e20f5c1b703d54cfe3039230a49b0d9c92648c38c06230a085c1bb0215439635391daa1af06ec86b42d185a243924acc52d0a66256298fc629263d4cf61e384d2a6774cd447740078b82001a99ac07f010248ba999c48726630b4c0635329842e0a5a993c10f064d4c7e3008966a627222c299887ca62312f48c085aaa61b133c985c6570d1d4c2632e85dea5fb166430185b8a5f718c494c868aa5ef034c00352b98cbe0d521fcc0e30141001e1fc8006a29319cc334866f1c713f0e07780eb0b091e162cb85d88a3f147c75c87851d79147e9998fc289db13b48a4410b8216147a958c1f3058a08f2946c4bd0a4d) (ReplayFast.packedGroup 6 0x183c0a38ec2919b050c0a08e78904f08448a047c78612194a378c72d061244ec329465187b2122421e455d8fee04b445c446f80764acc9114341aaf226bc035806706823ecc28587f6868355fc7cc9579135e135c03380650fee142c1a08f8f0e8a11bc1b3891b03860484413446f80ce0194abc89af0fee142c73084d71f3255fc1a08f8f01a239d400186690f8e222486c914526ca1e9c328803b0e5e01c427386cb08dd0d0603380651cc21fdc00187c7017e02ec05681ed03ce0e741b383610752222445c8fa506820b1406986f11e7a00e403892570d9615747de846f88de4aba378c1730382043c0c681551da21bc43c588ccaaff019c26b80bf01763eac26d85631f593e6603380692af226bc3fb850b1f311b263648070aaf355e497688b8aaf355e41b1853b252625ecabec12d0fed55e6976957906d6246c45c957b871226d2abcc0671f5d55de1f392eaaaeb01ac03480670cfa54ec32e8358aae70b5c1d9557180d601a42ee52b18c0e0f9c79a46bd83e61af4958534986ea4d22779c66d1de54176300905ca2b31abc8ac534181f64d02951c03325451b8602f86e085ef0bd4113827485d30bdc17480c6aadf011c03c527786f249daab6c5b727b20f8aab5c3790d3d55a6076918caacf181c2dc5565a32a4662ab1c3092ac3044c8a2555f859e4ab2aaecf691d3a050c7d5535f812e4d7aaadc5f905a2178aaacc087011614aaaabc7551d79555609984fb2a3e13e2aa9c69b0c9155461a9825906b1543ea84950e821b195c32c810c8e8f181c3a3822b2461551e2cb93b98cfa093ca0552d38b360f942db400f819a003a923c38717c51d1e303920507ca554c96987470c0e1aac324849d0c82491c9ec85992a1a551c9dc52d3aaa61d1c30393d92aa21a6c32086490b3254349699382aaa3181c92392c92aa1554e30383ed2889554630385990b6e16e41f283ed043e4deca7b554f8cba19541a9554d848e083aaa5c65b099d266e297899a8e8f0bf430385990b6e16e41f283ed043e1d1caa3d54726f74ddc001937b2a930e1c46c5547a5ae53daaa2c5d30cc1550e1bb81e10339550629d8586aa7f0e1c510524786ee491aa9ec5250a56155c0dd80c6aa7719f42ef5539897a13048a5551d81624d729fbc1b3229537c69fb8df11c21535ea8e8d86a8bb16642dd51498cfe5172818d14929ad04661bd819d03320464818553786224a2296ec54d25b206142c352d98a9a49ca372d2d91cde4b7472341178dca045aa9ac3f51c1554ce1f2919caa47548c686852f19ed548e296853319e94d8e5ba853316f5417630d85f88e8f546ca9193b903fe1d1a82dcb890a662e3a81bc67b26c540c60438034a05f0b44a654823a0b6208c8174f5781163d5a783c69b0c813bee77d905d1e220a3c81b4efb9df60a2c1488f069df73bec146903096bb0e241c38b5caa6354247b1552f8eea14a4a96c4790ac554ae1c08bdea9971774a659106a9b305a4a6c4f6389863d8aa1cd4cb287154a616582cf0bf1549e95385f8aa4b0b2c1435465839640928f7c0af28c906e60dc8138a0eb015c2db500ba0ea402a020c04123dd4c160dc8103026d3d5e1e380348e8f031414347459cea3d5c9828e4c8c2f185c3a38744aa47166430385f90bfa18749dcd3b908a5548617c82b49ceb39d4730814d1f1d39d60a081431ce954661e98452846f5464a8782369beb02bc6fa543fa87e14aaa8fc48308211bbe8138ebd20ee3efc377905682cb05940cb81b50219547669a83811995546e2cc8607118617f40ff950caa330c447b1551788a2230a3cdc79b069d54560b38526a9ff19f4a848660a9d753aca7f5513870e315aa88c3c52a15297e303950d1185297652e8a5e820f0d540838660aa1f19fc9b1550d8bfa187c143550b86260c5401a5509862e0c6401a550788f212a2a82c6a30cda34b46bfc3871afd540e16a8254aa0312f4295818724ad53fe66e839118f137c62a08df0a9fb0fac19d8313006953ee4da899f0a7a2622a7cc67f098e0c64330513f896a151c89f54f7a1a600d408d84d0a9eb197c1a84c5b870e0e2462d54f3891e431aa78d06f073e404a540c381148d29ce5398a810a8e29d2a77ca830a7a29faa76c6810cc153ae1c4838718cd53a607f81010cc1539e05980c303d9539618c8350a9c706dc2b154e186120c1c62f54df8b324d3e302934ea9bb4b7c8cd54db812e06627e3d239018e025c7e354d98996149aa6bc6671c0d5106343919b28811f063e09302a9ab025c15854d38c0a3d7aa68cc2d0a0e304aa67c4830885533632f84cea99719ec2ed54c98d32161a99bd337064151e610b94790e3a0a4aa63c4fb240e13d2a01c2172805531661b94c38a5e3082a60d017073e41c2a5fcc390a5e3092a5ec0e3244152ee3538798978b2f1410b8c4ca973488426954b7842209aaa5ac07904d552ce1e28412a96309cc024826ca95f14bc49f54ad893e110a893c547224d52ae0968faaa953127ca4454a7a91a0cd2893c4b5224d52961ec8ee6a9472f2410b8c50a94319d48914df581661592542ca850a1637d2a4fc5030a2229daa4ec5331839526e2998de0a93345bc0cc497992f216b2a4bc65b097e502aa4ac67b0cc247ce2d091f2a89b168ca2654938a162a32a48cee718794eb635693ac901b20343d3457585ba43442ba83a0a8f3)) (q (ReplayFast.packedGroup 6 0x255e1b983b2921349e4484494195ce246e8c78abe9213466c59b48f9898e13ea45cd0cf04d9085610a918e91070d6c89e485786b6484a3e4c0db08ca45523abc0571ead1bee2e090868db706cc04380ed22e513860d9816a88df017436d420d850e08342fb43fb8b3217e21dcc1471f290d8e1a1904c848719a48a341fb8c1a55c2097c3b9017e02ec2b1834100d601a4033846f06c6199437d91350f4e0fec2a08e63215641547de8f731d060b1427089a501ea06b40a1812f03f6090a1fdc36308de1bec1dc80bf0176158c3e4800300d601a40338065215641547de8ebb1efa1b144d2847107f603d40d681430eae442c09846fb86c60d041dc850324ae25da1b1c46f07721bec4c383630f93495c4b146fb868215041b192570a5a2662237c3b90682495c4da43b9868226bc1a0846f12ee11bc4b18363017e02ec2b183b9133214b41a043b98046005c1dc817302490ee63e48023002e04941a0850300ce3ef473183b9028e4afa1dcc66f0682140c034905500ce3ef403590ab09c225ec08780bb015a40940f68181073a3fec0d480f90a5a058437d83b9228e0b141cc47c9868214b4441446f868202fc05d85630046005c25e852708de0d8c42b8e630f92226c281812500ce3ef40c088f90fa91f267318363097a149c1a080671172238441987c903023ef440388f9828e4092470c535068122e6731866f0a0612f429380671f7a043c0118017024a060481281472639215e1b1810f1102261c47088b90612506a237c3410a82255a054c34110ae02a423783630cf219dc4a08505114b23544c4446f868202a4237851110ae22e445287e291733b0c1a048a5868202a423785110cfe1fce40483890fb111be42b846f0152275c3e489870cfe0e2446447c98682141440340a990ae02a43e487f3017e135c05d856306c60d0423780ad100e07b4a3247f390ae02a423787c906c6261c33f87dd91920e244eb47c990ae02a423783410a761f243ee86790cee22e41c489888fbb4a4c4c347c981520d0426b891b10ae02a423786790682150446784d7017602b403381ed1282072c0968f8e88df0d0449583630cee1f22054c85708de02a429d834125261f264888541126111be23780a906821f243f9853f10111f26054846f0f92198c1a087dd0d121ecc3a7868310ae01a403281cb07420b5c1b692db021e52dc9b247c98cfe258a237c3410a66229447c88b10cfe11bc3e448f9868202a42a08972914b1f7433189ac8fbb02a4450853b068201ac033854109fa2202273c533121112e607a84b909cd1d2e1c388a488df0e1c47040a98682215c33180bf017602b4035806900ca07b423787dd000602a447c867f1222158c3a548f981520d0423788570fba02b405d81ed0d0601a41b6900f11aa19ec80981cb1246269482648d592220e2445a40a990ae1f7405680bb03da1a0c05f806700ca135c2b180a906da21c67d692d51d3d02a626b80bf08de02ec2b1867d0fba215c05681ed0682198c32a865700d6235443880a9039626a480d48d586821a243d487390d8a183400180bf0176135c2b1806b00d201943a589230a5a183c48b8527124e18040ad88d50bf209dc917474b8d8a0b240e59001203639dc3a58471134a4bda3eec46f10ae1f8c1c387dc88df1a0c42b846f0f920db447c92db101123e608786630d121ea439688f911411f2633f898888df215c05680bb03da0d0433180bf00d601a4033806509ae3b4433e89cd1262158c45087c91012072c0018f912002406c73b874b02520fdc0a180d308de4502768c4d710ae02b405d81ed0d060d0405f836d1262158c40481cb202926d6296899e91f3466447f4857868223e442b89b51d87140c28887f0936b0d044da89ae9d0701a4033905506863ef24dac8f91d0626d4362860d00d223e434188570d0201ac2ee4e8380d2019c9c049778a5a25da4dac34110ae26d44abc53312ad26d61a08541135f14cc4b949ad8d121ea439693d2918f231c24888b081530d0444088a10a8201a403380bf0176158c7cd80651d061f540a181471eba4004054852d0a4e220a4d4c06b00d2269444885dd0c1a1b124d2c5c10d8925ee1a1880d901a00220e6c0d1039a462c0374963868253ec2a0853f12ed250640485410fe123e693c894106c223244eb839111f1250642b8987068202fc05d806b00ce158c48d90851f5a137c847491b93ae15044c348b9916a1504467485790ae19dc444c3410a6625aa42bc67b0682215c43dc53312c5215e42b8003286619fc05f80bb252624942b0810f24da0f641f3887b060e450c9cf487b9dce22f242bc3410a6621ea1a0d579135e0d044bd8857135222244d689b50c1e1f0429d92929113222445c834112f619fc757488980d201944d2894104de246c1089579135e215c4d4866706ce222473ac30723112696034806504e6250617e891baaf6246a42bc341261e25ea2aed2990d0d0d062ae89a9068255d445c4341aafa0d023fbc5990c060f9c2db455d8682157473a926b2af226bc3fb90d90f521cb41b0835d1112142c0018941015a02ec0f6834100d2019c03288cd22820c8c108830504de0d6417a865510ae55dc10b89a49ceb49acabc89af0fee0d8448d835d1112142c05680bb03da16fc1a08669017e02f40348065135a23348a0821104de0b5c4da86270e96) (q (ReplayFast.packedGroup 6 0xf0c9598e7e8dd711240e086ea8f7b3e9472d84251f451db602a83310b6a4afa375c6af0b0e1a742c584790c760eda374c08d1df639f421290408dcf14bc551446988920704357858b0b0e11e423441318262032c0be839d0ace075401b87bc826305f409888d30f9904c635781c100c6161c2c584490dda15342aa84d7073a159c0be80cb03aa1c043758171099a42ac7d086e701e639940d181308dcf070404681f1078a01ac02a80350abe11e48878fdb241514560be844903821abc2c5858708f2278c234c3770d3e18ec7a1445586ee180c34f4449873a159c0be80cb03aa1c04365817103821abc2c590ab083210cc9188567073a0754380876d08321122225ce611d5a3acc0d184690ea111267328ebd0a2a3ac21f9c39d0ace05f406581d50e021b2c0b886af0382018c2c3858b00aa42ac046808b21da0f1c2a685510a4207c44f387cb07e611241f78419086648c47328ebd09be3ac2224c3b1071b1664301838c87e71abc0e080630b0e162c876817d011a14840f889f3021e27841b3836b13be45444f842b7a9d20492036c03f00d905c635781c100c6161c0468171056d0e36a9491b282e306f407d8055240e04e41ad854d024a05c40f842b78d5e03ec02a83b506ee0dcc0924279807e1c3c743809083e30ddc0cc40f5a5760a1a031d0ab03821abc03180f5029e161c7a58744834f11fc98040f5819642ac0be808d2a86018c2b3839d01ea069c0e086af03aa1c043738fcb0b0e435c7a58e52834f159c1ce80cb00c600f40be814d0f7a0752031c1c10d5e018c2c5416388fe1c62031d0ab011a550c492817d0d5e018c0b1803703e209e40d081a71e7e040c7a642798d5e032c855817d011a550c0318163006e0e742b381d1236a1c020f8c39d03e207043578f4b21ae3cf47988153034207320f8c1a3028e07320b1c9250382161c7a58e4d07e639040a48e490866278a031c1c1011a550c35790d7124a106437680cb21560234aa1817d00fa0e742b38e430342074438086ff0dfa1b4c0318e49006e024c0488163251a43b422a8f6e82c70a2402e81a108f23d2c26892571ee23ce4a8c815301f23dbc4f4844b08921ae43a881f104f20adc1438f6080c7018c1ce80cb02fa159c85589251c8606840e886ff0dea1bf4046954300fa058c92b90ed07e610947bb8f3d08d24a3c374838d0ea10fce7268e410292137c4f3416380c60e74065817d0ace42ac4928e430342074437f86f50dfa0234aa1807d1e964a348768f79163e058c1f9875107262cba7bccf810a323de27a5c925037a3d1e26884c10271390e20c86ed1c863d1c2128f4a9e7f069c0d18f3ea4470a3415c82e29f0f0f2c1f74e6ba44639ac0a38f86a1af161c86b84d0a57f0fbc0188124a5330e8c31dc63b250703bc255451589be1452929c4330dd948c601b806ea447054c0a48e52a39702bc06184aaa313023c50341d38036074a8b9c1bb02d5450e0de813ca283015c01a83e51eb944ee040807f1db5442e2d98f5c822f4edc0478c9914e204b46e540f581ea045a0e9c03107dd050601980312215045e0d1814102f600f408b81d2a2170c6c1e450e395a614bc56850ab83821abc80d505585fa12aa824c3432091406e877858aa02b19e4a2b500f86fa18149ba4b33966627bc0e58afe83731a9c2c54103820606e2800c04722311b8e07281ec802711f41e68416801b003400986e29f7b181c92943fb8c060fea7d6c05f00c20d127cdc04504d53e6630491ca8a87184c2a186a29f2b03ec09d4f918a9e4e3c2924f8f821e45424bccf8f0c9625e27c7d2f30d0d3df61b0835085cb034c17280709ee71ecc0044f5d80ae08e2764cec916c53bfe08789249da319dc34a4ec997123b0e1c48bae9d3f0dcc1b393ac9d070c4473bc67d1cc7093c1a84b358b3e1982598c5a1081a177a2dec60707ce16f257dc12125052a9609092569373183c93f877d0f2a3b224d7c62d12e726e42d5445d9a320e44659404195f6010493c8b36808301043018afb00821174598868312e525de247908c92e725cc3028aa492e72cdc3329403157e20944b9445d95f608443018b3112ee2ccc4be8b370cca4a7c3028aa5162a500c55f8367045a028c22e8f1a92ef1a7434c89af166a18245528e6312ee440c59b4e638cda0d9c1b58abf28062cda4d7c58f0cda183c93f877d21c61e5459b862f06d655ca4bbd27f0ee61ebc8cd4941849e19f448dc59f0bb5242630e85f890af08ec1a848298f021f0a367c6cf0d0920961b9885680832bec93c8ae700822cc457d89090f521cb49188211045e246a020cafb166e199448487a721b61ebc36087a90efa20a44128977166a25045529403157e0d9c1b989af0c5a4c0c317846503620b5c16c82df07621b743698ae707222b5442b8883042245b42d6927f253e164c59986e30082093c77f49b588a214924d7cb370cca25dc59a8aa528062afc1b3860d0c1e2ccc2cf85f915ce0b441c88ad5135b0c444d2c67d06a1250657d8977166a2cdc48487a90e5a0a24178894115ce2bec414882507220e4c1ca8ad506c226943078b331353093c13649a58f4e436c3d786c10c5a4c0c3e4862e928308441138940933306c41cb87c892ef0bf43568b370cca25dc5529403157e25ee1b3895692ef0bf4356837507660d844b9cad507222b9a4b1c733231d) (ReplayFast.packedGroup 6 0x3cce0a5815102a63cca7b7c37f0d3d3d96a8492549ea704d47ad40a79eca029c7a94f65873e029c7b24f61882e47947a6c3cf099d1b8604086e09d233a44159491b8c36246a7a5d53f14453cfe1c3838918bd3cf6074956e9a170e24a8949059a1632941c08d6290231804352868f0d3e3cf479f8811120a1a9432a8f430eb2154433a86790cae180426790ed0bee17f431c90cf099e43bc890826e9e871804a94861f0c813cfe33b847923de158a79ec9050c021a94324863f2342187434786970cae19dc40892ad037244142b181bb0a564f6c13192fc9e7336cc2998d969e6319bca2a4ef198f614dc56746f78dee058276fc21f25f9241600189531dbe55244824edf92a644e4457839111b13afe25d93d690ff093c139481f811602248fa4119810a0224967402180420214016801900564b5c76a887f0232207a4c8ced5103d256e96b895a92bf182c9a4495b9322257c296895a932314bc299899090ff2214297887e9d2300640158e909d67197c2684e9386f604843ff48f38d5e23ca748c2f504713a3e1ec92149d1b1a6c9644e8b810a022434c869b05651b8616186e093374b5c4cd4e898c0a3b5a743c08b011243aa73fc6590cba176273ec67523ed399e3e98e669cf719649844e758d324b3241bc8370a6e25ba407c0b9016e022c044880e9cd700b400c83ee9ccf0214044815d06ea0bc472d86990561396e1ba915a8fa70d843e94e598d323b5a72bc60924c1394e1b983ea9ca314ac8b985249c9b3934686853515c93936298852d15cd392659785351c2535969f185350a623592721cbe519fe435462c4c758a6614dc5734a738112022c8fc42358c160fb411a49f381c245a2430c379044e0ab241dc0e5009107e62a6858283e707cc0fc8320906319ac73a482f8c9e0c823e6c47509551ef60f085868f6b010459c476d84aa09aa394c0eb05691c3e22e8e2088d311a431f470594e653bc54647038cfa0d62380c6050b3e17e237fd04f06863eba37eceff06451bb625e84d10dd714ac93e85248dd314dc53546d7842e25e2366c01d23d517a602680350236028a2aec60b0b71145607281e688db543c01a4469890e557a225c4bb124a133c02a9118889324940bdc055099d032e2cf905c814f05ec05380ca87e703f4080852687730d7490942a58c3648b20bdc17b019509e632b94f483a319eca268b31006906866c08cd9072231d2003c471000d067e064807082f311dc20a417586c226a20b8c58301da161a0afc837107620c4973882e81e747dc31340cb9de205d476f40a782f23f32036c55d0c61018e4e18861042e227a02dc0cb2156018c0b8806d02fa029c0e086af06ee1a7c2c3808d03e2069c07981d5007e162c469813108f201541ce8567076e4a6420c83e104f206ec23c80ef234e032c0af91bf00b607442f481a10292067c74541d19cca068c0a481d11d663afc740846d0df9068672c819f85861ed20afc0bd059e0b2ca7b85a70bfd03ce0e086af06ee5092053d0ab00c605c403681c10d5e05f41ce8567014e0a241ba8f5f01e6075415283b681e7032c01f80910dae1c0c0e8819f034249c473540a7a15605c40368131014e03cc0ea4131a5c2054c0a38faa814f057c03681710d5e070403185870b1605f48558567014e0e7401f83b9051e11e402a863b25320dcc092927d005e39aca9281a102623a22053c567073a032c855817d00c60704357858b02e201b40af803f07720a3c053805500fa10cc1f9805f0346051c0a481d11d163a7437e8e4b04ba17b474082c508950fce13c8e591cba0d9c092802f2a4909e61ce807104f21b321dcc0cb01221b5c13cc703034a07420afc06d02e205f4855839d0ace0dbc1dc81c1076203ce03180550d5e0cc4092802f1eba0f9c2da83f31e761a7a053c1c1019642ac031817100da1abc2c5858708f213340be839d0ace10641f980f304f20f1488786ed06de029c0d181d128321bfc0af86d30e1e0752053c56708320f1488780a71cc2144c72e815f03aa0a448e48aac814f054c0a38fab014e057c0ea436f86de054c0a38fa486df112472d415f8662447c100910b0cc103ce20c847900aa032c1ce863b25320dcc092927d005e03cc73581a103a21bfc37a815f026254941b78e8887e7070406590ab00c605c403686af0b0e162c02a817d073a159c87685170a424f6c7358603034223cc0e881250dfe03cc37a816084f311a420c86af0382161c1ce856704f21a741dd876d0773029c0eac1d502a60ee2053c0cb0e1e1e2c36b80a70e06074213cc41900aa032c1ce88f324fa0494735802f006206840e887050e520fcc911827888d31ef40a3844982923a4a1f9c28705a6230c1f742799d1a00dc0a98e511f3d075673d81491cad04c601b81531ca23eaa036c1c1019642ac0be806302e20e742b381d50e021bfc36983f30892145409884690dd61abc2c5858708f21bf4365927d00da09e402a88f31ebe1f344ee91e70dd11f363758f5f0d5e23cc0e080cb215605f40318171073a159c0ea87010dfe1b4c1f984490a2a04c4234858b0b0e11e437e86cb24fa01b402a83d9024a27844ef802f231e0a1c39882d3118617dc3b9948313d90f0e017812484f31abc2c580ef0b0e11e482a406d80da03bc82a406d807e0244144870f00fa1ef403682791cce3a4474782d101f2))))) (q (q (q (ReplayFast.packedGroup 6 0x444600d9110a0631994818513386ea54822cdc59b282542661f3930c9b4f0c5c9fc4d999b3236ac2a08da6a12f17dc2fe848526613d2e7a58272a10314848ad4ead80a644ca755c12500aa49b2753c051078e0fba752c65725713a8e7518ea7084a108420e8ea49d473ab4751842b084e3aaa751d097085a3a8a756cead21313a6674c9080a89b1a9c2c15445823e046c8f9516b878a45aaa21c60d282d50ce1a391daa857182487454258946479622291e5088544160db91049caf0df472b541b8d4e1a4aa01c3e1099d4a6e94d8686a7c7111c22f53d7849e4e028c6c4090cf64632094c12b0252458a9e9c50b29554d2649284bb2692133a9dbd3db247d429e16a82729d5b3ab485353898c160dd41789388a1570dd435690aaa2a705c425585828de3199c77383d9273e1ea437887a6a18b085c86240c980fa01740649152a72f54f422780c7271f1564a8a48298b1e4d9c41487c4a6e717f42fb936f85a6189a4d7c60f135d11a62348648a6b702cc05885cd0c4d13de91584f6a693160ca218586a66f03ac0f6532589f603eca6340958a6e025298ed139170d4c6e5cd8533172d484e9d5927e86bf0d7c9095309866a196434944f58cae4c6c349434789762494267805507de00c41e583c509ea13ec0de8137068e3e0a11bc311046d4c06301945ca5ef0e445c152f38efe1f12192c21706494b9e10b882f8efa1cb441785aca5bf4b7c89a42ef85de1ab481c4637a3a647d21ddc2fb077518ce31b86330d3d4b861849336a5b71abc353836ca53b3d6c781813325390a360359510811b02341468822a5ab486c207463d816218f2967c0df014110f687d92bf0879351e1c083911a8d4afe23a8452a56706640268196a55b014c027819aa55704049b94fa39f464e0294cc5530b0a11dc27e52758c0a49d2947c6a523b54a2e1ba932482db03f40b6524982260554a3b912aa46f0d7c89e52318d5649a2911cc5b18d9482e2fe84810e3147ee3008605060547de6f88e2aa3d71544a8a51e7a1c216c2192c77d0e5a0c942d651cd8c1208a49b74e63897612fc9dc499f8c020a9406590fb047d0f8eab693d924820f8ca2248838c3e47ea37ec373104a014c44141d18cca398c61c86691be6193454181d10d161ea439686fc83a319943338e170cd632c412789a30cd237cc4cf86630a2636ac20484bb08924a5c09981d0a36b10248fe4e638cd6199465883110cce385c3318e630cd619941ae8cb0a34f0de411383b8a33b2c9429b8dcca31b12ec27a50338062007c0924f13811611fc9554efda0663c4c77e828b1e153d9e34c869d0765050e7d48f6702863a6a83cd0bd0c5641e28b9c53d1c11383e7078def1c3114560d98514a2d343ac268515b837651c279bc1bb2295391eaae8e471e6e054472e4e47829605147235105a226158a875c6570cbe0d4a866c6af06ee4922855c2f907653ab675384291d5926be2c789ae9f0f18044618f870bed39be0988e6ea0bf0c1cab04c9da39a0c82121c60d07f5002612180090cf632741c88d029ee7043c8a34ec586f648da64ec2430cf619f432b8c9d147a04b428584d11f2a3efa64ec2430722002245dd05706863efa121c0090cfa466c3d4877d219a32cc1218b670dae2f641bd86590cae417a121c67d0cf6327432b8a2b0a1622ec1ec8242917719f433d8c9d0cae42ac515850b219a32cc004919b0f5e1b043d4877d1176090e269810f02422f641218c5e91771814874837d0cfa0fa41f085b104223dcc3568cb711761c063028701055a183476248bb91760d0414194f69ee719f47b950ab8cfa002430290e9215619f43028cb70cae43ac08f84d0a1d719f4640800923361ebc36090eb0c1a18b42478c8ea1d70d04380922d05064e0a866c67d21ae19ec3318657219a1344087812117b253848a250d78cae4532855c6ad1ee73cfc63840099ee6310c1bd80090cb20484a154f738012180c33d867d19760c1c3318dfd2926002434487a90e5a4e5c19040099c4219ec6fe80090f521df47b94009a92600227b9c6570cb219ec33e8cbb1ee6310c1bd905f82420cec10884d307b216c27b9c4d1060e37f4a49810f06461ccc7b94a818466048c19d40e381c6026a3a8c60b04564c5a36fc46503621d4206bc0d70dbd28c65188a8107120e44519503986ee0eda819d03320be0a3c81c503385220a348194639859e18e4181509d86e6220a82ec627090217f2211c3c5081d01c621180708dbf0afc36f43bf88c6106c1df50558c0a0ad2820c0ef2081003623f852108a5002e005800d07f9173e2e785d70cc117362e69544a0830b3c8c6406f81a2054c0374fdb87e217727e6c3c523393f2e00f807888df03542374fa58baa121420b4fa384be0ec27d0c06501ce031a7cfc08105861b7a7c6c3c925153e060de813880e303540384eb786fa025c0ce42ff85fe192407482749d4f3adc753842321393ade20d841f1d6d34be2988dce8b8f4e7c3b885c6998f4d6c6bc4c6398c63de40d08ee729ad06860d08d2f0702331a7bcccc11af60e046944c63a9d62e547738c6198c231cc1c88cd698c30e241c38c60972b06841c4838718c52dbe5ae8b5f16e20e445ca4b5d96ba2dbc1c08b84950328c45408a589e973e2c13a4a319e9628c2737d0131cde052c7c64f77a9d6535a7b8cc71072233522e3c58f0b8d) (ReplayFast.packedGroup 6 0x414427e465180d60194773865100d91fbe3f785370f95204e4098537116123fe82488ff09cd4126273926b0e96233a48fc6ab123d3f0603380651c8d23fe1c0838911fd39f6090837b1cbf134c32f8336926301ac03490490686137c826492b8b5649ec3e2492780d601a473e49238cd64a6a48fc6092ad5245e355849f0c892446035806925411f8e03480670dfd139e27389308f7f01ac033892289cf139c49387bf0fc624423dfc7bf123e245a491d0af09c63f0248fc06b00ce3efc27190ac922f1efc493891f1256199434487a721b64d9c48b86a2923f18a405f80bd2942248c313860f2185245e306957112451efe49387e30f7e24423f1c06b00ce4a4c98a853b0fc6472449547e39cbe4d5c49147bf924e4ddc3df89170fc624aa48bc6a72942160c49184892132247c4d792e907b2151c93689168f7f135c4939377017e02ec29d85650fc624ac35394a112464d9c3df877d24da42641ec92f1123d1f8e28587e2924f249c2739377093e515a273c4e70681515e0329456a9b70774a6d545980aa5162ab0c6690cd622d2aafc5f70bfa0b4c07a555d8a6e2ba2aacc53319c14d56187830917b149be1f3926f0d1d42f6a7484cd1d5940ae0439354801f05dc0074ef9a05615dc85e428b85163be2a9bd0a3215a106c85c4ee380fa020c771517d80fe45f228ec51d08fe54620b6c08721be54dc0b6554d8cfe13ec98a865f08d932963348ca4a29318248d54cdb8722336a236d14908d954de33086e18996132401a43d387a654da0d6c1ad0dc1400e816901d0b82400aaa4c58b036e160aaa2c59928ba4dcaa9fc49f087554f629985370f6954ae28587da858334c413ecd83070e38ea0fbc1f7058209f2a90c6050b4e0a0c2fc5515a19e17e2454c37911514cce0449332a36302bc06184ae959b46c45668af0aa2314fc29e8da4aa1f543ca889020aa27017c0308f9caa2315b4a1d550f8ade50ea586cd8f0a6e2c3237dd0950df6413aa82c44f2a0917ae32d85eb0a55543632d85feaa0b153c29454fba4ca19ec27c54f581de12ba282c4d714ba36c42828a62a9df197c25f84c1291a3b12a75ca5d14fa368c2878dfaa4fb042c93e84d0a9c3196432e85daa9af08448c754b78b1e3d62a38c37d15de0dd4a388b00a9070a0c2d3954ca8e30e1c5a354338a5e2cb2a09c283041d4fc626784d509820492945c60d25153dce2d3820e8eeb19dca1941eb8eea07aca0947758eea0df47b9937d8a6a4df27b9d3f11ee60c2477f81eb0eea0df48c281d1258714c496153f99a1633c29f8c1eb0eea0df41bc93f0a79b542401a85a71f054df6296853316254b0e2978b14a25b2b9c0898a3c9ee71dd41be81eb1c992b2e240845283d707aca38838103d61dd4a38837d071253aa0f5d47103d60df43ba8acb070e4f327a9c5551ea539060a48e40855702141554d2b8d3611dc89641eb83d651c43ba837d06f234ac1c38f7326fa2b227b9c925021e46647b98b2f0a5e2c727b9c7330f6614c470d81d10d0d3abe01481249a571a6c8ed41eb8d36476c3ba837d03d64b0c40c41eb8d3607ac2c5867f06fa0de42248925242a112ca4192970b3e157a0f5cf7306fa0dd40f580ad03c907ae1ba94b706fa07ac3ba853b0cfe0de434d869d097611244929215089613ec81983d929060fc4a84846927f23abca6b8d2b29c253ae68b853115e134ae6958ee71a4953863e0860f15d614c468854d79a6a34c469688291a4d52de1be8f7306ea1a6c0b84f738d36155409a8f730b05520ea7c8124a8e30dd41be87751a97352c57c852f15e9352e29885371a953abe32a8eaf09764b1492080fb09f2547c98a545d8c4a48b2a2bc06b08864ddaa2ac0b71ec92b2e62e853115954f36658853115b546c656691b0a797086c1148034959b51545818391159943c68788f72a6fb14c461c50f3a8ae2b220b8c17103ca161a7b9c4bb21e6133a3bac69b0eea31d69be89248eeb0df4a2e87751ee614d41c38c7515c13dce7b98775a8ba0dd41be87750cfe3cfc9e653b39dce34625f9d52b17e51dd6a2e94130eea520c7b9c37506fa4f2a3bad4830cca0dd41bc8cd517fa1dd47b989248eeb0dd41bc948306fa51c434d869d19aa0d0426185270a761dd4aac9257099e0f1c02a94b7276654c41f894d7258a10cc20485ef1ada18fc6b788291ae1535e69e8513149d52de1c88c70a9070df4a5b8535290552de1c3837d295731d467b54838a6651de1c38ae0a8e30df4a38927d24ad51c61be922b098613e22e3c6670b8d519663a8cf70a6a2b82a09d41306fa4f52a2ec37d2791515e5598387156951561c3838115b5504e34d91c689ef130c27b51db86ca476a9fcc5cf06b113de27b8524a767495c261867f09f603ec75553b181523aba27bc4c309ee49ca7bcd0cf04aa0b541fd4c6198c23de29bed2d90a9a4df2270d27d09c21612652c66b0cca32929afc52f1b194cc66f88e1aa51719bc9d9520d836e4832885c37726bd003e0d5800e8f7b1abc3de4f998d5a4a2a540c379150118e607786388407080c88542f985f23e620cfc037033d2cc633d8b30a4cf11d493350318d0640c2899c609226548163019204854b1804152513b80fa44ea224c4bb08914a8e01692a2a5bb4c0ca8241078632041a391c6012a19119e2338722a57319a49d8515b8d364b72893c66f224d)) (q (ReplayFast.packedGroup 6 0x1ac0338027261e153498a862709ce4a5413b80250f7e3b9ca3c885a804b137c05482f125ea4264464400780060f9c26f80a905e201a40328017004a001c40e409b8d5e44a2003c4df01520bc400b80ad22de008c17e80bf00ce0194090909d2a860d0495a800702861f8c46340078fc61f62001c0a90046000c0f086af06ee137c05f863b0b15000e011937901520ddc26f80170682001c1b383a906c2392c001943d10ee22bc288866b060e451408782a90339001e001937900ce01a41a788af0cd6137c05482fd129602fca7a82d700d6019404d8fa71f2e39747d482c501aa001c94d409b8682019c034834f115e137c05482fd129602fca7a83432096124449b402380461f2c470809b00461f2c949854d0ed1008e054802306ce019c0328e6f0136008c0548367097605541b984df05fa02ec056806b00ce01941d781e709f6485432c867b11e64cbc88e83350a3e250c108894b12a626e44a341558152008c1b3809b017602b4035806700ca4a4c73781e70afa110a011c01700460494492809b835e005c0118155024a3f0404d815509be02a417887cf0faa50f482886d70ff506be3f7809b01520d84ab084df0752005c0118155024a06bc0fd88b4835f019c03281fb1042220482f8113035d07ee285887a8137005c0118155024a02b426f80a905e2026c403885d1066226c08981fb1d950556054836702aa427415787e311910abe054836706e6055419e806900d620b473d8211249a4274ab087e3117a0abc4604155815201a40339381002e02a41b380ad09be0bc404d806702aa201c42e8833130e23240968ecf03f7023c4b5415581520d9c26f82fd05ae55840aa87e906c6200c82887fb0ca220040fd874a86c701a4033850b0dfe22d20aad5610d121ec4361881301520d9c0aa87f100ce24c47d54155821e02a41b3806700ca39bc03481c106c6055243dc0a900ce019472383a90e89207611c827089bf137c40e806b00ca1104034826f004a0f9c7ae860510f5137e40e84df015201a40328023002e09bc139821106c2000c9bc8877115e43543f493b12526249490a8125265e0ddc87b48a18e5a3b1a448c6ad24bd21ee0548f5f11611efe4de87bf1375137e97184de903b02a4034806506ce09ca26fd43510f64de449288910fd202a40348065000650f443b893b09be22bc1b0826b12a6236410892de89bf19a400180a90d5e417c096881d09be40e2448c0a911131abc4bd487ba86a02a4357806900ca162c0f0887b04e51fa63f485130a0e1fc23f4c7e90a1624ea43dc0a90046005c4c948519d660cda35fc6af06ee1afa404c53b0f791fce079833a8fbb04847598ec48e97201c3ec892310051c9e2a0908e8b5f18142fc44e79136225445093571121137e05481c103c2492440e41af9e6639044e2412f9efe448a079c65f09a502a609780a900d201ac2ee84e7017e02f407989270cfa1f7447f8927017a01ac03485dd017e03cc33e836d0cf619f432b81af09be2354285912f0fdd137e404850b131106be33d867d00ce06bc40488cf131204b47df436f845e4bf20d7c4e707121d2a054c12f0152000c0358065128e2724220844307b212244e684df13960dbc0d744df8152273427392ed071223021b7c06900ca199494f821124b201b20d7c3e7137504be054812f035e2732097c0a9000604bc9a889470006139c1c49575115d04be1a080a9035e21ea054c8ff00060dbc26f86a50d1e19dc054895326a20da409740a986de137c352868f0cf223fc00184e701524d444bf44df86de16bc26f87268b5f0d9447f44df8b5e0dbc05e85bf017e189c05d80ad00d601a40339003122207b48e487f309be3e742e08fc489bf137c45247f380d6019c0328eb102963ed22d7c36f017a16fc05f862700ce019497687270b5e3a040a98e648e4f1fcc27345af8292051c393436f90a224fc00184e7017a02b40338065129e201c4df88890b5e072c1a0935106064cb41b7488980ca01ac001894f0886122422083d90b1e01a4444826f044e25cc4e99351116125ce4d789d691130b5c17a89d312e618c22d7c9bf0b1e0194001894f017a02b403485af04de222418145af937e2174032806b0006253c22083d909ce08442d787830e9e0a9c4e98889a6a222224e2c06700ca3ccc72a81451c892146035806510a22712740c0671f7d02a689b83690151271649f800309ce4de4976895312ff0e24457493f927e4dea3dfc5bf017e02f44e2862726ae183c3df853b252625fa49fc6671d0224fc97486870f5e1b04035806508861224828940d138924fe7408003127e3edc4a1954b25d524fe740893f287a0f9c3fd493f89ce02ec056893f26a20d040f685110396409a49fc8ff00064be44a18937241e273c9bb893b0a1614bc49f92571d0a4e7a9bbc8ff0046005c9bb8924a73f23fc03380650046005c3a29377865e1d1c092520f800602ec0568341241e07b42889026a6a301ac03294aca5d3000c0358065129621444de4e81a73e1ea43be858f00064ba42d583d91f6e3a02974d4a5000624dc7dbc06b00ca1102740d26d295d1c9e03480650e4e3a023dfc06b00ce1f043df84db09ba3eda950c37d055949ae8ca912a835f01ac03481aea133226c4df946d13954146035806510a1413630583e726a141261ec926c916302a40358067025e) (ReplayFast.packedGroup 6 0x3c9c7fd81772049456630e87189ed310d412d91fc9d3b19fcaaa4b339666070c0e38a86829b3a747b4814d20252b0e5618537183d377e59d85371bbd29e6288850314f145261f088c6a28314cc67c4ac18a6a2b026bbc3871aed44be1f087d89b8f14cc6e351299a8236ec1c38ceaa23b006c8b750dd8c021922869c4d32066114a27fc4bb09fd42f6946847f0dd5429e9a0834ea133075c1bb8167212f4acc8b781f0a0bf130c9c7505183ae0ed2825c5a70bf141063568f670c81083610685fa8f4312a43d080ef07611bae25e86eaa05702bca3450038c02186c31f4fc7897a19827e2c69d2aa53f066128fb78a66310a251c3e9094611127d5c363100d128e02384d28937126c25180c69e0f1a747834fa9809a0ad27d3c1eb056518ee00f863a8eb305ec3ac4f9d8cb616842688e8182463a027cdc563037614aa0bdc17b09a13e5e26884cf1f1b40cc9ee4f7f8a2636927b2c2f5229137f67b28dfd0a2229fa7b2c503292534f669e8d6c9a8f12f46a34f57849e19f448d4f1387c200d2479c3af11e6031a777c54f018d13ae07e816e824f0fc409384ea9d9f4d042684ecb86b62bea756c65f0f963a561f492429513196c45284d094f729ec6fc850b151129ee288850314f53a1622483ef2429232609988c89d03047401a41e383c60d8417d83b0962f2c9c2978b169cc7162c2c38551075d397692b8eab0b3e53a2723c38719d136b62978de29b53153c22785249b230944a9d4d8f897a134c1f483e11b17167c4034d47a77e478269ec5331a9d342e12794469913150428186c490bb131442e43bb83c60eea643c09907dd320633d834698ff2a7c29b8b9698f7043c6cb852f18f52c2e356837724d1272636684ce932711442fb453f9b3214fc2a38d9a89fb53ec27e4989861e3704643839119dd0c3e58589c91312264c18783910cd62c4460a91850a62043c63dd2571b55264e4c48c8917a645449e889929313315c5f1866b060e46149e88988961727244e68b0b18f631fc1c88c150dae2e841788d970a662c146d94c7f99122f4ca028b6105e22c144a54c7b9b720e446414b0b99d22f8c678940516e60bc4582894693932c2c0e689c90722304658885371b2d2c2e0e68ef093930bcc62b866b139233a2584c2f11f364d62582c6af03c240e2567c3671151272609087dd09aa08444e449d784ee17fa312c6230c4a031a4e6c9cd18d227346a38ccc93a7188c802847d245927369fc83811a1632221a0c3412459272e29b8d88936b14d46064243848626d2378c58f0de127261ec929e938b12ec42e49bfa4ae49b40e98eaa937b0d8c26849bb87e63aaa4dcc1c3054d26d6584852f1609264e567853118fd262656f853119c9261e4c385370a6a36324c3cb0b0a662c12119c37909a61fcc26084bf0466088401a42f395be14dc67042e785ce0bcc06349839d2a0e7c73c497f9b2a14dc587497b836a04f24b9c0b3018607924b5c0bb0bfd258e00e828680cb01940cd410b8216456249fd25709a2135426084bf07de24fc028806492a7452c0f8494f8a16362213dc27b1b1d252e640853318f5251eaac8ce6928734dc2998d3c927f51641f7493b9b2614cc6d740bd817a36b249bcd950a6636c2498cc0d124f14cc604492384e209b4488c0e700f123fe16790a691eb4ebc60848bd8cb6398a0e6ce93024222f42684037806e0732400c2fb100123ce0f1858a91c303840504003800642f246cc003232123560019332919f000c81548c9800655320b6c00302d91b8600186e088db000c23648c780064f32460c0031d5922f600194ee916b000c9e548b180065152457c003212d229600194449137000c9cb4469800611a244ac003235918de00186369107000c789488180064aaa43dc003247921de00191f290bb000ca4a485b80064a72177c00305dd20ce0018882905b000c8ba482180063e323abc0030ead207600190409027000c7b24807800653fa401c0032481200600191ae871b000c1c645e9800617a23fdc00322811fc600193e485d3000c17447ef800655a236dc0030db50f8e00183e28fd3000c7ab47e3800654c211bc003046d1f6600194f68fab000ca8547cf800653f23e5c0032a111efe0018fc68ed3000ca464759800646f23a5c00327051b66001933c8ca3000c8d4463b80064a8a2f1c00324711416001875889cf000c8df44df800646ca063c003018d0ebe00190dc806b000c01a43638006434a1a1c9630f050d0688385e2855f08449ac42a98b3e556a13dc52f1b51090e29b85311b1507ee1f68fd509a507d60518eef009a134a0d7d52901c20c0a0aac79528a5050e00186e1136a00d205fc0bb0cc102f62998d908177000c8e940ad8006529a054c2a728ce514a048c50529d501ae13b824280d3181434f406786fa2dca032d3f70339009e0d9818103c9009601f828f03ea024436c827a80471aac9c94017a5a21a12003c0fb0271000e054800306d602a48818003800e3edc00140078046000c054837709be0bc4056806b00ce019400b83e722de001c1b383a906c2098c221819d0912043c0128027100e4bd4464898703aa04b47c4402789be0b5cab0806d09be02a417e880313062254a9588f4804b000c054800706ce008c45887bd0a76137c1788017015a45bc1bb83a9033a133417e83e706c20f6416b80bf017a))) (q (q (ReplayFast.packedGroup 6 0x1a642c4494d9d0626224a4c2eb04ae0874116894d06e642744d6811d254e3fec34c894926820ed24a4c31106aa3a9432a880f12920f5c8b9508f844e519a4a6c8b31cbd2526883919e921324242294945928a25344aa8ef31291397ea3684ce8eab0dcc72f811d0122156c0b7908f082a030c88981391cde1c143aa508f8ab63a8c8474a7da122024653e80909b3336641d8453f812214fcabdc55b218145ce3ea917294fb297453e55798e0a424aa88c4a7077612aa97fc60526b14aa61878a6292d712ac23d882d017225aa8cfd2a90bfd42de82e85f8a11f14fc84750a185a60a1a7fdcf2721fa41742d291089e4f17e42fd808b01753aee886833c828f409c75e81471f7d17562ea92a88f5b43e43d64d99816203040f347559d7642dc79390a11ff6467a29fc53f1b3254446d940118eaa004283ec4790b0d3a6e97f8ea09d334234750842920fd3a5e024807902460cf21ddc6af077537ee74c8e9720fa3a6a53ecdfb0a1e140453e4dfb951614246fd5575a18641dc31590b8a117129c28f4df9a1163a826f7cdef1bf142162a090848b4319742d085a322e73a0419b507b94fa37ec0e28b228f131e242c44e0f891a37a26fccdf91c52151c7074def9bde45cc7074e97a0f6106c74b55738cea0da4348523b893e1aac4d595492475200e40187cb1f051dc63b88686aa7f2c9458985350a623732276c4cf0d56127c9b8953f2a9213b2ab8ca090a162ed2ab7ce030a162a3a53bc5130a0e29daab6cdb90a262a3aaaecdc50a1629b25d2c5e325651b9e5d285370dcd2e96550853117495556aae85372aa9557667a853115c14d1eaae8cf8953b4d1c54e4877a51221dc4034965a4da043c1ec8965230955a61088296aac308444bc555b821e4062aacc089010a0aca748c6090112021474882b0a9eb49b455c4b258a6e14bc2998b24957353d455c55558a5e2b92aa9ccf30a66340aa7ac53729e9509692b8b16936b26d455b53478a622e32533c0b3284927ae16b93469397272c58349e393d614344f14a5b94ce141c52d49e793ce141c4f1554d8a5e28eaaa5c5971d7d551e08f811b100522e63a8822b0c1622e415654219d1e3b9aa04d421281154c632c932ea7db127c9f65025a04a310a20fcf3d083e3a82a85d0cf04d50b361668254aa13025c06350e3a666438aa6dc53314254dde57b85371a912a1e29989e493bf277c29b8a1293df2a1c4f741659f9a104a082c13b027a04140b24b15a5a6104a589cb15162548361fa90869e9b3d34209520b86ea536a73ece931cf946468c893769dc703b4906412980fe3b8a02fc05f02511af690585f880c3018435e46c980ba1b2244dc4c31135023616b808c9f470d847d145e9810a17a21c6ca73071953fe93693f2a9fb043c49fc37d127d0f6e1ed85910b5553ee1b69090a9ef123c86854f58a623062a77d07f210e106c84654958a265252a75c5e3032d52be23d851ea95b133433054a78cbe130425f87690671527ea3484cea92b141c5264b03960614dc6ab532d8cf612ec49293b126593e7675f85a31f39392605580b503da008259cce490a5a14c459c5493845a015419e548d9d021da419e547980624e3e206938ea8db0d9c1b9865f098202b625f80aca8d30fa41f08e811379519e1788274a8af0784aa180fd03e14d16124826d04e2083c1658077060542669a285dc950b527c54247a3815e426225bc4b70f45515634c869b055934be09d8f950982134258bcb170a6e34ba9d1c4c30a9a4e8a58ac52d162930b6616850b1435327e334866b193d1f3e03a843927e108ce11983e907c2089c3e7544783d206fa931c5dd0bb6494c931544587d250f602984d4a86b4fdc3ec53f9824a00d41f088d8a7ef0f843f851cda19e0ab25cac37d013247320d0cb9503414fb6aa481e513552a4e7128511152548a69148ad0a0830bf413a82731f160b548204e7d82420dec73e833727cb0fa41f087d4a79b2ebc2998bc0a79734842998d00a76319ec20484bb27054e7e6ab93978702340243dc53b10f54e4e2a88894a71f1314a63532f8cbe0c54a6342ef815e02cc0ee82ee95a34cbc56846218c4217729c1d32512492b56681850b14792b46568853315a946d633d91b495fb353c29b8afc8fdf47bc3f753818a9a4d229bdd2d30fb1465625e866b232a4fb26e8c92520663a1258ccdd1163214bc5954dd18a6e14c46e84ac58a6e2b129bcc3e506263a029bbc55526914d46022826ea67b378c29b8b3e95732ae42978abca66714dc2988c8ca65f14d49975229a1aa4f0a2acc4bb0a4a14ac7e3855924514cbe29b8c8e95b7326429b8adaa65b3a142069324a5eb32442978ca893db4bd44f6530fa2823462659ccb325f314cc64852f58a6e29b256bcad70a6e3242976c0b1049a52c2974cbfd0a662fda971c0fb1f014b460598302a557165c8fe83c528154a8e1f683e50f963e0c25d8e9d10054a762638e9ca37f0f948df52938a6630fa926d54707ca493292ccbef18a60e1c6014a878a6a2a1a926c8bd099d49261f384cf260212fc260920ea48708c410f87f0a4831abc873523d85e21afa91cc60b1ebd483e118821f006947ce11892fca3a702c406284aca37f165c1f68faaa37b0dec4e751b3890e160a8d7d2170b1146b660491a98a6e2ada8c8c4bb1ea545d62cc94f8a04b2fa41c38bfc9ff7) (ReplayFast.packedGroup 6 0x1054741875529de261a349c09110410dce01883728ab300c409d81e909ff39bc51840a783ce03fc10e822d045e029a279c0c1015e0c0a053d17303d213cc19b8659014e13fc51886e51d2e02c405780b3050e158472f44ff8b4a11442ac40a7a2e6028c0188137260a481c06080af06064a340f48acd014e3592279d1730b4a00c41b181e9065a394c42e86610cee26242798a311cde3a5c07480b101660a1c3138e8321f61d54a7744f3826e13cc05791b11d2e147a154c3030ed903fe19a833d01fe4de498040ff866a0cf407f83131d02394c0b781230cba196432f81e70d261804aaf844d21f60aa427f8f950ab6511c44a86ef0162187c74b85f905a209aa377c255124513fe19a865f0cba1964300955f21f60cf407f928f131213fc05786ee89ff04dc2b084fe8ddf0cd4189865f0cba1964300955f0eaa3a5c2548dfa8d270cd419e80ff06263a0472981e70cba196437780b1015e02cc14381370ac2397c518812301460a1c0f38e811ca607a47378fa1153a07bc3498699216d2a760f480911df653c454e4e5f8cba196427f83cd081a189c2ff46ef83ce28c419e8e97066a0c4c74086ef1d2e0cf40f381e91f2a39ba377c33d02460cd41898e5f081a1bba72fd53106691bbe37789229ca7114437548b3880639fa29fc6250bb90ece14390b686cf0bf424f86af21b9079e1b381e71ca50dce2288e5083cf079c1b9853f06ce1abc459832d043a047472f83b3016a095c3cd4e9f82a6405a6e9cb1b0a62374a459c53f043a22cc72fc15d28d2397a0f3c36703ce394e1b9885083cf04840f34df1a14e0ec24d6c80f08d90d4e2d28f272212189a0f3c15d023a394c0f3853f045a08741a98657099e0f844ad803486a70d9c29f832d135a4d041a941e79ca614fc74f83670a7e0cb433f821d06a606d46f880ab03cd3a7e33f832d06ce26b274dc3e108021102741c5a50bfd3986a1f85269ca722cc29f821d06ce05741b9946d023a500ca464557889e155a5a0cde50a6e2d026f8c36702ba0dcc08e948d07c248526e1ce6f2af10f4620183d129d936666f891f7266214f470549579dfa1b9a410d05720d23efc90f8ffc8b43142c2888dc28a7f0d9c88d8825116605749f294cc82bb0d9c29f815d04ca0dcc4a483b08a7f05741b9833d221a0ec40ae8373067a011c488415d82ba44c429f4579892615e21aad21507923a120aec15d104a14fc33f8367062216841aa81fd213a1bf41278820911300c494e4821a42a047494b83c92229168629f88250cfe0c4409984bb242a3e0c10088210b6639aa0aec957044e1684444815d05d60dcc2d0836707761abc29f83b503b6031c2a99348959f48541e28e8492af16841b38acf0d5e255a567c2eb06ce0dcc19e911b062616841dd88b3062a196432f86af0a7e0ed48ea81db09f6031c205948c935b2b3c1a845a18b424274188853f1f0604744d68d99015602d40f34d998dfa02ea4d6c5a1104a0d9c4d68acf84ae0ec24d6c5a1062214fc33f836706a116861b385a1258214fa4a2d51f08221f564d684f88b43168445983670a7e0dcc25d87d5043a08b494891728fab14fc25d85a111660d9c1b9911b1ca6133a2d0c5a10faa0bac74f84a706ce2514117851f061e18ec8464945a23609c418982548b4322cc1b3853f06e6251420685a11d7e0c54189948c928b0dcc459853f06ce168475f867b265d1f561b3853f0faa0dcc19e821d159e0dcc19b83150cba196419e84bb24a21d5c7b3955e8fab0d9c4a28313065a09ac3ea8d9904a91f564a2812311661f5432c811d271e14fa4a2c11d024622cc1b3853f06e627144a24e53a9260a326d8c0cb24c905de23c84aa804b05dc0124d958a323ad2008c0112aad21762cf903710ba00d265ec71926e510ae2cf8ebe885310a465e842b084e3ae265ecea9085a427a4d6c0c30e19252641d8eba91773ee47d88e608a7f073429f46ef859a09d2214d0a3217210a475e463b9b7a36542488db08a7f0d9c29f42a98c360aa22ebc8bb0ddd17566928e33072232f229fc3730a7e3a5c17d80e5076114fe1b9883f06e6440c84785d5292614fc729882522364bf413a88b306260a344c4952505d60bec2eb851e8a7f17541178e6b06e6175410e87550a7e524c84791730b4a18ec4a292ed1291253674d909092934a947b385fc8c7716941b983110c760ec41d98f670d5e444c9b94755a926022c1e391728a7f08bc88185d505d60bec29f88b306e60874a499173078a00c44c492a71bf2175e8e5896a8a7f0bac12b821d045e0dcc2ea9493220642744d6811d29664a9c3758ffb0d3239ac05d85ff0c4e4a0423d85830a3e14fa2ead08f22060dcc90285d5104a446c19e827504e222cc32f83131312048c17582fb22e609542eb9107089a12ac75145d586e60844116821d0eaa25244a285d50116397a4a2c3b31e961abc6cc45d584e608ec90285d5005a02ac05c841309563a8c4a245d5a13a04741b9946d22e602ec1eb85d51ece17da4a4c75504e60874116908f06e621fc97688b328da45cc2eb9107089a1144a888ea30485175e2cf83d70bae175407a85fe8eab0874116920522060dcc17d89490116441c8b9844d09563a8c4c4894906e60874116808b22e61134902910705f612ac751910304ae0bac4a68451006245fc84e92a7069e3fec3aa93411f02)) (q (ReplayFast.packedGroup 6 0x2a720dfc69b0d3a18fc783843705da06fa54ed2150d02187430f946b037f4854267926d0876196c0df880f0935029e17b827504e202ec86791f51e4e004c053496ba892248c03c90cf05ee0b3479386370066187409b8452929348ec8d545cd80e61a6c1bc822f0b9a4ec42cf861b0196400c1689262915b012c03c4723894a192227fc75718b61c8a19cc33509a10aa603b90ef0bc908be039869b0d2e079c15483d9067208bc1f38c62867301cc1bc82a9045e0f8434e8ed70b3e4f9419c833312910ce60f38339268a3a0216ac69b0d2d0aa60398a9d05520ccc07942a9953a0b5454e84ff03ce08bc039869d06f61a6c1548077099e49b432d84bf0bca126495f93728bcb55240f2858a855301cc54e83790d3a079c091811d099e49b4154865b097e22b422993728a7f048c19b44ff953a13fc07942d585aa0ce2079c0f309a60874116833489ff01cc199822f0d3a079c1bc837b242a133c0f48f950cb612fc27f807712d635941368fa50a7d0aa62f282a89acb25ac2fc82d104d9316e2d385e4953b13540398333065608bc34e837903ce3b5c2cf93450c7525aea9483028c77048c3f842a9876654a415442cf9a561052117c073059e0ccc2e68379043a08b426a822f0d3a240a154c2a92a2a09aa27ac69b0d3a13d426743138be6091682e8245041d0b3e2e682cf00e60de434e81e705aa0ce409187f912460b3431d90cf20950b5603983790d3a079c32e8313076602c4a9482d52a2a09b23fcc69b221a1fe2079c0f306710cf62cf945d0679173603985cd0d3a3b5c4a4d4a709a11736039869d0666048c1bc832b0b9a092449148ff91fe0e441c48cce91ff31641c38c6a8b9b167c76b83630b9a17e416882872a4a02c4a5a45cd8b9a248a167c07306f20b3c117822d043a0ccc34e88ff1206241619a84d292070fbc0e987e90b4a1c8a47fc22f045a0874199869d1dae167c46c81d30fd217f4a2e9120859f01cc34d8697059d179605d85e501123c9a457cacd279e4f2429a8f3e859f0b3c7598338859f0b3c53e48ad818a02cc85b8303040a09aa167c07306560de41bd869d03ce2dbc21584bb0246047449180a3219e3c9c77e935b059d22a690d910928d521c640a86e10a4d2086410806490bb424480b81491f5d21462a6814285ab0b3ca81826c85531bbc16782a905aa09aa410d16f015e452a3fccf3d0b151fd671185331bc91db62c785c324f616b23aacd211aea0e0465d4723a6e603141d946ef816202cc31345e5817617c42f280b706a501ce0e680728d27169425442cf859e0c0a29fc43b08f614fa31dc8ff0c4e4b447a54427884e241229fc4ad00ee1102213d2230722316c668441daa6e107484f842121351076213841d21510f5e22883d6887f4714a85440d8c0203fc1e8c61b00450f2e2a684f6859b09d41668270865b432431d4315a5ae0dcca4641c5838a070c6b941bf9f2a13ac2ad9446814f18e421f407380e6029c10e822d037e0cdc96b80b9016e02d4045808910a2079c18a807703ca26ac19685651cea161a19bc363293d0cb69d884bb242a527c21a92c7262a203a18ad117065a103418a43358cb6203c1b141bf80e6029c0f3821d045a0cd419b831d1c9206fa18ace8106c60f8474d83d1088106fe9fb8e8081cf13ac0df811d01ce02ec18a43358cbe0cb426840e79d02169429f94ec814f01cc0f3833507d6197c32c831301ce029c267949f015602d405c92d71d1607940b8858b0aca10cca6341c79516071c52b40e7866a0c4c32f807303ce029c267949f015602d405b81e513560c0c13a826d2036396412a40a780e6029c19a40ad903e20cc79340a7a99a256c9f24073814e02b44a48e9701d216140598073015e02c405580e7043a45cc1b184cf0eaa0f2c113858b0d320cf695285fc81cf0cf419a83eb0cbe196407384cf051a04dca6385648ab355546a5838121c502b605681e7081b02d405581e5258e13fa18ac4eb21f606fc45740ad814e02b411383150d4e4c2218ac0a7015a247c45492770cbe048c267828d044e039c18983150fd219744c486050bee147c3a991cb103a4152056c851014e079c08e8123015a133c2ac83ef026e1b341e583c5078e10344b9863d050e1a4c8e192310bfa1a648a94693a3aa04dc87290f10a3e2622206c1e7081a34bc27f45df8b16161c6fa840a8ab34de491940ad8cbe02b2206c11d014e079c27f870d240e46442c286ab2395102e8e584ab018a0a1c4b540a783ce029c0558e9705ef4b5c96380b9016a07a42b082f710e222b447692bd12050bde3fc852d0fe904de9ed86ea81cf197c9bc84ce814f029c11380e705ee029c93b865f062622a40919173044e196407381e7062a197430281e9026e1562073ce97008a039c82a4137a64a0f34205840d26e503fe065859f054a186c81740a781fe08b4117821d22e6029c3009261026e3a5c07480310b4a12a40b78989079a53ba09bc0ff043a08b48b9803103ce07a409b8559827613fa09bc0a7251e03fc10e822d22e608bc0f381e9131204dc0f384fe8953180439185f682df1fa43918f86826f16940188137018202bc061828723ea36c425487551d45029e07f821d045a45cc1b180a7006204ec2d2821d03ce0dcc0b785591d2e096c07480b101660a1c34986ef0cea55cc2ef8699220e557a377c2870c4e) (q (ReplayFast.packedGroup 6 0xbfc02283111cee1a0c17f8045026e12ec268811d024619fc0f38afb062208cc7c18c5b01761a64055895b080e179429d84891daa057a09bc137045a087419d804505fe2bec19a84d1023a0cdc201c0b5101e04e4aa74337886e047419a8e81099e13fc073869914ba100c2ef80ed081504de02283b90d3a0bfc449811d02460c4462d813706270c4c12383510cae133c65e80c30f350c4e091811d18b6203c31d80e7120504de17f80451126048c08e83b90d3a316c407869b0676079c57d8311097a49b47288437026e0f6418982471e4e0a1419b8a7b150a37f422289af279e15cc1c394aa888b29e46b783871a3510de96b92571ca63a02206c8571de5101e0b8813524a9100eaa485830aca0314243844d254a3a0a1f5c3d925e10da62c18df50bc90cee17f9090866f12f426782a91cc644041354233a5ae08ca197c48726e50cae59f936716750c0e307945285ff0d74022405180a2208216aca010a6a2772022c36f00890a560e581c3166d011616a8045123e0a5216ac1e7008a0a5403983691eee18048de8c61081a068477383d9139e15641978994852b079c14a82cd8eaa3cfc7b84295859a14cc47f428d8a663522124d3db0dd907160e2822703962cda122d265247e547c2779284846702ec7e3422794ae07145804119893e1aac2f2404b8fd2133a022c36f03ce01cc1b48f77009601140398249044e0de430283eb023208cc19481230a7e02eca90828304890926025943703ce068414682491a6636141c08cc88493079c025943703420a341248cdb18ed0a360f386870f521ebc3d9877d0d821d3c1468c610b1e16ac1ec942716062dbc51889b915990a360f3940d18c23b9c22b88fe84930e1c1c48c64834b087419b404b839a012a08bd1eb018d012e0f3804b24ae1562025c121008a01cc1988329009609841b48269238a0cac2cf8ebf03ce045c14a8f76822f471408b84350bba2dbc77d85590be61baa08bd26d0ab1012e03983290662167c02281e700960474091811707c213342198661051a3a240d28e80822f167c75f81e7088249b42018407022e128416a8e81034a092216ac0b51dae07942b294c88493167c124820f050a51d208bd2b5095a09bc05582491d01012e0f3807306520cc42cf804506d23afc08e812300960f8426686470cc2173c2e583f10cc609bc7438035041e0a14a9082770606045c14a82d50a6e2b645a3839115dd0b566f68c970712355214aca310a16109a08bc2d7115e3f0c29d8f770d121ea43d3871b0e5e2dbc5668427052a13a404788ff022d039e1f08e8080971114022c07306d201140f380e7284e01cc1b4804503ce012c4c482d5132a15620dfd26522f617da073c3d9037e2622025c07306d201140f3804b008e3cf403c80b313120b5420e8acf0829012e039832f066201140f3804b04ba433c073804d0146181443040e7a19e1edc77e8b6e809701cc198826f009601344f9404b80e60da4022833104de0cbc073860502320acc4c48283009601541f58e8118b61fa41e285f7295e4dca025c04b1311039e4c4804b00aa0fac36683ef078a147c077840a80970044214847725050116025807301ce099c13082ff06f60114090819d06761ffc0ec81df0c4a538217fc07301ce098417f804a86570de482a42ff886e011c88683291e7a01e40558f9d0b0a04dc6fa42f7890e1592073c1cd01cd06962cf82492825039e0738eb300e60da402580e7124a26240d282f7124a494c2cf84d124ae10dc32b90ed04b209342ec900506761a741bc82d123fd0bde039892509a210dc28f86570cbe096496a8d2b067506962cf899509a6195c25f940b04b209343f9869d06f2274c16885f92a3247fa073c1e70b3e01cc1b4898900960cc4194832f02460474215813b034a133433087b90a3e1d4c14686051d120acc15a90f721f20a0c12e80ef0286039a146c2f7051a09ba17bc59f04920b442e987e90bfd0a3631c85dc834b01cc194842b06d226242148011099e11dc32b92d4809701cc1b481e700960a34134826704c207340d2898909aa0b561ec81be834b01140238f3d00f202bc377870d2a263ddc4c481a50a2628c20d2c1e9208a430c7949077204e42e403e8291034a119a146c1cd00e60da40f3828d03d20b520e3c1c713e10a360918989094e147c3dc82f6809701cc17f826704c20cac76294271d2639ec025828c886f13444928657292d0cae0f388ae85ff07340f3807306d207a417b86cd1cd6074c6408989012228c484583c502763a043a242f7894e49b4214824285ab24942688091098228c409d8744859b4f2c2998d5707023262117c0330d2501ce11787a500e60f642e681e706de318a053c04904ca1c8a039c4d5045e01cc19982cd0b7a01cc05382d507b217340f38c62859b01cc053869d0d3608bc2e6833300aa0b3417b87f900e61a7434d822f0b9a0ccc053805506560b369ec82ff00f20b3217bc0a700aa01cc199822f0d361a7417b82ff00f10cae36682cc85ef079c039837b06f2029c11786cd05ee047402a8e8105db1fa434941bf83423ddc5188c6125e250dc28990e0814f01cc199822f289217341bd869b0d3a079c09180a7129213d490a898905fe01e4166803308260042053c07306f6048c1bc869b045e1a7419982ff023a0cac2e681e712d6485405381bf0f4a) (ReplayFast.packedGroup 6 0x848f046bd8c0a1af24a4c39d1665205696b8d8e828720540a14909835245f2482c0c52a89138607e84e0917314eca87416fa5fa1a4c0b7860d00424f2445c87c10a76224e4dd925682df05bc17e86ad00424bf445085e491033bf4ab847b58efa1ed20b7c88125fa375c44093c9110250dc010839d112605ba440c2fd0d5a4bf444088a10042239658b94370d0a1ea43be89050f69220617e86ad1102228624f90dc86774b9c4728a1f17be0cec6184881a86e1a143d4872d0d26183417e802125fa242444089490f8214ec4504909a86e1a143d4877d004224243dac94f25ce1ed24a7cc25189e52dc60a4909a5fa00843498909129318343e0853b286e1ab43419381251a48fc34085ef1f8e0c140848837228a043c4ca89278d9a0c6a484c6930c1a1f0429d82fd11430fe491f85f31df91ed65e38909174105be342816f0f521ed45008b5311422d9a349c693107d247e3008640921352dc5d749058dce2c5ca028ab88bcb37442f249038d2648c2472d2e7109122e66eb86e7112750149e14881951e2cfc6248ec719810dbe087836e90cf06cc946469385fa3c1a08bc8d31b52045a174c60505d10fe61fc92cf0d252186307882a90af2394977484b8a6e2b22256c10f09592126564808f184920de54b8537169d13b693684ec83f3127c0fc44038b2e08d41f28803080646fa410c86710920e1c425480da5ae12f49368da7237d200e96b84bd100d1ffe2fd84ce8a9f153c227923e8ff341f42c547f3982e14dc55d47b994e64c048ba85fa8f370e1c67d47698ed2142c2838a648ed33dfc53f47558b32180c2fe915907f5094612883588ea7196caa384d28e47093c8da4177813605dc3de470d8a1a144c54645fb87da0f9440145e58bf614dc2f247078036047c03246f7a23a18e2375c1e106ee425a0bbc0ef02ed1a4e357858a8c77249422484bb20663a74092463983c2515c4a94637837a4a32312c3a50d3d188e0eb83b08bf7279c289850b160d179652d8513129d177e1be82f111711766a188a168ba746642e7d3d1281117363ed918f245e010c07b81ab0ded172e5ea853317b115ce9e8932089ff13fc62145598a662d3a2abcc2529ee305229fc38117dd0ba682f910b06fa155c44d82e905020ab227fc39117d113d62868b5289df123ca178c0c895b1a1c3d4872d06dd119e65b8d1d072238a2222cc2517aa10de1c88be4883f0e74a9e440b872233f2203c47b090e492a201c2832a4247e4311845287a30f44286892687a330a42838c0c87732bb429b8cfc86df438c8958ab886bb2d5c5558b6b1d8e28121aac09701320d06312815e86732dd429b8a9a866b18041e8431387f6230c14380c50e3102be057945e809f079c032804f10410bfe14186bc846719a440641f7a2ae1c1c0fb422da59e0fe42c5421d8b3e0d020f3d2ad22cd06960d28ad481e703cc2c141a58a22140c51c416f8a6a14cc55040459406142c5d94021808a0d741888e7700410146032805128b504de1fa8a62824754d46e0411da10e41fc20f94ee81e7533c8f24021839a0082039c25b069d0086079802105fe01ca079d257004101ce03984bd25ae0dcc08e8769080d008617f807301e6008409b9015106e485403984bb09a2048c08e83e1046504de17f807301e619fc188836f06a9046648484a881e70bfc03981e7062200840798137023a048c20180bb02de19e40d2811927a9069617f8073026e048c08e8403017603cc0d2811d05fe01cc8d3836f06220ee434e8312826f0bfc0398893043a08b419c40f385fe01cc18880f3023a048c20180bb026e05be1a88661048e0cd209bc2ff00e6469c1b7813701e6048c08e84030176195c4e4816f099d0f5e6638e34826f03cc09182ff00e6047420180bb234e0c4401083d7043a0cd4330867908161a6409b8d990ab60244860413783ce04da205c2ed076602c4a9494b087af01cc8d383b90d3a248c176c24704960eca079c2ff00e6469c1b7913d11261a7410e822d01e60bb4481435787ae00d208cc35700ee04621f7cdd30a6e50ca1abca670231028e9ce88e10d6a0284051826f01620d3600e8254867704b47694329865252b219bc3e913290c562fc85fb0b4a114a0b8c035110203ec27c40218042469c0224137826e37d40bb85e480430dbc0104137a2a6030c0b8402185fe04dc0108f5700e508ce33f8311006a039e12383508043008410e822d066a011417f8afb026e18040f380e705da2414199811d139e0c5419b40e7808a0bfc010821d045a0cd4119833b0672047420180e7099d0cee18883568467008410e822d066a011417f8311026e08cc4d685a515f6134421b89911d0108ce168825b04ae08b410e834d04660ccc48283ef03a60cea119c601227a273c119434d866a18048d584d10467079c57d81e9066a0474201863704660d342ad8dc285db0fbc0e982ec87af1b841eb433b8eae1a4a010c04505fe224c188921903ce0c7419d8123023a3e0c05d80ab016a07940104407912604741889219097a0dcc7408247080d0cee02282ff1126047409181e70622486409b8601067600cc12383510cae101c26783ef12920cda203c79b069e06f4915928c8677011417f8893023a048c20180bb026e0cd401a8fcf09510cde72693eb070e352a119c03508a218da0afcf27011202ec4c98034826f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c14171441f96160b8a1d2cf010b823c7a1d1c58f25710b8e01082f905c62f54335820f04221a1c3d4877d0b620f64a7a42e3841e08444bc853705c62b221b9c4d300a647a4092436f8d9a3d7217cd561041d073e1ec81ce85c7083c108919b0f521df42d883d90e5a0b8a107c20f25fa4cf410792fd05f200fc6a78387268d0be610792fd267a0be497e820f0a6e0e1c574433b8a9a224a17cc03f25fa2bf4107c021041e0be419d8c25163a4bf468086f10612379c2cf836f0cd2372c25d8d0b1f2d0dbe8c28531021e495c6ea433b807e0be419d836f0a62466c3d4877d0cca0ce41c38cf5146e044c8c2864f26210dbe6a58bf7199e0d769e89150867700fca3b8af486730e1c5f242f980420be2195c1132a550be619582f90a6e14bc19c833b070e2cba19dc3390de214dc10792d7097a0dcc268817b021e45446c58b42867314dc1078af12aaa20648cd84bd06e61ea43be91811dce16ac575858d02f6201a195c2f906560e1c425432b8a6e2aca17cc03f041e0be429b8d4b156a1bc457f867d1cb90c96306882a85f314dc56e420f85f20c9401f820e864b00fc47f42f980420be4332866b15b50be629b852f05f21a1c3d4877d0e5a0c942d5864f230a043c1959257165d0cae087803f24ae438c1c48d4a864b0f6417142f995622b241c88ab285c71354936836e85a71e6c6a84291a3361ebc36087810b1e3b9ca06841b0f89093624f8023804646ac30e95491129083e9cf8c9882eb196c29340a3932a3432020c021278500fe01f92fd1bae010401f93c88083083c0208511049a14d44f24041852200fc05182f1041e010453585130b42363425d867b081205d49c14041807e0102148c03f073a0a441074041873a0102148c04114d63764a1085a0808314dc02041718dae2f02051c0a30cca00840b8424d807e107a107c03f2792028c01f839d226a1ea439c953d049a0dd4178820f0a6a264c25e860525fe5194156839104ee0a04568922f06c2056c293852b0762037c441420f807e0e74107424d93221df414885351326093455042918efa2e9c6e6824d864a556c977420f8cca0104535956319ed028e010803f27850256142820e811f123c7ac867d049e18343dd842e807f023c01f882525fa025433e8e5d162d025697e803f104a023c1b080a3278240c404a8b1724ae3e3c9a340a381423742047d4d3007e209404780a3052219940b8d19b0f521df4472896524ad028e1b080a107f205c4051867d1cba23920b8cb5b143e30c4424850b1e31028e472926d294a2b0a050c6af0cfe48548c88449124a0f84092802f005203ec0b888b10aa623ca047c08f007e0d8441292fd1ba2028412680a305231b5c5d78537155d028e01f882525fa374405188e4849b40c481f82170d0e1ea43da8c7f05a62eac5d48ba30b1e05be30792b881434bf401f88251ba2023c0508ab901470dcc2cf93b8814337441fc836128821ea43d7877d0f6a1b0412682d71586028ca288c20811f0bf435788a1011d025659f8a8f2ade558c694408fa5fa00fc412809506c20bf4050808f27820a4481883f9162e27b46ef8b0d268e29dcab18aa716420fd42a7841502de40ea047c08f0d5e00fc412836105fa02841488095114240c417187690f6a4d32171d40518fe0b4c5d486f106710b4e8cd87a90efa501429b94b71551023e357803f104a0d8417e80a1012a0a441fc88a1011e09368cd87a90efa2394126883685230bf40ba424d8fe62b0c77393af07b226548198413014630241fa816f9e2a0a4483540a38a6e52dc55b408f984a2b245ad808f1e3502862248925223204948198029102502561b086af1cb501160108ab8807f4bf4022803f265a327c01093c1162e15cc56b40458d5e0114a6986d70dce12f49c08ca50d0e1ea439680950a6e49ac54c409593fe2d8c7638aa0808b534c010803f15724adc1fc92d70d5e4e0425e88370d0e1ea402284cf11263e44697853b0aa20cec3e088f30c1a0bac1269098808b008455c84bd25fa3e5a01fd4d3007e50dc0b792fd0042011429d80950d0e1ea43d3877d21b6240c341868124ae49b475583d929d216342d5955d0baa14dc19540958d5e0084a1b8925270212b2022c6af014500fe848803f0c1a05bc97e80210d5e1bbca1b80a1012a101c31390fd01820b4c051853b0f82011435793811101028e9a48893120502560b7803f0dde0284a1b860d00421abc34186850f521ebc39686c1080e189c87e80c105a63bec1ae862d0912160c2c583a50bd6011636c8564807f05bc01086af0d0650dc01f82d707460ea42f5858b091201b458c403fa86e0be401086af073a1a0c051803f008a0e942f586d91359011605192fd00421abc2c58045135a1abc2c580a3242a10e413790cf12ad0116a1b80210d064e0493692570d020f6421c8eab04de53a4867858d1dfa39c4022403f9e52430c83b9045019a0afc3c58291007e0b8c39286d3012926b697e8903962e2394ab886d7297d23968cd87a90dce4b9c55c46d9895a24922f5c69f2702495c3408eab01fa17aca7445e58062007c36c42f9a5fa00842f289bf11c905be0b7861b120505be17e816f05f244cc7b290cf26a11a4e30d869286e712f41b94993964a2c4a482c603120907e635581f8932314b4961496ba1ae49ba0b6c65f02d9254e35791ae929f) (ReplayFast.packedGroup 6 0xbec178940108320d841ce81ab004a176480b803702fa3c6a012c36109d6405c7509067207e3c6c7f680d1004906ae17e91710db20832021c0f905e20b4412b82fb05fa00ec89c841906c206ac1bb82c303ae200492b846100850b0e0cb819d0e4a52e2021c2d70ab64fec750909320ce40fc7b681b10e0a37bc04082c3008611bc0a892fa835703e412b9139035508361b0820c84d71b5c7e041e3832e077639284d081f30d841d880f904f23b3c1a740f986c20ec407c86230db254fa0dac09d26b103e601d81b506ea0d8407c954f21d6092c1238f67076209d411481e304d6077408d80c707fe4422135d1130f5a47920f1c36101f245a20dac36101f243ac123879b04e906b608f94348357083c9ea40f986c20ec40da93411e8d01c610783ee8077182c3578361067e396c01d83b105fa0bac2c5858709be139c0de93d7069e3e8c73782d1202e3a847f680d51f5e419c06880f9035900ee305836103b600ec33e824f27ae539409c403b8c16076c0f183610076443403c801b027245a201dc60b03b61abc1b08e5b219a078c13583a700e22004203846105d60b4401d882d2a1a3e5a01dd24b007649f40d58fec84d71abc1b08e5b0ea60d3c13581390fe700bc00d82388ea70d8412382750d9708e47ae943c81ab118420a8627210e11c484a4071869e09c4888813880773a8402e908d01aa0b4412b9067207e02041618f9f00761b2c038846f210e52cc74c460ba27202441b09090846b4084816862b2019088e1118235099d16761f387530b6d088e305859d044616ea11ac65b046a0d8a242c9eb09091eee0d99336879f4a140098413079e14923dac67928351e8e86681070c751ad635a88e1273a09d23bbc603248115a6a06856926cd1bde176834e8af317c42f98a5e890b143489a87b10eee50642bc41078cfa165ca0b824f2a76121408388010dee4aac9024107849e165c33e81072a7626a490783c524091a4633c86910d323cd498b8597049e47f408383c5241d1e6e11c8f5d27751e2e3028451034605c2011c49f0d56008a39ac53523c51c9686f95388e0f197c18b831902f61344a1a81248def04d41a746e7a0663f322ffcaad0226281a2f2d033082516960838034841b030c06080210c4e083430282f1076206d4875954f0bee32f4869420d818603043138021041a1a6434e83b5036a43ac1a7954f048e0b4494a85e50bfd0836313820d08a600cc2d283b28db3441443344e9862e13a2226c11f28b2134a222d48b1d590ffe22683e107fd028601080a1124a112422281248da70e4c1ca87c88c6f0ddc82845eb862e091c10092bb1ee50cde08f833681434334050863a8bb3040c31b84788bab265408f811b01760d5a2e9c17b2869173609988c68b97093c33e807507d20d44138865f2775111618c80fb088916865d08217182913fe8c192f0893b1aac24e91b30c890cb61968e271c1e36f2274c21b290512b60918e38892b37241fa8de488f312f4730446da83a38aa233c5d90a2250b2222c24f275110de0298238883f19949c5440ba5e61e5a1cbc28302e10e3e2628034868b0264383432f83b60ec2155c60504390a460638553080a216c9b5865f08d908ee04482aa80b30264114807507d2047c02c40e7862e039a075c0eb119d068e19785f682ef008400a4171a9b2050a085c7bd013611e425086eb0376042a08bc6ad285500de80b8ea11cde3ebc78d81a3006d042e40083b6802b042c0bb80150b52045c6fe93b1242a0f647738a92822f1c341874015883e05dc08b810b05c60ddc0b98171184a37ac64c8d0112ea37744b8868b0f5e1b043d487390e5a1df4378918f2332379c10882130432043c9f5852d132a1c041ec82770b5617349178591071e044400a816082e314cc085811702ee0b8c7db868b0f521cb42d48d2119761bc48c791990cd63894108810f27d600244ca814102e2321c97f417782ee08ec2888533144e0e4451b423b886e0e7408581170512466c0bb840b0f4e1994299872f0e6a0a44222830707223eb446e8a37072e33ec9d88cf3191204b42a0860d068a13a411d8fda872f466c3d390db0cca150c9ab860f1f0a06c494d8495072e4552222d19b0f521cb42e98c588523045c30284370d06466c3d487af0d8205dc20585330e5a16a41878291092614b4316860d08ce0e4467d8cf5245a390c222912a88cf18146498c59191a48b496f9199088b084408792ff1d4e265221bc1770a661112205c41f086e102c64a44378a6605de08b810b086e05dc33282e30b5205c4187893f0a26043c8a88a3c886f042c21b8c8f072233da21bc41f0216045c233919b0f5e1b043d487650efa19941ce82e302e616a43028171061e0f7c7ac848f1056479c2c6806d0c1a18543c593e30bed05c673382e3086e0844114821b253e0f640b8443785c6181473382f106ee4bfc1568099050644bc0b8c3630d06134c90a811b01760c6c33080090d01045e085811702e250a436b93cc82e305c462141178216045a0bbc5a9142a285c25d8513099e0c3c9d883d92921045e08b84370dae14cc0bb44378b9614cc21b417796ea0e445b14117822e1b5c5bd839116cd045e27f85ca8217534c1718177095a0bec17586eb021615cc0dd87bc82171bac46987a3022e0ebc085417785c6107c0bb84ac8ae71bac37b914a895b)) (q (ReplayFast.packedGroup 6 0x36921c6cda519c60e1c67182bd0b5236947988d9f127a24e469c92791b46262434394050f5e2e641b086c106ea0d3c9d68da0869f4d5c307862d0da6503a197c36b215505569738154857b0e3415e42c38042302a15ecda5065e36841a782890586183449e89391b461994a0787c10d0e0af40d887af0d8218b43e483a7870e338a1c6c675071a36221a7c34f1b4a36741d38c7d071234e40bb897d1b450e9e5cc802118160d3c6ce8da5280a40546d1434fa49a0d3a1c6c5332246366a1a7cc7d1b4a0cce1c88ce2865f186c161c2c31b460084605832f17320ccc36b8d9c866b084497e433387f6167c197902f11850cbe30287510586368c187867d049e0872161cda50cea167c4be85db1a72093c1c48c7c85771a9432042a389b6138c7df42518cbe195c128429597a6085c5b04271831e0dfa0b1c16321da160a112cc15231e33c20cac6872336065203acdc100ea35120cac6671b7501d61c38cee80bb181c13883d500ba114c90292fd09021d54953864280bb181c13881950c8617bc2dc822503fa0f5430d8f7904b60964975805701161f8c92f86a5112203ac1f38747004201d402e422584e2065432185ef25d60f9c3a38225112203ac457400fa0de418c78c9013001e3fa2112c60704e203ac0ca8643090217bc1ea92eb044a0a542dc805701161f8c94683e70bb240aca7180490bad0a56045860704e2065432185ef0b724bac02b83d50fc6497c35280eb2aee0242112c60704e2065432185ef0b724bac07591ed07ce1d1c1124287a48e2fd20cad2fd043e06542918758832b181c2cc85b90c0e0f5404582870d36065414a42878c660a1a150d2f716d90a1e3038286852b149c265920e850f1664a93419585fa148497e860704e2216431f85ef0542022c97583c7004211a4151837f241e046c0ca40eb84e2022c30386ab24be18fc8d084810bde4bac2dc871900ae0a1c29080eb26c10a1e9c98527043e1b82112d28d097a1d64112889284e34bf410f920508ea1c6425e82710eb24a32084c661040204243ab42718b32022c13882870d563d0c282428788ea481438c86070b3209e492b8287078e022c97e80030cc6043c408874704e20e3402b82110a76039ca9687e3052a0aec306863510b20ccc0f582c3065e2d643628b5a865f4d949ea42c3865e0c9c39590db05861a8c2898bcc865f13d45ac42c3941227dc1c889f885774bf42cc86071e0e4d3c15d429581ce0a2414a82bba4d218d495285f8852b043c1088f070666183414a82a5864e4f0a14ac72b21b61a8c9e4428784f2022c3a38271050e187c2828986850f481497e8599071a181c2fc864126da1ab42bd87572a5a45d44e642798b3255da138c475240a1c642cc85512aee47ba12bc2bb130108367b48f3480a3495c26884d509820142065cf57019605dc010868329f5032e0bb859f103e186c15280cb0d0608343a5802f03fe082c10287dd138a532c48d85dd066a002487d85110a0617641b686ff1451083608f817b24ae195c4cf404f83b608340da805300361a6c9df804e829305240a58e78841b083404482278c0e1672106c74703fe008436541db83fe0a1c953861f123d06d60ff8021047106b627f9366835747e448292a48353085c901419b881219ec992417d88b243fc1df414fa9ce1bbc9ae8626829b1d14799814d119a053c72a414d9e6639047224137951a28ac1c48a4e823b15bc53a41198a12109a07cc19d0f76066a079c9730e85039e058920081ab27ec5078a51280a2962069c415082602cc7e540d18dce104a03aca5d2121017604881e900ba404c0a681c680bb024402e90330826420a02ec09103d2404c113907b052a04dc4a4405ba02a29f201fcbbd0a662eaa01dc47b0c4d001e1b08037000e09e48a68361000e00dc305803b0d5e181c99f82fd014e09ca01dc3610c1600dc91c810725fa00ec02480b10dde4a941fd403b86c2001c01b860b2472041c97e904f067e09cc75092a720ce455c8b286c7219a0fe478d819f007613542f2811c807716d402d9217202d001e01b800704b64bf2003c037249244e41b08a7d219a0d8401b9139049e29f491c82d10076092c97e8257065e001c23080d5018e181c4e784a51f89001e750805d20ce0e7419f832f20e2001c93880d305723ebc7f681a9121203448b68e6e807700dc01d825725f900ee1b08037048e09d411889bc806f0d84012803b219a00dc01f827902f6049407d834e808745dc193403f86c200ec01290cd006e1abc89c824b008601d412f825b024a0cbc01f80fd11e642f41f74043804a00ec127824b048e0d8486680370d5e396c21b803f01e60ebc0ed8e6306c2433489c83ee806f134426a865709820fa407393f8804b00ec012807506c200dca45824f0f96269201bc03b004a0d8401b804305e2097c1a78103268240048db81f081a341c489d884323723c6a021c04306c200ec0128df1006d010e1b0803b004a00dc1238075286a0d841d893411ece01d4123836304b640cc88285150a4e06d41b0954f048e0b4408c83612a9e1bda01bc075137a091c13c84d0804b00ec1b080250cfa093c43f80e705e209c42e58238804b0d8401280f904f213441b082fb05e20d3c08193410bb203ec01b8377023e526201bd13927ea0494029803e804b010c07c8257048e0bc401d82d1035a) (ReplayFast.packedGroup 6 0x28c0108be908de035c68c92c525fa069441340d78042028ca9184bd03ba519408d811f08de23b406b867f0e0e02fa06bc0a300422fa47a88219042633dc0ee9465147a548c25e811b023e11bc20c88e911d623b468181a50cd243648a287a90f5e1ec43d9864f060a0c343be86c10d861d3c2d5887703920f7422b8d1b0d721b24316863102ae0564308812b01ad07760108be9124a340c3348687230a1ea4327877d0e5a0c9c108952325fa26549228d18814733dc237810f0a5e3434051881507b20f9c9d98d1a83af519468e836103ae047c08d81dd08de23b48a4921483bb008423788ed0fee00920ebcd2123361e9c39790db0cca0ddc0b9839d067e249468181a503c6075c0ee84791a1a156ca0885470c2a3dac25c91a31fd511be36c8d1f0da61b143778c5f004211bc5f446ef80422fa436c8d1f0da61b1467386ef282e4bf43068cf704221bcc68e9369002d1bce362874728c91bbe36986c519ce346c3778d1d0c0e1bcc6818b150def0fd485646f38d8a346c3778d1d25fa23b430392d31112483a377c6d91a3e1b4c33386850f5e1b046738cf710c2348236cc6c519ce23b41b5879906ca1a643488ed1162a346c9068d028da71b4c68f90150da6347c6738a3d0a12340c33b86f305991b4e673851314791b163628d1f06d61b1468f8ce719ee4e941b28d1d094e25da362c0211a321b14673868319ee0f7c5f48d212336501477387a916f6346c3be86050b62084410790e90196347435884a7091e0d8484646cb9dce14dc68d80cb15cd1b1e978877d0f2a1dec86d860f135e4d9c1c489990c5d1b165f48ce70b52317c1718cf726460f7c0878ee70a5e346ca9180a30012167c7e381d3124d0dae362836b05991b1634b86638d520b32321c60f281d18e6519920914450e961d28f2e8c3714dc4f046178422083a305c535150d17be2998a368bcb008423045df82824f722bcc53315150c4e850831288c3179450d8579143a177c2308a188bcb284c2998a1701d628642ef8a1d0af349e45078579143d177e2f294db0bbd17965058177141e0e2450f45df943e285c0508579141d11863eb89df08c2492450845d987ce493c029810088c317643d786c108c117668cd8a1e88c3284c24792fd0c6217642308a0e8bb30b7411589f488c31ddc23045cda0ea16e20cfc33f211a3a848488f1b20ce413c216819e8b9719b43398e0a81d71aac97e926901d63cea2e1cf1f084a38fa2cacb0f0a122c8a2c4ca6f231227c22bdcb83179a0e1c5c9453fa0e6414c7da901d26563ac21ccc1b1073104167ca9463020900566108015252505ae33f84bb124a3a54383811b017d005600a8c2d02d610ac00a88991436144c1618707276105ae6258899298a49b492b816b07b203f47738c4525fa0f94907416b802a49b496c83d929a23b9c1f38c44802b2264a618c37002a14fc629880d02d64b640038589180505ae61094c3186e005497e85950c1a15ec017854f0c4e03043019259248205aa2bdd4c3186e005462986c50a764bf49df857b1841165646193bf0a420fec0ff857b82e22b1229fcc5317ba0e445f74015988a15ec5ee80150a7e300a2bdc57b24b116261c38bee8af7530c61b88990d5e31d401b404d809a03f40c381248af30e1c50645698422148e065820e8a2b2c8c1fa8b0e8a0b199c3b885c487ef0fdc2ca85c289ff00ac0448019011608e430285fc89eb00cc00f823889b74c148a184da82fb118c0be419fa2ba067a275c8b91df250ea273c029005e2322271c57d2a0d00e601c806f80de462c8eb44df9f36156a26dd4630a4d131628b90ec8203049408084ce88e7085c1a1927e820f0d84083446f866a43521cbc60506fa0ad48bc8099072d038669680e11c7111a634c837d012e1ca475b40e181c235fa134c2d722f107562ce874681c30384a6987f481c32d042348473098a381418e8e2d178a11bc66287f503c22a4409680e1219a2c14982826304d207547c444c58fea11bc35784492702464404d809f0c7111ce3bb87f488df02843fa446980423132070c1e106ee2c140cc80e125664872209c4bb0b9a3d6a09dcded19fe0e1c6aa40d38832034ca59841302f200c409d88ba88c314cc50b44598c124a8222acbfd187e0b745a9443f984614cc62043c3803a0f0a05aca730042001c8ba8a730042001c3dc920f004229cc003867f098a180c2cc83d5269e557a050c0a101690e6e40e84870b1102d61b08021000e00a405a81392a9e4f5c40740a186c2433405042c9859211cc1cd86a10c2d101e027956687ff068c29243f9823e0d8a1dfc6ad123d0ebe46190fb0f090cce3a8938912be0bc411585df087d0b0e6df83331b7a0ebc6a1815d05860ebc6a1815d18260ccc6de919b0f521cb497e8211231e33b21d7c38719d90cce6768dbf06660e4464243a7897619dc1c6d21509a20f944a29324866752ec49d42c39826364c6da8dbf280a2e7c6768dbf070e14cc6a194d31b5d038e07182c2857b0cd441840e39b4a038c1998c7c81c70af41d38d3905fa0e346ce86ad24be0ebc1df933f0462038c30393d91f7a2e641b0857910850efe1c694df1b390ebe1c68d9d0e8e0af61d38d39071a36744e582bd0d52115215ec9cb1b4236946d182bd1b3e466c3d390db0f5e1b043078f31074e34e494d856905ae2c146cd43a7874e))) (q (q (ReplayFast.packedGroup 6 0x290c29887af0d8228dc415860d07f607fc4618357148e218452086030b321f84a8b93bf1f56057c26d87850b3a1484086811b0c35167651b81710c35164e2c980eb069d164e2c9834e8987130c4fc45938c021aac51f8a45098627e4ab58461148a43a417c44c38dae17921d7ca3f02ee28c21abc357147e28dc52385310f5e1b042c9832f0b3a290c41588610c1a290433d83af148e28dc2988593065e167452187af0d820d5c51f882b0c1a230c299804310c2290433d859925fa130c96c81092429167651b8357147e03ac1ce459386ae4b1451f4531948e466c5224357804214c44f083570a6a0cec0214531948a291c23085a9280a27e43f08a370a6614bc0218a3b0a9a4b6482f8925276e3f5c1aa43578a6228ea1a7c5ef00850cbe1a782c3065e09ec97e8231043e03ac30087ed0b390cbe2c9832f13fa168c524815d08c22994a028a62865f168c524834f05860cbc531835702ed0cbe2d18a49069e0cbc16145a394ca0e1c51a434f8bca164c53185a304f629948cd87af0d8250144fe860525521fac3f38979042228d41c38a49069e0d84584824f14c1168e19a85a90b26298c41881948b3b4dec4c345938b261aa42ce87991449167653283911469164e51a8a65070e2922011c60100450e9e4b5921509720e9a2b4d3ab0351139e353866287ef19cc1fb44e38036139a106c20d262d0d161be834481db03b4271455d8b4636422adc6670b9513be2cb855c89af005462843538b3e0d4a25cc3e7254511be35788f288b300849f842ff8c0a0bfa056c6010159029e35580a688a74b2c42843dd8b3e316a03bc07714cd0bbe05582ee832b09ec1ae901503290bb63cc869927b20d9433c859914e6537c97e92050b9a1a4417681ab078e16920cac3dd08a602d497e822b08b20c748cd8687032a2554334859725fa038c45e94f9043e1fec267445987260b0c3d487af0e5a1b0422a8cf1199a2dcc16e94530c861834a0b8cea88ab0cd48c7445392a20c7403a83610f46001a1eec393016a1ac41ee86030d3e0ff697e8f3b0462087c3a543dd872602d4358831d0c06537c7b7439d8a66010a1c9c74701d6261a1aec27b06ba0b0c075894a86bb09ec77892fd0456087c11886290e9606aa1abc6ad06ad09ee13d83931a7e05746078db9073a36dc1ae8ce8873b0e746418393227234fa1cecdb9072233a21c9ce471b710dae306894086af0d8472d42af8142262213cc39d026d073e1ab8c41204a09e4a6f81d7187506c6812827906ae31040d88177055d06c66208629204a09e40d88c3d0ea2073c61d41b1a04a09e42df866703610d5e13c927520490d561be860500b250d414193fe855f537c61d4279988605ac13c8bfc82d705ac93c8c4083bb05ac620927902d631049d281dc84f305ac620901507122f6211fc6870f521ebc38d86c100d7432c035945282d705ac61e8c43047e30fc9e193570c8611540eb8c3b0a764bf4118821f02e24fca11fd3c3204a1ab40eb8c3b0c0e439a0ebc1d702ed089e1c3804283ab181c0ea41dd83ba2ff20f1c2790e8d07765ec8381008505ae0ee8c3b02d62f640bb8bfd0712310a0b5c1dd18761a0c7ab816b2049077690293c51836310c33281dd07f618341f38c0d0e8e119c00b8c3e83bb07742cc83d91886101c61f83e71836199460684ef08ce3e143678c3d07e2002411f41dd983616643018c430cca47e42fb84070c1a30fc1f38c0d08ce005a0d8c043073a1a1c3d390db0f5e1b0461f8289110e222c61e8c4326ce183c0d8839325361f24a0641d78d06073e0e78c1b0d5a180429b90e7157d073e6208c3f183605ac619828900860e74443888b1886075c0e78c3c83af466c3d786c1069d073e6218c1b0a6e2afc8cd87a90efa167c33e8fc7063212f46d38605111a0d8417890490c4616c41aa82ae82d731042d4833f111a4fcc0e78c3d0cfa310c8cd87a90efa351c1078361049e413c82485ab0b260904388875b004a466c3d4877d187e16ac2c88c1b0f5e1b04332888d09ae05ac606846709de20ac367861307f9073e61d93f320923b9c62041578976174a095c0c508a5035e02a89b301ae1f2c68f8cb9072238aa06bcddb18821974182865f021e1a641e383231a3e1cac39b852f1c2214ac0ad922f04ee17f2021c15701ae00845f4804318be11bc3fb8d190256347c0bb82e323262dec0d2c37d02b31ac403441578086055c1b58d1e82af00845f4804318be4c8c08789250349035e0218c5f00422fa406b8d190256347c17180cb1a363b9c0e793228257010c1b540d788de23b4303859d28c9010e0108be9014623b49d28d1f01ae010c68c86d716f6182409587a90efa1cb42f083230422193c17a81570cae195433f867d041e0df45ca82b519ee14bc2d58d0d07b2265408d804d0a5613a4009835682af00845f480a3274a347c06b80431a3204ac3d485e10e5a0c8c182864f02ae028c9d28d1f00422fa436b8b7b05ea084409587a90efa23b41078b9508b233dc29785ab1a1a0f6425e8995242a4aec08d88a90ba9055e0108be901464e9468f80d70086346409587a90ad21782095d19b1a41010e23780a3274a347c0108be9256216f468d82110cce010a06bc0a300422fa423788ed01ae3464113912c81af043c05193a51a3e33dca9190190d95028e05190151a3d028e68e81d719aa) (ReplayFast.packedGroup 6 0x7ac25d844d099e0374302811b07ba04cc733867b0276050400182e8817f012c0158071015a07ac25d844d017e133c06e860502360f740df8149009600ac0568333026505264a689888277012c2158149063504ce1b68f77139a28c4289909081bb12ec26781eb005601c422680bf0242046c056804b0e8e045ca15836d03d63a4430480bb13124f741e383c50bee18d46fc40bfa21a01e406e8198815b4854492804b097619dc99283c5023649e4898802b015a1a9c74688c10bbe13bc1d34071809612ec0439305124a047c08d8187017e19dc90a84fb078a02b401a88c10d3201c205fc0bf124a06040c3811b023e021c015804b03d6181403480bb02761ac411283ab05620ad44af8133050209641338989094e03c4598889b2296030c9b98cbd079a3a8a09dc9250236021c08f80bb0c0a02fc090818100964c1490a929902760a0c18d803508a6521465e413b80964c1449281812532046c043811f017607ac3028187005612ec3db85fd2a5213f42aa813a844b07ac03480bf0d6224940c0934a817f24940f58f99009601a4352836d03024c1442e8a30809b047c08d804d04f202fa0a4c5a705fd02b60f5802b25ca1dd2015c04b2762012c01580ad029205dc11294d327a90896015804b015a05240bb829b27f602b496b82c102ad0526056921507d20f840f584bb0522134408d883f044a055c0a482c184360ba2148d21507ce02b4a698dd684f3469415a40ad815a0a4414d8278852302b40158291053707ac3029187124a008490a83e907c2046c1ee822502ae0a0ca9081490bfa120487e92d9009a1eda148c925004248541f4812501fa4b6402582e307dd09e60568925004248541f4812501fa4b641f38b16815b48541f382790522375c90a83e7004207ac74883e907c212ec2688157023602b482f8148852300ac13c829100963dda056c609050654842d380ad0c665352148d21507ce00840f58e910c12012c17181570506548430f824b0c66535444d4279805607ac0ac402b809607ac25d8677226e471c34c8925264a1014015821b25760ab487e9520805707ac90a83e107d2008493c804b23922494014867709764c9421a87d903d244640a386390c1609e2014c02b005202fa125c033029318142d38148844b18140158089016e4b5c1a981c4838f02240e241498506071206bc021063501c695d8fa6805f00bc092404b897601c418b83190892012c01080710cba0c5c18c89250892181433f81eb097617dc2fe8089050200d490a85fb078a0f841a380691e0613ec0928487026a235404b813b2686181432e85f70bfa0a6c06b413b8a9a1efa06bc211090e14ec30681c7238248941d8869501ae01d43e08149202e42342bb8db281af035c3e0870d2121035e06b8533027501ce1338072838f18d425341c58bf22b2c2fe41498d161f043d4872d044901c6038892482670bc449a88b4817f00d4964812480e319fc0108f83026601c430282f508920f72038c1eb097624d405f811f00e104ce25d811b005e133a038c605126a40cc4608fa9024900be0a481330cfe23e40e291c901fa4b642638f53086a10cc014801b005e0e3c18c8021249243ec20881c7038226ac2c5869904960a4496682c105ce03c414f80708497092c1ac4411863200a4237824b1ef9071e099867f11f203f40e292d90292008401492492392131c7a984f90866006c017838f038e0b067ae8070838f19fc01494f9239204cc18c81eb1eca0b9c034857f2aa2083c8bc82c10be208d20e2c1330cfe0c64aa8820f202a4f520a9c1c5038d052600d80290062131c6c58888828f051c0a48152871f101447c838f09f5103e33d947886eb17fc5ac404789aa011c9f841539cca054c7c94369875e40cc208951f09761f5214ec51f296610a2079c533175100461ba869b0d3a43a40f481eb12e615d437680f3221a470c00880eb22a5004634d869d2ad643a40f5829d1f1a0042079c0f306ea1a6c34e90e9025e07a214ec6e7081d03ce1ba869b0d3a43a42ba81e903d60da42ba80f306ea1a6c34e90e903d203acab58f451f2e196c14e91f481e715d41ba869b0d3a43a40f481eb01e60da214ec29d00e10da6376836881e70dd434d869d21d203ca2bad4df0aea1a6c34e90e92ad63e5a2bac69b0d3a43a41ba89730ae9164e33e821c8aeb12f4a8c4119946204644e64531a8fa477a283c02109ad1396ab783e70ed1130e197850b01c50fe68cc8042875f12ec992405780ae253a1abd2e70e921e542ba434f869e043493c8a33021a1a9c523868f0cf20e24510412786fa01a2086c3571472291c0868a3b0a8e049a086c5931486291c261860f1482043433e859f0a621ea43968fc7097a0c14188919708c1049e52285310f4e291c08685931486130c3078a410b3e18343978357147219943f084b507f2139409383ae89cb19f46d38661293e1c1a1fcc67d065e141c27283f127210ebe1b1944507d2083c1fc84d4824f4f840938250821b291408683ae86db00841b644c38b46043451f8a45148e199494f859d0985168e5228531148e1e9c86d8357147250448248a3a8b3b29142c98a430a62291c3d390db06ae28e4a088a3b0f5e1b0431782d7260614ec1088397041d043608687e12491043619785310f5e1b042c98a4306ae28dc415860d1186441caa692fd0b26)) (q (ReplayFast.packedGroup 6 0x114422780a503da51cc02640a5897a02b40368525024e18141be801f02d202c405284d301f211a413c8756814b12f429284510c0a395c1be811f02860f7414182b3216e19d4460404d8c0a0df40f680c7033a047c02683dd2a5101b6302837d003e05a40b384bd2056420426f848703da54840ce811f02bd007e0cc928d036e11e2006ce57003e003404b80a500da0264082849112ea0e1c46e410580fe3fe2052d267015e54ba04cc5331215025e4db8227123901be04b809907ba17dc2fe828311aa05c201cc52d132d007e4ac8104803714cc4ba400d830e01ec06684d08003403c023802100fe01f40408039000206e40ef800d004e027476d85ed0251003634e8050800300e40c484a1000204bc013809d03f9000625086a70ace05cc2c38f41001a061c00084392619000620c80011fb2069c220400180020294041807d1e423bd40378e3c801b1a9c2c384a11e821a740ce91b7013e006c00f800d1e6e1a9c2c381bb244e04e40d2403983125284353807b26ea075c0ed849903e2161c01c81bb23921a3c2b286550a424dca01cc6a70b0e10642b3817303fa064c8db94bd013e006c00f81a5007206f409c915b087900e6052807f01063fcc7a48fd1007239a20d2c14d034a11820fec07f00fa3baa0f8c49900f6075c9ba86a700fe01f4040857d032206142f18ee91db604a416585f31dba3bb40f5c6a110ca275416e893283b74dd41b886a700fe01f404081b90b0655240ef8191030a3b6c09488d505a23bb476c85c11dc2004c8ad90fa83af1a9c1264189831221cc43c883d10da21f40eb8897274a0e0443441d780fa0204247923505ba49743184189a39206240f5937503ae236c46b81db0e3a1c8438f87790f3e1d340f888f7282a4c7c8ec88ef296e0dc20f8c6a705ba0a9c0e0858b091218c20edc07d01024ca4477923501d623da0c4c1db22b61a9c492921504e2064c0c4858b21da04a20edc1a503ae076c471850911b507ae03f8083109e211c99a81490e7e043c3b7925710a6146c43241db83ae528446d88e300fe01f41b882cf07ea3c740c58fee83af0524087812e834b01f404087e50fa21f7c99a873d0e3e4ca491a87fd01d62012048d235290e0a9a023d279008e024441a4047834a534c02341a590be011c03e80810eee270401080a1113a473c46541498e764cd2082c98f0a5e257206bc37101ae01f40408f0b0be60e9206bc08300fa3c8a036c53312cd011e023927900d9024629b896c80db14cc4b64047a4f226c2020cecd02750026023853302ee01b4171837d2592033426783d91dce010c0048d6f070232d2004c0470b520104341817700da0b8c099837d2592033426786cd03a62624a0f86870f521df47ac858d0012035c330406d801605dc02085a900da2e3c5b383810d8901b62998047801605dc76480410b521a0c4c482e302ee0df496480cd02f60b8c341804102ee16a4099837d2592033426783d900da1b340e986050fd202ec2fb860d012232241d180471aad02460488d48819b130425e84bf04960d1401a406d9dce05dc1718683024e04146ec4041819a01b40bb80410a06142c527404182ee010403682e30d06508c3d4872d27d20db473e81490a664f440a0414982ee01b4171868327d20db473e92e9232a31aa066c177008201b41468d58814f00845fc406d8082029caa9806d0a66029c02082e302ee002c3418bb10c0a43a41b68e7d039e1bc40828df6814f01b4053853307020332082c0cb0d61033633482e302ee1a0c1b68a2b1cfa142c9aa81cf0b9e4512053c39d00db0b8c020817700161a0c0368091014e31645ba837d06da04149e98a36814f0e0401086f117a90246645838119e501b600580471d862d8a023c68302ee0b8c0d282e3019633ec1c08c9280830104171800b00e248549d883d91dce2f1c1c48b68808305dc171800b00e248549d883d91dce2e42005c02104d6011c0bb940500823b2c0058ee707b253fa005c04702ee0d8402094051d96075c8cd87a721b61ebc360866512b64fcc2998c1f0cfa032c1278015209e150c936859f07b23f1c2228467126250bc242806d0d9e15142a082d905be002a023d405008e0084a0281cf0a660ce2020d4050081011e01092e8800b001405083670d26180417e86ad21ba0efc82080a7094a187c03c834d04d9001658582fd0d5a440c02380b521ba0efc30e80050f4242ac17e86b50f9e09cc13a81fd05a210dc42183751ed90016855833f22061a4c17e86ad0c5241c404884190d6a083c78d81db019a210c83382b90e2607dc002904f05ca096c7504091a12218ec048404796161a4c17e86ad21ba410487780468033006475740d39a5e034c7d9414187f2073a09dc089011602dc05c92cc80d348c4302805502360f740348e89101d01a6918860500aa046c1ee94df099a1f6403493dd0496149c0c3835480d3548430282830bfa1204034857f049600348f58199012e031ca94938682672494038802b009648549ef813301ba489c1f7413380e2012c9ea80dd85c6318205fc3c527b901c625d84d1015a12ec0f58071089a00ac025811b01ba181403483dd026604ec05f83ad03e2050410d829f0e9617f20a0c07103d6012c01580ad0976113426780dd0c0a046c1ee81330276399c90582e90d7a433c9c2413b809600ac03880ad0242) (q (ReplayFast.packedGroup 6 0x99c2d483c30032014c1b18791223e40cc08085b30b6a006caa5928706da4b6c0068f5f1c9e392c12c822d0ff2051c2eb853b23e250e419785c30c1a16243e084e48037014c19881250bb204042d994e90b6a099c07585a900321e4400d80d1003a0db419f834904c600d401c8973112632f201cc57d0a3e06548d64035828e175c29f832f084a260c9a9401d800e1a0200dc0530662040409280fd0c764b641b692db1c9e058c0d1400d86da4b6c31240018036007400080350f520034343866706e2167c334864d233601ec4c592fd042208dc0368c9d1145006e00e8001006a1ea48cd89c70dae006a00ec001006a1ea48cd8865000200d43d4800d0d0e19a48cd804b1315003600e89010072003200ec01d070e003200ec01d001900d601a800d004221b41c388a2806b1ce499a8001063a00d4423804d12f2537c023404d8e724cd446e8035108e000418e876500f6020c03e821125fa083c02380cd06fa133c1ec8ee708be0dc429980cb008623dc24788db07c201a42684035863a1ce438d807d01024ca40368335008d0036000800d0d0e0004332801b006a00043328900806b0004332866902923bfc4c5400d801a00d4026800102ee01fca6989a70a66258203fd4df009901b603e8081052d0136026884110ca0e44423404d80da0084026406d8f521c6c040807d052e084439c9335000205dc97e88ee809b00040bb87a90e3601f4040888f2ad24bf201ac001001a013401a804f8142002a01ac7a9001a013439c804f0f521ce401a933529a6027a01ac7a90efa013401a94d3262500de0258036806b01ec03f808300fa1bf41ad8311104a4274110821124fe16b41b8858d0cfa198401a8fe71e2e061c0b640358cfa53a41e98034809f16a403f807d0102211c99a883d0dfa0d6c412909d036a3c147ee8fd7030e453a026c7a9016a1ce40108047a676223a006c001001a1ea48cd8932801b1ce40108873266a235a000c00d000214dc4ba4001801a000441c401b8042228a006c001008e00340008387102e14dc46e400d903614dc4854001800223ec00089d9008e0e1c4964001808e0004027804d0cf2006c006808300fa020403683651e2e41840c182d120220d441cf820b2a4a41b2036c07f01060d947f3404d813e013401c8387009b235c05289328037006c02680ad003601341c3801c809b006c006804f009a0e1c423404f81322472026c097003601343a493a5070e23dc16e86f90fbd013603e80810e3648d41c393a511ed006e006801b00fa020449988651202024402687490e361ce491a933500da228c027837b06bd01364db93a513aa0b7437c880a8037006c8f6804d1266240407c8038809b006c8f6807f0102013406380ad814a235a026c01b23da0e1c07c801d8712229a00dc0970102006c026801d00fa3c240c19007015a24cc0e5880a815b020400d804d003a01f47848183200e02b446b81cb0fbd02b6026808100360e1c052836520c902961c888aa813f010c29988dc809b006c00e800d015a013406b809f0149035e2a08096815b006c00e80df01ae041405680f4820b0e241c888d681eb22ac1c388a6815b01f404080ac81bf029406bc18712490296480893300fa02041c080ad11a1027e0c5818700fe01f4040893310ca24041c088d1246e228c99a82090e7a085c38f89c7246a505403640919266240401cc38111a1006e00e800d0be617b42fa801b01224e6404b8039030606bc0369079046a55d42bb90be8073006c01c409180360034048803980fa3cb200dc5f5001a17cc168801d020a04a400d809f01ae025c0b3803901be0dc430780a481af17d42f982d101ae037e33a85da81af1e3c16891d301ea19dc00980d6813f17b400685f30d4a190423a952501de00cc3288167257d006e2f685f3273204a408285f5001a007404b809f2a4a13cc105878f0cc219dc33a80df06e2183c00d409f801a025c03e81390ada027c788413980fa07ac7874129820a17d42f6800d0be600740c180912732025c0d781390306061c0ba856d1eaa40240948151236e39ca0bad01f013e402a09cc5ed0bea17cc9cc81af0271057e00986fa827315bc8058129039655d449441298fa21f9416e8804820b007403e80970be60414094856b1ded04a62f68097020a04a40c286db24c2474a094c5f300fa3c942b68f2a820b003404b85f30306024408285710ade42ea082d0230ada40a206fc9d50a82261200ec1050be60414006807f00fa17b42fa801d1dd23ffc0488ff7273206bc7f2809f8c5601b2048c5f524ce027c3528f4312c5007608285ed001a01fc03e809101be549400e809f1dd5037e0fe82bb24cd0246006807f00fa0244772809702523f4c06f818d24421352094c07f0ade3fd2048c1050bda003409c8097012218fc09441398d4a025c048812993aa00e42a09273130902462b88491109a242c03e80810121041603f808122763f8c082812924ce11d4300831502ea17e2082c07f01023f8c89d81050d4a499c094cfdf00fe020404b856d1fc1041689d807f0102179c0c88fc9012e15bc7f040f9810201fc063c3651fb902b61b28f04814b14b44d0400d801a256404b406d925227541c388f6809b244c4c5838711c5007e302816907ba059c01983410f15003672b800d06fa01ec05684bd003e059c0b4806d0a4a) (ReplayFast.packedGroup 6 0x16649a78b87172e14dc2998a9f0eee2e6a03ac07512fe24dc3bb82ae820f057c46140539046014c1458f0c820b42d486085191ff9040e8199532820301ec3d4872d0c2e463a07cc92514ed03d61bb9039076a1f4c4004035806a181c352925b04c61a5a01ac96b0d4a1a3c32a8f430c0e19248ec92eb0abe1904539925b0d2e09641339279274e4e9407591ef0fde04f401a40df8e5a463c9e140db864e463c57581131481035e06b8d5d1c0e0e1c68340d7a4f2038406b8dff02ee371c0508df681af03840108c2b057a328403d87a90e5a0cd48c78d06814b183c2c7833f00f614149ab8643275e1ebc12b87810d821c2c3e2940d08c6036c0524081849e040c381402d80f61ea4396802d01024bf410893270b2e54cc9dc408180f61ea439692fd042200b4193810f249d00b63fb80210102005401692fd042201ec3d786c101be03d407c8bf501ae2fda07cc665047d03d62ab8c0681bf1d440108081002a01ec3d786c1169e2d3406bd4431055020601680210b2e03ac303902507a24b4c2e68803184e55ea016c597020e00b49dc407b8042037c03d919b0d0e19a46188081176a035c70186671c0e167c4c689790422522c274820f00b23eaa06fc07b23361da434540d78d0e199c8cd866900f6381c4c684030445020603d808123361a1c3348e090dae380c069c03d25f901ee34386672336012c90a807b13a22f1c0108c4f0dae12e4717407ba42a0f64492810f00961a1c326864b2336035c03d8bc30b561e0c399802100960c8c5ad407b81a6466c06b80df00f60084a5f86d71b59037e91393a327b5035e8cd92c5101a01ec06b852f1b2d035e345919b0a2614bc53840d38096466c06b80d30125035e025868b233614440698a0900162a3a069c0d3233620349f540d38d161a1c333919b1525020606980a10101034e34386670cd2466c0698f571c0d034e06b80df01a6020401080eb00964854065836f041d037e04080eb0d16466cab640d7810203ac8cd81f900ba36b40698081093e513ca5486ab01960aa2069c08101d61a1c333919b1c5e1a1c333919b0042510436b804b178d02063458081233637f2040c6870cce1a2c8cd8a930102466c391880d0e8e2ce2040c04b0d161a1c333919b012614340698081178e002c71740d384f6002c5d040939c42002c5e0408189764634204886b0aba02042718135012602e496b8560812712ec24d84a31e26522202fc05f16e5015e1008057086e134a02fc02119de09ec678940517c500f6108805f0e3a1e5c0358a730c520a24069827705260a5c16c82df01be00f490780d7035500f605a821122ea107c34387a90e5a0c84193864f061605fc01e809281bf02d410f8a730422017c3cb862d0c1a505c46180df241e1d5c9f340df80be1e5c8ba841f0d0e1ea4396918f19b2503466f4093816a45d420f86870f5e1e0410f833f0c56116c04986d50da21c2c11e85c52142505c6c08921018e1f02069c21100be1c743cb806b016a29cc19f83fb23f21834317862d05b20b7c06b920f22ea107c34387a90e5a0c84193830b01a60a5c22d817f007a024c36a870b047a419c12c904681a7084402f871d0f2e01ac8fc83fb0c1a035c31782d901a5035e30183d481a702d4118821f0b3229cc108833f241e45d420f86870f521ebc3968781231e0c84327830b04fe1c5438b870b0e82455c2e280d307321f02069cfab1b01017e18087ab1e9e0c82000c00100bd031e00086de80c3000403040ad8002458a052c001255d026600086b6812f0004359408d80021b72033c099011a1aac01080670b42012ca158cf101c60cac58840678c02273c0468099042e028404b86ab041e049c033809f870e2e1a04cc0a1004202461438c14811b25e404b80210122148c04640979eae0844010808d12f202460108c15169a534c143408d8dae23d2041c449005d0206129862080ff2b9429b8cf480fb2c9c29b8dce80d3306429b8abc80bb4fac02e8e1b00d236ac4b58e15004230e403d8cb12942385c891812f0cae043c267912b07b21cc43b992f080f7017480a8e1a80db2a041b1405d80ba01a46d5806d0fee3852036c06d0dae2ee2036c07d00d236ac4d189790422083c02c824b286901a60108c3900d22a0c0368e1b00f62cbc089868b0f521cb48cc8d1680fb537c70a407b80da386c010806903a21a243d4872d187201ec70a92fd0422463c68b407b8002008461c8a8300f6044408a806d1c3601a40e886890f521df44ce8dd512f252dc1ef83db0426385c35c80cb0f1a3864247801725f61b3c15f84710c3101ee0368e1b004201a40e886890f521df461c9365228a084432792fd1c2a3d646ea406d80da01eca5094bb1be6385c1fa8a8300d232c409680d280f74724036d3ef1c2501a654185130a1e142470d8e13239237ca02ec0211871014e411808d051e40d2026c3cd011610cc02a80bf0b36000c97e4037804200da00ec01d1529011e0878050803b29bc00e8a570af202845178391069d00e600086c6803b2a541c3810c80330cc41f382670b6a16cc1e1800d00a604943c8911f29d2006400e84a704c6096401c80470a3e174488385f6808f0f9c4c3403987ce0344340836103d200d200ec5b304560174254401984ce19ec115801900370174a8d401987ce261c253851f048a54fa006c3310bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x501400591bd17f504ae0358135007a1804034802f0252501400591bd025504a6094803d03c600ba035c03d005e0df4918806b044e04e6299838719e901ae01e802f06fa01f491893e8807b00f403e8d691a260e1c02e403d80ba01ac01e807d025b457c637403d805e01f4034803d025a1b5c0358b8d123201742748cd322a2043c1a289bc80d701a401e812d0dae01740358135870e2de2035c03d00d201748cd87af0d8201ac017837d0c0a55641c3824b026a029467a8d110b3e093c33e8071068a3eaca45805f064a087209ac05d070e0e2462e412d80ba01f40108bfb02570e1c5f3403d80ba00f4094c07d1ace0e1c687406b842201ac034803d106225e4654807b0f521cb48c78d0e80d7084402e8021007a30d4034807d17f619948cd929f0f5e1b041ec8c19110a00bc22b90d1099e03345a8403d804201f403494df00d635a45fd8b8d25fa084401e883118dd01ae97e806901a201ac656807b0f521cb40108c370422463c689406ba5fa084403480d100d60174332823f00d2537ca6e8b7880d7537c0108bd716a201ec3d487af0e361b0419a806a822b166430181c5080e4a9409581aa81c707141898285254901f607181150252383408a80e300fa0284654407d81c6045403e8d0e8253038c9fe811580d200bc1bb817706c20454357923d077618dc2b9411580d2002c08a947b176d045608a806902ee038c01b411580d2008402e802f11a62214473800b29ba215410888b681c7180c8f9802f14e64f649bd407d87220172034cd1500ba0e446578d1527f6017405083871ad50116247805e805f00bc4f4853714d100be010802f00be01a4022820f0422176403e8b27186a4ed403d4045808a0be403440d18712017203fcca9006a32b2034c3ef00ba01a403f8af9070e2b9203fc0691a960454353805d07121e64999402f80fe0fbc017804502260744289861726c900be03f8b2d03a2008428986890f521cb455e80e3124a4854224810f005e0342071c12900fe2cb40108abd01c600b417c8b26812f451c29c8111012d04a603f8b2d0a2604a458f8b2d1652038c19f83f5022a159c0e886890f521cb43be8021157a04b4593858f1eb20e8c2e382c703e608f435d8708825b038c0108abd022a03ac59592fd045600f455140e380422af4071807c825301fc59681d10042144c34487a90e5a2af420c89250c76043c068d12b15a501fe08a807f01a2249420c94a102ca04b2068c07f022a1a9c20c8021294204a4068812da97601741c48c9b1956142437b41298cee476c1b4407f9a9601a6034927907de0174107821129ba01fa034c02100d104569be919c81c70af4569407d85c601f2069c33f05c62bf41c4833f05c64cf205ec0211891027e2e9805e80df38740058bba80cf0a04a9487b680bf017c93c806700de017a033c067225101bea50806e81230084003406f80de405402f406f80be01bc4be89431e720e244a5406f817a019e0338091013e01bc02f8f3926ea0df4608409f939a024467880911742008460a8309067e43140ca409181220e4404f8b7305e6251c807805e8123027c02f809116c24c7404f8091070e2dca048c0d3024e01bc4c3809118ae0e1c7af8c6881a7017c35486a7128e0e1c4a1409f81c6034c161809f00be06548628217060a0c2462b867906ca1032071c021013e017c5e98be3070e44e45fa40d3813e017c01093a517a6034c1848c5681a7017c9d28021051200d413d829517a6163c33683210e621cac3298773096646040d4409f80ce0cfc4e640918f32017a03ac60f02a901be033869900be1e644e6405b86ca016a033d27900bf01d4069827b00ce008402f800b126225e4108806f0d62083c093931a80df3ce4187836104f60b0c010807b0f5224c44bc82110426002c39c872d067e02941078947017a05cc8cc824f209e07dc120922f0e120e5407b86f502c21cd49af405f80ea034c18780a10042024403a80d3061e01ec3d4872d00be33c463d919880bf01d4069827b00ce1b5c04f805f05860c3c13d80a512f2084403d87af0d821ea439c872d0c0a0df409d806f199a35048cc8701021e09dc140922f1a6e056c29794eb0a9e34ea037c60502760df416180a512f2084403d87af0d820e1c6708ceb0a5e012c066824f0cfa167c3808ce50b263f1c8f5854f0be60c64173806f20a9027e03a80d3013e2c44579838715bd027e010853718120be413d406781a601d418780d300ce0924121405f9742027c02f406780ea034c13d80cb00ce045403d87a721b61ea4396802102520df40258e9101c624fc066810f023e133c0a093df0a663e1c9458d968253008413d8075169a2e74378805e80cf09ec033832e822b01ec3d4802104f6002c973806708c1034e03a85a90042045419f812d01a60b0c3a3819501a60b0c07589b481a701ec3d786c10f521c6c06992fd042201ac094412d822a0cfc2d481950042537c5a64129816a2fd208ac39300ea0b0c08a81290cd604b497e8211047d04b608a812925fa08ac1c48ba0825316a41ae4115804216a41ae81150f521cb409492fd04224e6c49841298b520d7497e821127362fd460487772351045608a8075004216a41ae860327b247cc09489870c0619ac9ec868925fa481414491f314e60d8c3fd84d1098603f496c82428253180c539937a822b) (ReplayFast.packedGroup 6 0x245a07ac5a901e903e62d487a900f603d601e800901af1aac300869f093e13b44d593712a92063c92b84d1124a058c32d82f70bed023e04786d716e2032c3788b908177002c82d408f8042005e06580bb002e2fdc0478c0081773094627808f81463b9a00bc339011e13b41ec8016811f017c1ef80179dce0e1c5f6401581aa008406b807b0f5e1b0400a8017180e30945ad80a328a63b9c3068941189d005e06b807b0f52118400a87af0d821d843be8665014a02ec02f851301ea0e1c5fb8c01002e028c04740f596922f84a7b8be4817703d41c38be510de02ec5f640f590ea2fdc60080bb8e0e14bc33e8a890175035e0e680d701c7038c5e7838717a1038e1c8838917c1035e5f98c0681ab0084171807b0f521df4107821101aa028c2d840d585c6083c108807b0f521cb43be85a90b5a49fc3278321183e19f46a38ab881470f6405140bb9f8e00ba058c33f11fe4e7a054c33f007a034c3418035097a0db426d8e7d09a24f4c087932308c1029e59e949b1bc214bc0178e1f1c6a495c552810f188e029c39591991a4d029e0538e010a9a349c3de83871af1029e053837707ad029e4e184bd02f6495c08d80bb0cde1cdc86d8aa5188e49b405393b727be349c29d852b0d46056c30689d7245d029e9188e31097a05ec4e194351a4e436c1c88cbf1b4e03841c39367101235e203cd257009314bc017403987924f7201ac0391abe00d46ad80491a9214dc297853315ee00bc6ac84bd24ae133c0878121237647641ec8bf91716035c028c2170ad100e66a480a7009214cc6ac86a7006a356c48794a101ae1e64636868f1ac651fc32b9181007100d602480351abe352403c87951ac60a346ac86a712d6017c8ee886101ad01266b08a4d00a201246ad405180a201ec3d480798e5a00845fc92fd0422463c6684051809201a46ad40498d06012402840698fee0032028c0a71ac24ddc36b8b8b122a033420f84d1021e451c6684049922a144c02f92491ab633449bb891500922e2c06684d11ac6043c090915117f101269bb82890dae2fe41bd812100a1006e21382cd034214f482c4013842e484a007c4bd002648fc24184de801b00f403c800d04ca099c024883b0762087c01080a90206006c11580b1240a180c2cc837f0766038c007869e801b02a403c8021007a1a0c2cc8069020608ac11880f5024a0adc00680fd01aa485496c80e281eb00f403c80210152040c11586030462166453980f524ae038e301859901c503d646c899503fe071206ac60300be253406a8b1480d302a4034807901520844010922881ab443c2e8847d118503461f28a730ff6046c0f38169022902a601e8a7301520f941f687d91dbe00f2054c03d14e6490c03c40a38a5e01fe936802e80f34bf401e401b807a537c01e801b25f901a602f85130a1a1ba44f1403d804201a403c803d07120e1c62c406980be01a403c919b0f521df401e8f590a5e00bc1c38389179e193c33293d1230901e601e8079005e14bc9cb8c9880f301a40048079124a48549ef922680f301a41718009097a47ac2a792d7007a1da434587a905c62fcc9738b5d0c0a049c1be8979042201fa01ec06900be0b8c01e868306da0084848949500e201e203fc2e728aa0ad4140950880f3144c06a406b81a62b5a034cc61007b00f40bb805f00d2144c07c8a2d021e4c8a034c17700d200bc6d6803d00d205dc89a806b2632043c01787a70e5e24942978dc5224e29b2035c17725e901a60bb806b00d24f1a035c06b0d5e12f40ae80751b5247ac0f080f480eb12f4107836f06e501aea698177278e534c034c17700d232441c8930e80d314cc22e403d82ee057401e8c4500d252740d8406982ba00f40bb8bdb0cd6017c62280690d0a1ebc36086af00d60ddc0f08c1d091e18c416b83b680d705740bb93c080d3144c230403d82ba05dc01e860124824f0201ec1cf16162b02007c5990c064b4c97e8a73241e003c33d94e91249003e30184bd25fa003c9ec87590679003e97e86030b321734969880327b20cf4883844f01fe00f434d887100d2017c00786b129c60ec4132851e801f21c402f869b21ea15fc92b851f00f224442f480b1254a04640074069a1ee458202ed0870546424a01ec03d006a1aa402e403d94e6166430185cd27b21b84a6f86a9006a1a6c9ba920525fa01ac1f18ed105da136c01e81ab0cea083408494e900d100f635485990c06173434d93d914e61b8401a82ed07fe00f40d0406b8b32180c2e693d929be00d4902805f03de06fc2538df900f202c41d940698dca516c0f4405d85da28c201ec44f006a180c2df94df26ea3b4401e814f0c4e0304176813d10b900f62df86030b32041c16885f8805f00f493c806b00ba04b4010802f01a201ac5eb402f825200bc02e803d00d201ac0688ca700fe1a9c8ee8cab00ea183c3c980a921b60704aa0936680eb00f403f8303195501a6051803d005e085c02e838900d24e9401e91d9226e32ac32b858f09a2133c08783d928de0c9a034c05d007a0e2403494a1005e017465680751955028e02e812b0712329c1c380a28257017401e8043274a0e44653402f807a40540179481025304e402e407d8a1e017a017c05d005e01a41c48b64805f00f43538127005d01ae80a803c80d352ec01ec05d025201ac01e807d00d200bc300812b171a)) (q (ReplayFast.packedGroup 6 0x402094df29a60224012808fa78e0e4497c408980021c3a020c04b004218140208006810300cc018814280db000498740678002356c1c38d04809318142d395210506019c82e403f807e14dc879403f984a2f941c38bf6807b01ec3d4872d231e0ee2012c0012281005e000852f19f10056341810d231e1182004c0df28c900060008009001f12f4024400b897a12fc32d8605038e0332004c00b0b520084007820f00e20054004803f29a60092004c0150016003c107837d0b5200f40048e950c0a005c032c24b0506153c8f582e7055900fe03d87af0d821ea43be800f041e0084000800b0b521a0c302803f00ca017c7ac858d00da141c415852f0c1a00bc9ed85f680db0004005837d230e14cc8124065801e083c00584e9002a174a01fc00f041e002c2748015013e01ec3d4877d00023d64327864b0a5e461401bc10f0159005600092d70091003e010800b0b52084400784ff1d1216342d687730f5e01ec4628686801f002c10d8229002a003c00bc5a9286a00f2007c211001d000600580010c0a01040bb85a9006d0006000820f04220b8c03d87a90efa16b42c689790016181400b865f097e12f40e2824b1572022403640178002083c00ac21105c6003e03d87a90efa46042d840018b521a0c0058133001e18a41be8001007a181409d8ca5019a1a1c74a84cf0f5e50d41ec86c12a420a0c94f860d042209a431740018016049c302801706220c1432f807b0f5e1b043d4877d0f4e05cc00786290d0604ec35885670002145c2a791eb00ca00fc6808be50cca02944bc918519f6084408782e7002900fe03d87a90e5a0e1c01f40658b521a0c0058133120e35245fb841f011e333a000c00b0d06003c31486050276005c18883190cba197c03d87a721b61ea4396837d0b5204cc01783450f9600046a48d5717ee333ca0880a5233218346a8810f0bee22cc2698ea700c9000600786290016181409d8017068a1f2c1de802f0cbe1a0c188807b0f661d3c3d390db0f521cb42d48133007e0e1c6798be5069e50442a384b512f20864109850b0392184c30a8001046500fe0408c24802f002c0078629007e0294302813b019a005c28b834505a601be9448d8a802f01ec01f806f0016003c31485a90042159c33287a90efa1e9c0b98683026600bc00b8387120e35245fb808f949625e410c82130132142c04b406f80160df4341800f0c52056201fc07b0f52002c1be8021184a25e4108806f0e5a00fa040d5651a0101be05580b72ab247ec11d403f9a020334ab2400f807e002c037837d00e2020430480cb022e24346ab8d491aa2466c3d4877d139e3534644860d2a424fa400783eb0ba90206005803f0b5225a46a9803702ed01be341806f19fa023c283406f801600fc7cc8609041e08446ab8ccf15ea53745fb8379139e14d46a6403f80de00fc680406f807e01bc040808f82020b8a040cdeb01961bc46f3406f807e0084612403f870e466c3d4800b19fa00fc8c391bb06f2083c5f28211105d00fe0218cfd0a6a2b840658cfb294a010c005853515c2237c06684ce802f33f40528cfb0b3e19f4330800b06fa181409d807b0f4e436c34184cb0d3e132435880172a0a00fc28e806f0c1a54842d786e105022e92037c00b281e0b5c45a8396807f48b4a258528802f167c7b18080802b0df40938701072e11a414085511ddd002e0058177002e008400a80a1007e15640ee403f802e002c0bb807b0f52028430080210d5a1cb4873820f29ae023a00bc0150016005c0bb80a1007d013e292802e802f013c00581770042005403d87a70f52028405d806f018e199406c80430922005a06cc3610e721cb43be833f231e466404c8219021e03545dd824f209e07dc91780f700c1035629680ac818f2f042488bae8177002c00a8177014a1bc45c2406f801605dc03d87af0d8218b43068015014216a405d80f300dd02ee005894102ed013e00581770042005403d87af0d822d6c0528b55009e02361b5862c809f0084050816b09222d3a00ac00b009e05da005c08d00160052046c6d7011902a6946802e811b02345c4808d00422d2c5b880a900f61ea4396919900f3043c03c40ada4ae00ba054c08d00422d2c2d48b5f17124c8c297810f005e2494054408d801600545b7807b0f661d3c3d786c1001602345e580ad05c20e8406c8630815b002c5b7807b0f5202345c283850e5a466405d877d018e25e410c821310c62f2c1c187af0d8202b406a862d09162eba06ac00b179618343088941178d031e0878591291e16aa05dc111141102662c883c10f8d02360058b6f070e2e040528b7f011a0daca07408d80162dbc03d87a721b60e1c5c080a516fe1994046836b0d45023600586830176159c5b7807b0f521cb44bc838717020b6c17088450cca084c10c87af0d821df41c586a10c5a031c2328767011a043406a83230c9e0c342d5809908ae0f6c24b40d5908a084c10c810f063e044404c89250b2212dc5bb40bb801201ec3d48021279a0e1c047c0430a66005a005c00b01a9005e5ba92e717c9002e00b800b26c6005c00580bb01fa0084005838716b5005e07a805f0c0246f407c877d002e4b9c04780fd16ea52dc0658b7e81fb0e1c37880cb178d03d630091bd01ea01ec3d9874f01f2005c973808f135618040e081d903be0e8416b88211066) (ReplayFast.packedGroup 6 0x4d24355815f229a13da006c10324da03c4081801501d602ac07080170c1e12f48a683cf001a017c0838155018a153c05a81f525fa42cc78f90fd26de05fc42180191ee90036078801501d602ac08184bd229a017c07080170c1e19b429b800d022e123c43084b10f2a1e5c29d85490a961d943af877f247e02942e484470b1a0b140b083d929e610c422f81230191058691f84510c064b5c4ca85bb07e6483a052c0e1022e1f1200ac15501c200040ad81610a6e02940108015042e028c1a181a882c300840aa80c502b6038400084730181057e0558001020612f400b80e101e2134426783d9035a26bc29d848909c24a3205bc021005902ae0558537016d0556078815b002e534c0aa4017802e14dc036415b80ca14dc011415582aa14dc0acc387017505561c3802482a70a8c7da84dd2159052603280c108e603120a1c3df00bd050621d841d00bd04ee14e805e82730e740324135811e14cc06240f981f2461a096c0c1042e0312079c48d00bd033628b80f2814f02ec29980cc80030004053401d80020072095c001087d04a6000827c824b00040a941238002165208cc0010af5045e0008514822b000415040e180020382086c0010959042e000846c82130004a51410780021252081c00107dd0406000812281fb000419640f9800251c207bc0011eed03d6000899a80c7000403140f380024fea078c00127a9037e000896e81bb000444f40db800224ba06cc00113b503560008d0881a7000461740d180023372066c0011ae5032e0008d82818f000464b40c580022eb2060c001184502f60008dc8817700046aa40b7800237a205ac001163502ae0008b44814b0004556409f8002301204cc00117e1025e0008c78812700045e4408f80022efa044c001172501ee0008bcc80f3000465c40758002361a039c0011c7501b60008dec80d7000469a40698002382a033c001199501960008cfe80b300045c14047800234c201fc00118cd00f600088fc805b000462a402580022c02011c00115dd005e0008b46802b0004563400d80022c8a004cad90003005c107800d002a00240758021008e005c0008075162d003600a800d0042011c00480eb09ea1fcc3558017004a127c9b8939d288a11640da823904060aa41238317033e110c7c1853124223e0412884d0801b005c012800901d6034c000800d117e008a00ac00100ca005400b92572a7d0056034807b0f521cb410880170042043c1524009802e00940008009001a1fdc035400980f61ea439680170002083c1088009007e463c9a3400980f61ea439680170042002455c84552aa9002600b820f0012084403d87a90e5a008496b833b249200b402f8015007e115401e80db064e0c84089864f15c605bc578403f802e0094010803e8013005c107821100f61ea40108008808f011c00b8025041e08ac06e4047802e083c1088025004201ec3d4872d008e495c0878327007d011e0008017041e08ac58b40418a4e00ba00fc4bd005d005e023800d002e01c425d867f0bd6007c90a84491d0a074c3f4822f0081007e00b8047001a29cc8ba85fb2429005e0108067002e537c97e821f01a2481200bc06d00ce48c40208059003e005c017401f80da019c91886050276002c8f5854f05ce011c00684e9024e24fc9db93db02f61f64a8092e321ee15fc295801f20aa01cc0784059800201b40339231008e003403d87a90e5a02f4694805929fa4662033c06d008e017c000837d07fa29dc02080671bc602f4694852f006e1f6a033c047001a3d5c02f800114ee1a6c34e807b0f4e1cbc3d787610112019c04783f5227e00bc25e92d723d6153c936889507b201e4244842e811f00940008d7680cf00940334089808e00347ab805f000229dc34d869d00f61e9c39787af0ec223c46828d23227e00bc25e91eb0a9e225403c84892302431a03cc047001a3d5c03d87a721b6009434186450c1a187c43d92dc808300040128047001a01ec3d786c100be016403c804119ae2df4a7b8d2480830e1c0204079804a00046a7838719f1005e0128001002e14bc1c38d4e80db011c00680790d3a0df403692fd14e616640f1802d23e6087c1d9836301820314267856302e232f203cc06d004a4b2434181d50c064742036c00100cb4f1c987838700d90166006807b0f5e1b0402f8025000238cc6f18bc329ee35ea023c079008e3d9402c837d0c0a002c26784d102760f8408d9435116a019203cc047209a0004036930f00f20e046594079808e00941be92c900b213a4a1a406d804a000469e40478fee011c03687f7008e00940008089070e34f2023c0d7000200843fb8041008e2fac1c380bc808f1fdc01280010082011c01784bd25ae0cdc93692570ba60f8408785a718c2000403d88030f521ebc39686c12332348c5be8d2906063492023c7f7000201042978cf9070e378a020c0250002353c66b8079000200840128bff23321ccc3d9807b1af60e446394025804a0104047809306ee025c03d87a90e5a00840238140812f010404780010042025c03d87a90e5a14cc9878c1d2332043c06a4097816a0102049c08f0082000405a8dd6811f0284020c00d1cce010492486af004a023c0f083770215023e0108001041e2c5ca1287f31d55010600687f700820004012845d0125022600093c680830004047930e804b))) (q (q (ReplayFast.packedGroup 6 0x174c022836b096100e61c3800e8047001c005800c802f003400380170a76003c1be8005001200040118547019e02a40458081070e02ec0a192e104220264173905522f20a0401d4023800a000c1c38034802f000c00b8023003d005e0078009000e000400284d11d2a133c08783d907c24664398804b0ee64bc40708d8b01ed003e003800d06fa000c03580d50056005c07080a50272003c29d8547019e02a49b8801f015a061c0248758801f0004006806b0056005c09c800301aa03840528065001e133c1ec81ad1eca011a015c00501ed005e00383f1007a2a249c6400d800e00241f880010006005c006806b01aa006405280e1005619f402680390146015c1828b3480af085c42b8320809b196c9c64039801a0192015c0050056034200cc065007a0014068852f003e00642e980e11b4e00ae1c4803e801b002400b8001042e463c39887730056003401c81a901c201b406c800500ea001c297801f0ba6369c1c080668073028c036400d8056005c01c80030202001403a80090002085c8c787310d821c7c03982dd06ae0a64318800d25c100e6001802b01fe0432015c387005500c693f80e08057005c01580090002085c00292e1028602ea015c009000a001c1c380db017614bc00f85d30722006404b8da701c1005e0028118802701ec0008217016d00260028021005a002404f4005802e0014085813900260e4406340138272042c0028533002500160258004805307540034019803e00dc26783d907ce01440004013872201e2002c0910007000c04d8019000a004c90a802106dd0066010800300260064014802b002e03f2015c005000604cc4928e8f0072000c1b69215000a00a400e80190002004c087802b009a023a015c0c300fa042481e402980522c2c01540198032000c00984bb0062039c25391ef005200ac1779507105a0212018c003002600e490a8017017100668218063000600140008013007212ec00e908d06da057400b80190062015c0498143009e481c7dd90b91f2e01f40a28071011d026e03880068127000c002800100260f1c02b8143213d018e0018039211a0db400b80cc80af004c01c8003003a42341b6815d000a00040968071016a40cc7bd4019800a004c7424005924a004c00184bb25fa015c3a380eb099e006400281e9024a405a02bd2150056046c090800325fa004c01c83e50b6a015c0318083009a4b6c0594063a11a0db4733920e80af000c0098039091203f404d80f68057000c0034029800600e407b4013800600e4009801701ed004e49280390976066c9628021000600040708925021e00ac01c812b0216004c08a4003924a000c33b803900520ebc05f921480534e9c0158021000619dc93c80390976471c1d791c903361a6434d8401080a015c90a817b005210d4031811b02ae4aec103826f21fa3c9a031d2790072008433b83af242a10d41ec84bb000600ac0cd91c9089607a40a382d508c227bc6eb93a115a1000e001896b0cee00e425d838c800719dc93c803903de47742cb840f0d321a6c35389251faa16dc2dc83290052000a01cd0150976134401c811b000d00e601c84bb14e61ffa025c0f501bd00e60109015000e249408f811b009600e490a83e107b2018c46340398cfe0d1c01c408f811e4ce40e7403980962494003811f0cfe12ec90a8acf06de13ec01c834b12450216066804e80c7000401e806325c20372012c01f1b4e19f42cf860303f6557c0128faa80ff022c017403b810a542200bd279002e2c140034017a4f2005c86680068047151c29780bc802f00ec12e83a90fa6005c17d92790d5e161c0dd8023000d005e17586af1002005c2ee84830f1100ee03f82eb05f60bf4357803b0fee180c46192170f9a162a01dd2810076180c4a9407fa4f2038417882fd05ae0084060800101260f6490a855b020600b426b80d3020e183c3e186a30a8e01fa081c2f105fa0b5c01092790182040c0838731272a466402c41078ee61b0493f94510211040e009807a81270004978877d0f2a040c99c807b28a2024a081c02d28a2135a060d279000e1ef408781e106ee065c0dd80c111a60d8435f88010aa60242060c10f03c20ddc0cb94d32a864c1493c801d236e053205ac0c1022602d207dc52f00d903267608d951cd902e61b6804c8167439c1b6408387ce129a026d117003a02cc8778ea12122031474f81510296421c2be85811eda3ebc23b83c524a6443c9a49093099a03ec0108083009a0604844804f0a323fb2059d08d01663a8405c90908167423488b801d115a039405990910b0a217406484f1210d02ce84680b3210e032484840b3884602cc8469091017222b475040f1836e11aa067c01f009d017e217805e8193108402f40c5884a017a061c49300bd02e6216805e8157142402f40a587ea017a050c50100bd00be295802e8133113c017408182ce00ba012c451005d0046008805e802f030c00b400d88360032011d4d30dd500160108004802f02e41cd401586221c1a006c0cf02f900261c38098800f002429b801702b60564010801502064b5c0068006802b002429b8017018e0e440ad4009802a002400b80f102b60e1c0508024802b005c1c88022801b005400680f102064e8c124401581e2485425d914d07ca0f2c081400d81e2040c96b84bd001a11242a680810826) (ReplayFast.packedGroup 6 0x131400540138006001c054806b027500460c0937e8017041406480c50021001e002800b0086012c024800300c6538c003852d0109001e05680070151004685290b10a323fc2002d091000a00a432b801500ae021c026908d008201f400884d1099e02bc8b0813f0872405c8498131023900460148657002a015c043804d211a00c403e84d1099e05ec057916122d604fc02e4005809a423403e807f00060094026908d002601f401a8057236254b4002803f003e02843934005809a423403e8057004a00d40098179004600c401080a5000a183c008802d01d212bc23d8017215d004603e804d211a015c015400580ae01348468025006a004c0bc8005002100b60128035004601340208031002639bc0168039006602942c7860f081618b2012c041004a5302015d1b102790096026908d008201f407784a7095601243fc402380fa015c01180130006003c0128cc3194600ac65b402580fa004c012838900223824015c0a1014a420a012c3891c6d008e026908d002601f4015802300be05e401a80a5210602ac01b402380fa008c009802b009a42348d880250006003c01a952d014a4212026c003009a0054027800109120104275404fa12200548a180570082405c42e85770115005e00b8034808301f402b808f00ae018c0438013008204ec20a80e5115a0502020c01300ae021c02680290cae018ca718041002a01f404686990d36014c8f2804f0126006a027c25b04be4732020c0630122013c02081b30db601a48f2813a80a7021c02b80630026024400a807d00f20084018808d12f6538c014808304da0954102865700a60274268408389ea3e2c20b808080a7014c0364031802a013434c80290caa16dc02b807d0fee020c846800101e6002200cc01917e600c2040c0710102054c82c407f8112129a004c00900fe3262049c0031ec1002600480b08037002400d409180125472000c4e70001023e0049460811b00240a7408b801204da044c7b50001021e7688000810b002416640818012109a03fc00911fd01f63d2800080f700244b9407980124402013c009004d01dea26800080eb002431e407380123182038c009034101be0048a3080db00245b7406b80123b8a034c0090dc5019e0dc800080cb448c00040638012539a030d30b0001017e872800080b744940004059a26e000202bd1170001013634b800080971a3c00040498d4e0002023c68d0001011633c8000808719d4000403f801235ba01ac009006900f600481e4807700240f440398012294201bc00914a900ce0048a5880630024603402d8012294a015c0091af900a634a8000804b00246b840238012361200fc0091b0100760978000800f002400340198012038a00bc0090142073c6b88d6d002231c46b788290ce2183c183858f09b21e1a00ad0150001004e0f780008023010c0018009000235d41c0805b1975003e00194b31e990036000800929421a9c03b93ec80170d940004009a4f20002003c18103d10016050908280030014a6f8000800b008400280070176001400380db000200a40038005011214bc00f801d019600048a6804501a2000c01a80750cde027c06d802b067e0094070860f014a18b43ca87970e5a1dfc8cc918f042a17241fb811100c1001e003800125fa002400f800100160f9400693bd00661fc2005c009015a002400f800b001b021c03f400b8236483c0004009801203ea000c00b00220004004c52f070e0192000c007001200048dd8011001e002a004c0010012001c06b81350012000400380d7001a0084095400d80160044004838700310006008800b070e007c0048007009600440068001008e133c2e983d90056369c070858f1255004600380fb00120084016800b00d6000406c801f006e174c267919907b21cc43b9838100ce369c97880e0801f0e1c09c4009801204e4004801502150026007800901f248c4304800501ee002c006800305ea3d5c24e8415003a070c008901c8013001407b833f0012002c0188021001e18a400680010232085c00e80ab01fe038400b802302924b9c3c181430ed61ccc970832105924c1a007c00f001200e401d800100da004c0a192e08077003c00583870073002c000805900ca011c0a18045280d003e005800d0002000c00e800f002a035403280470156050c02289af00be03843b183890f3a023401f4015870e002a007c01d001a0004001806900da00ac03980ab0286011402f875d0ec61df43ce92f10c5a0384306867d049e0aaa005c007000a003c068801500ea036c00585d309d20e4404b4015800a003c00a801d000202ec03a8003006a00340a180ab2376032c02289af00be03843b1879d011a03da00ac005014d003e00280bb0002008404f80150286003a00ac005000e034403a80010112036c010809f0722025c18480bb002a14bc862801f01c23a540374031800601a41c380d480470034000800301c2156c3b6401780620002007c00501a2022410b92e0801b003400280a7001a003c1c3810a801b005c2688007001a03640028075001e00241f88001021e466439887730702019c03680a325e20384452938c802f003407d801e801b005c0078007001a00040028023005600e407084cf07b206b48dd81288073008c00b800d000a001c01c80bb000a000c01a866f01b605cc07c8da70196)) (q (ReplayFast.packedGroup 3 0x22006c14700dd001600684d10cae016400380110026023400180ad00c6134432b8059011e03c4003801523ca001400d4013801a0072008c3e10006001c20b801d00c500361f08003000e003420b855f242201dc031400d899a0fa40068011000a039400a8027002614bc0044013800602a401781b708fe538c441803d00b601943a586590129001613080048023099c002400d800a002c1f087f707b2000c323806b002201140238021002601ec0064013821e001c093807100e60064028806c801b00849a0800700ea00ec1e1800d0c4e0954040401180b20194047400b80aa000c0108011221a001c009813b01da) (q (ReplayFast.packedGroup 1 0x19c00080030096007432b8f95099e10e400640058002001400380850002003c025801d0cae002c2674005800a01842674001802a000400a80098a66) (ReplayFast.packedGroup 0 0x150012021400280670002000c00e8f3d1f2a0032000c085000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30978 : (runProg 6 (evenMask 217) (s30978,get4 s30978 0) p30978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h76 h84 h93 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30978 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4030 u76 76),Z7420,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z4777 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1793,Z5347,Z1793,Z1793⟩,⟨(R u126 (R u117 Z2800 117) 126),Z5805,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4278,(R Z7749 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1053 117),(R Z4876 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2019 71),Z5447,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3069 u127 127),(R Z6814 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4419 u93 93) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1228,Z4989,Z1228,Z1228⟩,⟨Z2247,(R (R (R Z5541 u93 93) u102 102) u127 127),Z2247,Z2247⟩,⟨Z3471,(R (R Z6969 u52 52) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z679,Z4602,Z679,Z679⟩,⟨(R u31 Z1554 31),(R Z5232 u93 93),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2500,(R Z5646 u127 127),Z2500,Z2500⟩,⟨Z3780,(R (R Z7170 u52 52) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4086,(R (R Z7481 u52 52) u116 116),(R u65 Z24 65)⟩,⟨Z895,(R (R Z4799 u76 76) u93 93),Z895,Z895⟩,⟨Z1823,(R Z5370 u102 102),Z1823,Z1823⟩,⟨Z2858,(R Z5842 u127 127),Z2858,Z2858⟩⟩,⟨⟨(R Z297 u102 102),(R Z4310 u127 127),(R Z7812 u108 108),(R Z297 u102 102)⟩,⟨Z1113,(R Z4926 u102 102),Z1113,Z1113⟩,⟨Z2074,Z5476,Z2074,Z2074⟩,⟨(R u31 Z3231 31),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨(R u106 Z485 106),Z4449,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5023,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R (R Z5571 u93 93) u127 127),Z2336,Z2336⟩,⟨Z3534,(R Z7023 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z707 7),(R Z4647 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5257 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z5677,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3833,Z7235,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4195,(R (R Z7550 u52 52) u116 116),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),(R (R Z4821 u76 76) u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5401,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2926 u116 116),Z6731,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4350,(R (R (R Z7849 u52 52) u108 108) u116 116),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z4946,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5498 u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3335,(R (R Z6881 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z547,Z4486,Z547,Z547⟩,⟨(R u31 Z1352 31),Z5049,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2407,Z5593,Z2407,Z2407⟩,⟨Z3610,Z7054,Z3610,Z3610⟩⟩,⟨⟨Z758,Z4687,Z758,Z758⟩,⟨(R u1 Z1668 1),(R Z5297 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2632,(R Z5707 u127 127),Z2632,Z2632⟩,⟨Z3883,(R Z7289 u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4248,(R Z7646 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1004 84),(R Z4844 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1977,(R Z5425 u93 93),Z1977,Z1977⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6760 u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4386 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1202,(R (R Z4968 u93 93) u102 102),Z1202,Z1202⟩,⟨Z2204,(R (R Z5521 u93 93) u102 102),Z2204,Z2204⟩,⟨Z3386,Z6925,Z3386,Z3386⟩⟩,⟨⟨Z621,(R Z4531 u102 102),Z621,Z621⟩,⟨(R u84 Z1425 84),Z5210,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2451 u127 127),Z5623,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3656,Z7111,Z3656,Z3656⟩⟩,⟨⟨Z800,(R (R Z4737 u76 76) u93 93),Z800,Z800⟩,⟨(R u106 Z1740 106),(R Z5327 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2664 u116 116),(R Z5741 u102 102),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z7339 u108 108),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4046 u76 76) u127 127),Z7439,(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R Z4783 u76 76) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1799,(R Z5352 u102 102),Z1799,Z1799⟩,⟨(R u126 Z2813 126),(R Z5815 u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4286,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z4886 u76 76),Z1076,Z1076⟩,⟨Z2030,(R Z5453 u127 127),Z2030,Z2030⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6819 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4426 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z4994,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2251,(R Z5557 u93 93),Z2251,Z2251⟩,⟨Z3500,Z6979,Z3500,Z3500⟩⟩,⟨⟨Z684,(R Z4618 u127 127),Z684,Z684⟩,⟨(R u31 Z1560 31),(R Z5236 u102 102),(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨(R Z2504 u110 110),(R Z5654 u102 102),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3787,Z7188,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4095,(R Z7485 u108 108),(R u65 Z28 65)⟩,⟨(R u84 Z902 84),(R Z4804 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1831,Z5383,Z1831,Z1831⟩,⟨Z2878,(R Z5851 u127 127),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z317 7),(R Z4316 u93 93),(R (R Z7825 u52 52) u116 116),(R u7 Z317 7)⟩,⟨Z1118,Z4932,Z1118,Z1118⟩,⟨(R Z2078 u102 102),Z5482,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3303 126),(R (R Z6861 u52 52) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z497,Z4459,Z497,Z497⟩,⟨Z1317,Z5031,Z1317,Z1317⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5576 u93 93) u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3550,(R (R (R Z7032 u52 52) u108 108) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z716 7),Z4654,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,(R Z5263 u102 102),Z1649,Z1649⟩,⟨Z2560,Z5681,Z2560,Z2560⟩,⟨Z3859,(R Z7252 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4200 u93 93),(R Z7590 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z947 84),(R Z4826 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1873,(R Z5407 u127 127),Z1873,Z1873⟩,⟨(R Z2930 u116 116),Z6741,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4362,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z4951 u127 127),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u121 Z2126 121),(R Z5507 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,Z6889,Z3352,Z3352⟩⟩,⟨⟨Z553,Z4496,Z553,Z553⟩,⟨Z1376,(R Z5194 u93 93),Z1376,Z1376⟩,⟨Z2418,(R Z5599 u102 102),Z2418,Z2418⟩,⟨Z3615,Z7062,Z3615,Z3615⟩⟩,⟨⟨Z775,Z4698,Z775,Z775⟩,⟨(R u65 Z1694 65),Z5310,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2638 u52 52),(R Z5723 u102 102),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨(R Z3971 u127 127),Z7295,(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4255,(R (R (R Z7683 u52 52) u108 108) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1013 84),(R (R Z4851 u76 76) u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1990 7),Z5431,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),Z6773,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4393 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1210,(R Z4973 u93 93),Z1210,Z1210⟩,⟨Z2214,(R Z5526 u93 93),Z2214,Z2214⟩,⟨Z3422,Z6929,Z3422,Z3422⟩⟩,⟨⟨Z632,(R Z4544 u102 102),Z632,Z632⟩,⟨(R u84 Z1435 84),Z5217,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u46 Z2456 46),Z5629,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3716,(R (R Z7133 u28 28) u108 108),Z3716,Z3716⟩⟩,⟨⟨(R Z807 u76 76),(R Z4743 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u106 Z1753 106),(R Z5333 u93 93),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u117 Z2749 117),(R Z5750 u102 102),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨(R Z4002 u76 76),(R (R Z7358 u28 28) u108 108),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4060,(R Z7447 u28 28),(R u1 Z16 1)⟩,⟨Z864,(R Z4787 u76 76),Z864,Z864⟩,⟨Z1814,Z5358,Z1814,Z1814⟩,⟨Z2831,Z5821,Z2831,Z2831⟩⟩,⟨⟨Z268,Z4294,(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116),Z268⟩,⟨Z1088,(R Z4896 u76 76),Z1088,Z1088⟩,⟨Z2044,(R Z5458 u102 102),Z2044,Z2044⟩,⟨(R (R Z3119 u116 116) u122 122),Z6833,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z443,Z4434,Z443,Z443⟩,⟨(R u121 Z1265 121),(R Z5001 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2261,(R Z5561 u93 93),Z2261,Z2261⟩,⟨Z3506,(R Z6988 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z692,Z4624,Z692,Z692⟩,⟨(R u31 Z1566 31),Z5242,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R u57 Z2515 57),(R Z5658 u102 102),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3825,Z7199,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4112,(R Z7508 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z906 84),(R (R Z4812 u76 76) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1841 u52 52),(R Z5389 u127 127),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z5860,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4326 u102 102),(R (R Z7830 u52 52) u116 116),(R u71 Z321 71)⟩,⟨Z1126,Z4937,Z1126,Z1126⟩,⟨(R Z2082 u102 102),(R Z5487 u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R Z3315 u127 127),(R (R Z6867 u52 52) u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z515,(R Z4466 u127 127),Z515,Z515⟩,⟨Z1328,Z5036,Z1328,Z1328⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5584 u93 93),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3568,Z7037,Z3568,Z3568⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4667,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R Z1653 u95 95),Z5278,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5691,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3863,(R Z7268 u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4220,Z7615,(R u65 Z68 65)⟩,⟨Z958,(R Z4832 u76 76),Z958,Z958⟩,⟨(R u117 Z1914 117),Z5415,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2947 57),(R (R Z6746 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4367 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z4955 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5512 u93 93),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3372,(R Z6913 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z561,Z4508,Z561,Z561⟩,⟨(R Z1389 u95 95),Z5200,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2431,(R Z5603 u102 102),Z2431,Z2431⟩,⟨Z3620,Z7070,Z3620,Z3620⟩⟩,⟨⟨Z782,(R Z4708 u127 127),Z782,Z782⟩,⟨(R u65 Z1701 65),Z5314,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,(R Z5729 u102 102),Z2656,Z2656⟩,⟨(R Z3983 u76 76),Z7301,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4262,(R (R (R Z7695 u28 28) u52 52) u116 116),(R Z164 u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z4858 u76 76) u102 102) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1996 7),Z5436,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),Z6786,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z386,(R Z4400 u93 93),Z386,Z386⟩,⟨(R u84 Z1219 84),(R (R Z4978 u93 93) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2233,(R (R Z5531 u93 93) u127 127),Z2233,Z2233⟩,⟨Z3433,(R Z6936 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4549 u102 102) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5222 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2463,Z5635,Z2463,Z2463⟩,⟨Z3742,(R Z7154 u108 108),Z3742,Z3742⟩⟩,⟨⟨Z811,(R Z4749 u76 76),Z811,Z811⟩,⟨Z1765,(R Z5338 u93 93),Z1765,Z1765⟩,⟨(R u117 Z2758 117),Z5794,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨(R Z4014 u76 76),(R (R Z7381 u52 52) u116 116),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4068 u93 93),(R Z7470 u108 108),(R u65 Z20 65)⟩,⟨Z884,(R Z4793 u76 76),Z884,Z884⟩,⟨Z1818,(R Z5365 u102 102),Z1818,Z1818⟩,⟨(R Z2851 u53 53),(R Z5836 u127 127),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z290,Z4304,(R Z7799 u108 108),Z290⟩,⟨(R (R Z1102 u30 30) u54 54),Z4922,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2061,(R (R Z5463 u102 102) u127 127),Z2061,Z2061⟩,⟨(R u126 Z3201 126),(R Z6841 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z472,Z4440,Z472,Z472⟩,⟨(R u121 Z1277 121),(R Z5009 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R Z5566 u93 93),Z2310,Z2310⟩,⟨Z3524,(R (R Z6997 u28 28) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R Z702 u110 110),Z4642,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u31 Z1574 31),Z5249,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5672,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3829,(R Z7223 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4119 u127 127),(R (R Z7520 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z915,(R (R Z4817 u76 76) u93 93),Z915,Z915⟩,⟨Z1857,(R Z5396 u127 127),Z1857,Z1857⟩,⟨Z2914,(R Z5868 u127 127),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z326 71),Z4342,(R (R (R Z7844 u52 52) u108 108) u116 116),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R Z4941 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),Z5492,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3321,(R (R Z6876 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z541 u76 76),Z4477,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1338 u122 122),(R Z5041 u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5589,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3591,Z7046,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z742 71),(R Z4672 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1657 u95 95),(R Z5291 u127 127),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z5697 u127 127),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3875,(R Z7283 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z87,Z4228,(R (R Z7630 u52 52) u116 116),Z87⟩,⟨(R u84 Z998 84),(R (R Z4837 u76 76) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1937,(R (R Z5420 u93 93) u102 102),Z1937,Z1937⟩,⟨(R u121 Z2957 121),Z6752,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4374 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1186,Z4964,Z1186,Z1186⟩,⟨Z2190,(R Z5516 u93 93),Z2190,Z2190⟩,⟨Z3378,Z6919,Z3378,Z3378⟩⟩,⟨⟨(R Z572 u28 28),(R Z4523 u102 102),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1393 u95 95),Z5206,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2440,Z5618,Z2440,Z2440⟩,⟨Z3649,Z7083,Z3649,Z3649⟩⟩,⟨⟨Z788,(R Z4731 u127 127),Z788,Z788⟩,⟨Z1712,Z5320,Z1712,Z1712⟩,⟨(R Z2660 u116 116),(R Z5733 u102 102),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z3990 u76 76),Z7320,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4267,(R (R Z7730 u52 52) u116 116),(R Z189 u76 76)⟩,⟨Z1024,(R Z4871 u76 76),Z1024,Z1024⟩,⟨(R u71 Z2012 71),Z5441,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),(R (R Z6791 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4414 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1223,Z4983,Z1223,Z1223⟩,⟨(R Z2238 u108 108),(R (R Z5536 u93 93) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3446,(R Z6949 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z657,Z4592,Z657,Z657⟩,⟨(R u126 Z1544 126),(R Z5227 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2479 u64 64),Z5641,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3763,(R (R Z7161 u52 52) u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4770 u76 76) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1788,Z5343,Z1788,Z1788⟩,⟨(R (R u117 Z2767 117) u125 125),Z5799,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨(R Z4024 u76 76),(R (R Z7390 u52 52) u116 116),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4038 u76 76),(R (R Z7421 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z4778 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1794,Z5349,Z1794,Z1794⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z5806 u127 127),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4282,(R (R Z7750 u28 28) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z4882 u76 76) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2021 71),Z5448,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,Z6815,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4420 u93 93) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1232,(R Z4990 u127 127),Z1232,Z1232⟩,⟨Z2248,(R Z5552 u93 93),Z2248,Z2248⟩,⟨Z3472,Z6971,Z3472,Z3472⟩⟩,⟨⟨Z680,Z4610,Z680,Z680⟩,⟨(R u31 Z1555 31),(R Z5233 u93 93),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R (R Z2501 u108 108) u110 110),Z5650,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3783,Z7174,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4092,Z7482,(R u65 Z25 65)⟩,⟨Z897,(R Z4800 u76 76),Z897,Z897⟩,⟨Z1825,(R Z5371 u102 102),Z1825,Z1825⟩,⟨(R u117 Z2863 117),Z5845,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4311 u127 127),(R (R (R Z7813 u52 52) u108 108) u116 116),(R Z298 u102 102)⟩,⟨Z1114,Z4929,Z1114,Z1114⟩,⟨Z2075,Z5478,Z2075,Z2075⟩,⟨(R (R Z3232 u61 61) u64 64),Z6856,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z486 106),Z4450,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5027,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2339,(R Z5572 u93 93),Z2339,Z2339⟩,⟨Z3545,(R (R Z7025 u52 52) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z710 7),(R Z4648 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1643,(R Z5259 u102 102),Z1643,Z1643⟩,⟨(R u121 Z2548 121),Z5678,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3835,Z7241,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4196,(R (R Z7559 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z943,(R (R Z4823 u76 76) u93 93),Z943,Z943⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5402 u127 127),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2927 u116 116),Z6732,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4351,(R (R (R Z7851 u52 52) u108 108) u116 116),(R u71 Z331 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z4947,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u121 Z2121 121),Z5500,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3337,(R (R Z6883 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z548,Z4490,Z548,Z548⟩,⟨(R u31 Z1358 31),(R Z5050 u127 127),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2409,Z5595,Z2409,Z2409⟩,⟨Z3611,Z7056,Z3611,Z3611⟩⟩,⟨⟨Z770,Z4688,Z770,Z770⟩,⟨(R u1 Z1672 1),(R Z5302 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u52 52),(R Z5718 u102 102),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3884,(R (R Z7290 u52 52) u116 116),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4249 u127 127),(R (R Z7648 u28 28) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1007 84),(R Z4847 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1984 7),(R Z5426 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,Z6761,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z364 71),(R Z4387 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1203 u20 20),(R Z4970 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2207,(R Z5523 u93 93),Z2207,Z2207⟩,⟨Z3388,Z6926,Z3388,Z3388⟩⟩,⟨⟨Z623,(R Z4534 u102 102),Z623,Z623⟩,⟨Z1427,(R Z5211 u102 102),Z1427,Z1427⟩,⟨(R Z2452 u127 127),(R Z5624 u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3658,(R Z7114 u108 108),Z3658,Z3658⟩⟩,⟨⟨Z804,(R Z4739 u76 76),Z804,Z804⟩,⟨Z1741,(R Z5328 u93 93),Z1741,Z1741⟩,⟨Z2665,(R (R Z5742 u102 102) u127 127),Z2665,Z2665⟩,⟨(R Z3998 u76 76),Z7340,(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4047 u76 76) u127 127),(R Z7440 u108 108),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z4784 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1802,Z5354,Z1802,Z1802⟩,⟨(R u126 Z2816 126),(R Z5816 u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4287,(R (R Z7759 u28 28) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z4887 u76 76),Z1077,Z1077⟩,⟨Z2033,(R Z5455 u102 102),Z2033,Z2033⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6825 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4427 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),Z4995,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2252,(R (R Z5558 u93 93) u127 127),Z2252,Z2252⟩,⟨Z3501,(R (R Z6980 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z686,(R Z4619 u127 127),Z686,Z686⟩,⟨(R u31 Z1563 31),Z5238,(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z5655 u102 102),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3789,Z7190,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4100,(R (R Z7486 u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R u84 Z903 84),(R Z4806 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1833,Z5385,Z1833,Z1833⟩,⟨Z2888,(R Z5852 u127 127),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z318 71),Z4319,(R Z7827 u108 108),(R u71 Z318 71)⟩,⟨Z1123,Z4934,Z1123,Z1123⟩,⟨(R Z2079 u102 102),Z5483,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 Z3304 126),Z6864,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z500,Z4462,Z500,Z500⟩,⟨Z1320,Z5033,Z1320,Z1320⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5578 u93 93),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3563,(R Z7033 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4655,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1650,(R Z5265 u102 102),Z1650,Z1650⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5686 u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3860,(R (R Z7253 u28 28) u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4204,(R Z7592 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z948 84),(R (R Z4827 u76 76) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1876,Z5409,Z1876,Z1876⟩,⟨(R u57 Z2939 57),Z6743,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4363,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z4952 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R Z5508 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,(R (R Z6899 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z555,Z4502,Z555,Z555⟩,⟨Z1381,Z5195,Z1381,Z1381⟩,⟨Z2420,(R Z5600 u102 102),Z2420,Z2420⟩,⟨Z3616,(R Z7064 u108 108),Z3616,Z3616⟩⟩,⟨⟨Z777,Z4702,Z777,Z777⟩,⟨(R u65 Z1695 65),(R Z5311 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,(R (R Z5724 u102 102) u127 127),Z2651,Z2651⟩,⟨(R Z3974 u76 76),Z7296,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4256,(R Z7690 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z4852 u76 76) u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1992 7),(R Z5432 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R Z6775 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4395 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1213 84),(R Z4974 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2215,(R Z5527 u93 93),Z2215,Z2215⟩,⟨Z3425,(R (R Z6930 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z646 u93 93),(R Z4546 u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u84 Z1438 84),Z5219,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u46 Z2458 46),Z5630,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3718,(R Z7134 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z808,(R Z4744 u76 76),Z808,Z808⟩,⟨Z1754,(R Z5334 u93 93),Z1754,Z1754⟩,⟨(R u117 Z2751 117),(R (R Z5751 u102 102) u127 127),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨(R Z4003 u76 76),(R Z7359 u28 28),(R Z4003 u76 76),(R Z4003 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4062,(R (R Z7449 u28 28) u108 108),(R u1 Z17 1)⟩,⟨Z873,(R (R Z4788 u76 76) u102 102),Z873,Z873⟩,⟨Z1815,Z5360,Z1815,Z1815⟩,⟨Z2833,(R Z5822 u127 127),Z2833,Z2833⟩⟩,⟨⟨Z269,Z4295,(R (R (R Z7766 u28 28) u52 52) u116 116),Z269⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4897 u76 76) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2047,(R Z5459 u102 102),Z2047,Z2047⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6835 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z452,Z4435,Z452,Z452⟩,⟨(R u121 Z1270 121),(R Z5004 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2262,(R Z5563 u93 93),Z2262,Z2262⟩,⟨Z3519,(R (R Z6990 u52 52) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z695,Z4628,Z695,Z695⟩,⟨(R u31 Z1568 31),Z5245,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R u57 Z2516 57),(R Z5660 u102 102),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3826,(R (R Z7200 u52 52) u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4114,(R (R Z7510 u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z907,(R (R Z4813 u76 76) u93 93),Z907,Z907⟩,⟨Z1845,Z5390,Z1845,Z1845⟩,⟨Z2908,(R Z5861 u127 127),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z322 71),(R Z4328 u102 102),(R (R Z7832 u52 52) u116 116),(R u71 Z322 71)⟩,⟨Z1127,(R Z4938 u93 93),Z1127,Z1127⟩,⟨Z2083,Z5488,Z2083,Z2083⟩,⟨Z3317,(R Z6870 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z535,(R Z4467 u127 127),Z535,Z535⟩,⟨Z1331,Z5037,Z1331,Z1331⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5585 u93 93) u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3570,Z7038,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z733 71),Z4668,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1654 u95 95),Z5279,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2596,(R Z5692 u127 127),Z2596,Z2596⟩,⟨Z3864,(R Z7274 u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4223,(R (R Z7616 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z961,(R Z4833 u76 76),Z961,Z961⟩,⟨(R Z1919 u102 102),(R Z5416 u127 127),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6748,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4368 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),Z4958,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5513 u93 93),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3373,(R (R Z6915 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z564,(R Z4510 u127 127),Z564,Z564⟩,⟨(R Z1390 u95 95),Z5201,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2432,(R Z5605 u102 102),Z2432,Z2432⟩,⟨Z3642,(R Z7072 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z783,Z4722,Z783,Z783⟩,⟨(R u65 Z1703 65),Z5315,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,(R Z5730 u102 102),Z2657,Z2657⟩,⟨(R Z3984 u76 76),Z7302,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4263,(R (R Z7716 u52 52) u116 116),(R u84 Z179 84)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4868 u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1997 7),Z5437,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),Z6788,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z387,(R Z4403 u93 93),Z387,Z387⟩,⟨(R u84 Z1220 84),Z4979,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2235,(R (R Z5533 u93 93) u102 102),Z2235,Z2235⟩,⟨Z3437,Z6939,Z3437,Z3437⟩⟩,⟨⟨Z652,(R (R Z4550 u102 102) u127 127),Z652,Z652⟩,⟨(R u126 Z1539 126),(R Z5223 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u46 Z2465 46),Z5636,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3743,Z7155,Z3743,Z3743⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4750 u76 76) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,(R (R Z5339 u93 93) u127 127),Z1770,Z1770⟩,⟨(R u117 Z2761 117),(R Z5795 u127 127),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨(R Z4018 u76 76),(R Z7384 u108 108),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4071,Z7471,(R u65 Z21 65)⟩,⟨(R u84 Z891 84),(R Z4796 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1819,(R Z5366 u102 102),Z1819,Z1819⟩,⟨(R u117 Z2852 117),(R Z5837 u127 127),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z294,Z4306,(R (R Z7801 u52 52) u116 116),Z294⟩,⟨Z1103,(R Z4923 u93 93),Z1103,Z1103⟩,⟨Z2062,Z5473,Z2062,Z2062⟩,⟨(R u126 Z3203 126),(R Z6843 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u106 Z473 106),Z4442,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1282 u93 93),(R Z5010 u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2321 u61 61),(R Z5567 u93 93),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3528,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R Z703 u110 110),Z4644,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u31 Z1579 31),Z5251,(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R u121 Z2541 121),Z5673,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3830,Z7224,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4120 u127 127),(R Z7524 u28 28),(R u1 Z38 1)⟩,⟨Z917,(R (R Z4818 u76 76) u93 93),Z917,Z917⟩,⟨(R (R Z1865 u108 108) u116 116),Z5397,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2920,(R Z5872 u127 127),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z327 71),Z4344,(R Z7845 u108 108),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),Z4943,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5493 u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3323,(R Z6878 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z543 u76 76),Z4478,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1339 u122 122),Z5042,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2401,Z5590,Z2401,Z2401⟩,⟨Z3593,Z7047,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z746 71),Z4674,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1658,Z5293,Z1658,Z1658⟩,⟨(R Z2611 u122 122),(R Z5701 u127 127),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3880,(R (R Z7285 u52 52) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z88,Z4234,(R Z7633 u28 28),Z88⟩,⟨(R u84 Z999 84),(R (R Z4838 u76 76) u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u46 Z1939 46),(R Z5422 u93 93),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2961 121),Z6753,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4375 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1191,(R Z4965 u127 127),Z1191,Z1191⟩,⟨Z2194,(R Z5518 u93 93),Z2194,Z2194⟩,⟨Z3382,Z6920,Z3382,Z3382⟩⟩,⟨⟨Z599,(R Z4524 u102 102),Z599,Z599⟩,⟨Z1421,(R Z5207 u127 127),Z1421,Z1421⟩,⟨(R Z2448 u127 127),Z5619,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3651,Z7095,Z3651,Z3651⟩⟩,⟨⟨Z794,(R Z4732 u127 127),Z794,Z794⟩,⟨Z1715,Z5321,Z1715,Z1715⟩,⟨(R Z2661 u116 116),(R Z5736 u102 102),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z3992 u76 76),Z7332,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨Z194,(R Z4270 u102 102),(R Z7741 u28 28),Z194⟩,⟨Z1044,(R Z4873 u76 76),Z1044,Z1044⟩,⟨(R u71 Z2013 71),(R Z5443 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3058 121),(R Z6802 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4415 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1225 84),Z4984,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2239 u108 108),(R (R Z5537 u93 93) u102 102),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3447,(R Z6955 u108 108),Z3447,Z3447⟩⟩,⟨⟨Z663,Z4594,Z663,Z663⟩,⟨(R u126 Z1545 126),(R Z5228 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2488,(R Z5642 u127 127),Z2488,Z2488⟩,⟨Z3775,(R (R Z7165 u52 52) u116 116),Z3775,Z3775⟩⟩,⟨⟨(R u1 Z827 1),(R Z4771 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1790,Z5344,Z1790,Z1790⟩,⟨(R (R u117 Z2769 117) u125 125),Z5800,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨(R Z4026 u76 76),(R Z7392 u108 108),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4039 u76 76),(R Z7430 u108 108),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z4781 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1796,Z5350,Z1796,Z1796⟩,⟨(R u126 (R u117 Z2807 117) 126),Z5809,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4284,(R Z7751 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1062 117),(R Z4883 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2022 71),Z5451,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z6816 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4422,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z4991 u102 102),Z1235,Z1235⟩,⟨Z2249,(R Z5553 u93 93),Z2249,Z2249⟩,⟨Z3473,(R Z6972 u28 28),Z3473,Z3473⟩⟩,⟨⟨Z681,Z4611,Z681,Z681⟩,⟨(R u31 Z1556 31),(R (R Z5234 u93 93) u127 127),(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z5651 u127 127),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3784,Z7176,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4093,(R Z7483 u108 108),(R u65 Z26 65)⟩,⟨Z899,(R Z4801 u76 76),Z899,Z899⟩,⟨Z1827,(R (R Z5372 u102 102) u127 127),Z1827,Z1827⟩,⟨(R u117 Z2864 117),(R Z5846 u127 127),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4314 u93 93),(R (R Z7821 u52 52) u116 116),(R u7 Z308 7)⟩,⟨Z1115,Z4930,Z1115,Z1115⟩,⟨Z2076,(R Z5480 u127 127),Z2076,Z2076⟩,⟨(R u126 Z3301 126),Z6858,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z487 u76 76),Z4451,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5029,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5574 u93 93),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3546,Z7030,Z3546,Z3546⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4650,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1644,(R Z5260 u102 102),Z1644,Z1644⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5679 u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3854,(R Z7244 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4197 u93 93),(R (R (R Z7562 u52 52) u108 108) u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z944 84),(R (R Z4824 u76 76) u93 93),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5405,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2928,Z6733,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z332 71),Z4352,(R (R Z7852 u52 52) u116 116),(R u71 Z332 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z4949,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u121 Z2123 121),Z5501,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3341,Z6885,Z3341,Z3341⟩⟩,⟨⟨Z550,Z4492,Z550,Z550⟩,⟨(R Z1365 u28 28),Z5054,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2411,Z5596,Z2411,Z2411⟩,⟨Z3612,Z7057,Z3612,Z3612⟩⟩,⟨⟨Z771,(R Z4690 u127 127),Z771,Z771⟩,⟨(R u65 Z1689 65),Z5305,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u52 52),(R Z5719 u102 102),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3939,(R (R Z7292 u52 52) u116 116),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4251 u127 127),(R Z7649 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z4848 u76 76) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1986 7),(R Z5428 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),(R (R Z6762 u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4388 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1205 u20 20),(R Z4971 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2210,(R Z5524 u93 93),Z2210,Z2210⟩,⟨Z3413,Z6927,Z3413,Z3413⟩⟩,⟨⟨Z626,(R Z4535 u102 102),Z626,Z626⟩,⟨(R u84 Z1429 84),Z5214,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2453 u127 127),Z5625,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3672,(R Z7118 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4740 u76 76) u102 102),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u106 Z1746 106),(R (R Z5329 u93 93) u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2746 117),(R Z5745 u102 102),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨(R Z3999 u76 76),Z7350,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4048 u76 76) u127 127),(R (R Z7442 u52 52) u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R (R Z4785 u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1805,Z5356,Z1805,Z1805⟩,⟨Z2825,Z5817,Z2825,Z2825⟩⟩,⟨⟨Z247,Z4288,(R (R (R Z7761 u28 28) u52 52) u116 116),Z247⟩,⟨Z1079,(R (R Z4888 u76 76) u127 127),Z1079,Z1079⟩,⟨Z2041,(R Z5456 u102 102),Z2041,Z2041⟩,⟨Z3104,(R (R Z6827 u52 52) u116 116),Z3104,Z3104⟩⟩,⟨⟨Z436,(R Z4428 u102 102),Z436,Z436⟩,⟨(R u57 Z1245 57),Z4996,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2259,(R Z5559 u93 93),Z2259,Z2259⟩,⟨Z3503,(R Z6982 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z689,(R Z4620 u127 127),Z689,Z689⟩,⟨(R u31 Z1564 31),Z5239,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2507,(R Z5656 u102 102),Z2507,Z2507⟩,⟨Z3821,(R Z7192 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4103,(R (R Z7488 u52 52) u116 116),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),(R Z4807 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1836,Z5387,Z1836,Z1836⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z5855,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4320,(R (R (R Z7828 u52 52) u108 108) u116 116),(R u71 Z319 71)⟩,⟨Z1124,Z4935,Z1124,Z1124⟩,⟨(R Z2080 u102 102),Z5485,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 Z3305 126),(R Z6865 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z503,Z4463,Z503,Z503⟩,⟨Z1322,Z5034,Z1322,Z1322⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5579 u93 93),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3564,(R (R Z7034 u52 52) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4662,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1651,(R Z5266 u102 102),Z1651,Z1651⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5688,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3861,(R Z7254 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4211 u102 102),(R (R Z7593 u28 28) u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),(R Z4829 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u117 Z1909 117),Z5410,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2941 57),(R Z6744 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4364,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z4953,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u106 Z2171 106),(R Z5509 u93 93),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3355,Z6901,Z3355,Z3355⟩⟩,⟨⟨Z557,Z4504,Z557,Z557⟩,⟨Z1387,Z5196,Z1387,Z1387⟩,⟨Z2428,(R Z5601 u102 102),Z2428,Z2428⟩,⟨Z3617,Z7065,Z3617,Z3617⟩⟩,⟨⟨Z779,(R Z4706 u127 127),Z779,Z779⟩,⟨(R u65 Z1698 65),(R Z5312 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,(R Z5725 u102 102),Z2652,Z2652⟩,⟨(R Z3976 u76 76),(R Z7297 u28 28),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4259 u93 93),(R Z7691 u28 28),(R Z162 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4853 u76 76) u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1993 7),Z5434,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),(R (R Z6777 u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4396 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1215 84),(R Z4976 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2226,(R Z5529 u93 93),Z2226,Z2226⟩,⟨Z3427,Z6931,Z3427,Z3427⟩⟩,⟨⟨Z647,(R Z4547 u102 102),Z647,Z647⟩,⟨(R Z1443 u76 76),Z5220,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2459,Z5632,Z2459,Z2459⟩,⟨Z3727,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3727,Z3727⟩⟩,⟨⟨(R Z809 u76 76),(R Z4745 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u106 Z1758 106),(R Z5335 u93 93),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u117 Z2755 117),(R (R Z5752 u102 102) u127 127),(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨(R Z4004 u76 76),(R (R (R Z7360 u28 28) u52 52) u116 116),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4064,(R Z7450 u28 28),(R u1 Z18 1)⟩,⟨Z881,(R Z4790 u76 76),Z881,Z881⟩,⟨Z1816,(R Z5362 u127 127),Z1816,Z1816⟩,⟨Z2834,(R Z5827 u127 127),Z2834,Z2834⟩⟩,⟨⟨Z270,Z4302,(R (R (R Z7768 u28 28) u52 52) u116 116),Z270⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4903 u76 76) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2050,(R Z5461 u102 102),Z2050,Z2050⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z6837 u52 52) u116 116),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z454,Z4436,Z454,Z454⟩,⟨(R u121 Z1271 121),(R Z5005 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2264 u42 42),(R Z5564 u93 93),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3521,(R Z6994 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z700 u110 110),Z4631,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u31 Z1569 31),(R Z5246 u127 127),(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨(R u57 Z2521 57),(R Z5661 u102 102),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3827,(R Z7211 u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4115,(R Z7512 u28 28),(R u65 Z34 65)⟩,⟨Z909,(R (R Z4814 u76 76) u93 93),Z909,Z909⟩,⟨Z1848,Z5391,Z1848,Z1848⟩,⟨Z2912,(R Z5862 u127 127),Z2912,Z2912⟩⟩,⟨⟨(R u71 Z324 71),Z4334,(R (R (R Z7838 u52 52) u108 108) u116 116),(R u71 Z324 71)⟩,⟨Z1128,Z4939,Z1128,Z1128⟩,⟨(R u57 Z2095 57),Z5489,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,(R (R Z6872 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z538,(R Z4468 u127 127),Z538,Z538⟩,⟨(R Z1336 u122 122),Z5039,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5586 u93 93) u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3572,Z7041,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z736 71),(R Z4670 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1655 u95 95),(R Z5284 u127 127),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2605,Z5695,Z2605,Z2605⟩,⟨Z3866,(R (R Z7276 u52 52) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4224,(R Z7627 u108 108),(R u65 Z70 65)⟩,⟨Z969,(R Z4835 u76 76),Z969,Z969⟩,⟨(R u46 Z1933 46),(R Z5417 u127 127),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2955 121),Z6749,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4370 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z4959,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z5514 u93 93),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3375,Z6917,Z3375,Z3375⟩⟩,⟨⟨(R Z569 u28 28),(R Z4512 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1391,Z5203,Z1391,Z1391⟩,⟨Z2434,(R Z5606 u102 102),Z2434,Z2434⟩,⟨Z3645,Z7077,Z3645,Z3645⟩⟩,⟨⟨Z784,(R Z4727 u127 127),Z784,Z784⟩,⟨(R u65 Z1704 65),(R Z5316 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R (R Z5731 u102 102) u127 127),Z2658,Z2658⟩,⟨(R Z3986 u76 76),Z7308,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4264,(R Z7723 u108 108),(R u84 Z183 84)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4869 u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2007 71),Z5438,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),(R Z6789 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4410 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1221 84),(R Z4980 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2236 u108 108),(R (R Z5534 u93 93) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3443,Z6940,Z3443,Z3443⟩⟩,⟨⟨Z653,(R (R Z4551 u102 102) u127 127),Z653,Z653⟩,⟨(R u126 Z1541 126),(R (R Z5224 u93 93) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2469 46),(R Z5637 u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3756,(R (R Z7156 u52 52) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z817 1),(R Z4768 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,Z5340,Z1773,Z1773⟩,⟨(R u117 Z2764 117),Z5796,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨(R Z4020 u76 76),(R Z7388 u108 108),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4074,(R (R Z7472 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u84 Z892 84),(R Z4797 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1820,(R Z5367 u102 102),Z1820,Z1820⟩,⟨(R u117 Z2854 117),Z5838,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R Z295 u102 102),Z4307,(R Z7808 u108 108),(R Z295 u102 102)⟩,⟨Z1107,Z4924,Z1107,Z1107⟩,⟨Z2064,Z5474,Z2064,Z2064⟩,⟨(R u126 Z3208 126),(R (R Z6844 u28 28) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u106 Z476 106),Z4443,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1288,(R (R Z5011 u102 102) u127 127),Z1288,Z1288⟩,⟨Z2332,(R Z5569 u93 93),Z2332,Z2332⟩,⟨Z3530,(R Z7018 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R Z704 u110 110),(R Z4645 u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1606,Z5253,Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z5674,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3831,(R (R Z7225 u52 52) u116 116),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4191,(R (R Z7527 u28 28) u108 108),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R (R Z4819 u76 76) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1866 u108 108),Z5398,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2924,Z6725,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z328 71),Z4346,(R (R Z7846 u52 52) u116 116),(R u71 Z328 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z4944,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5496,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3325,(R (R (R Z6879 u52 52) u108 108) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z544 u76 76),Z4479,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1340 u122 122),Z5045,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2402,Z5591,Z2402,Z2402⟩,⟨Z3594,(R Z7049 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z749 71),Z4682,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z5295,Z1659,Z1659⟩,⟨(R (R Z2612 u116 116) u122 122),Z5705,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3881,(R Z7287 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4246,(R Z7639 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1001 84),(R Z4840 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u46 Z1942 46),(R Z5423 u93 93),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2962 121),(R Z6754 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4379 u93 93) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1197,(R Z4966 u93 93),Z1197,Z1197⟩,⟨Z2196,(R Z5519 u93 93),Z2196,Z2196⟩,⟨Z3384,Z6921,Z3384,Z3384⟩⟩,⟨⟨Z609,(R Z4527 u102 102),Z609,Z609⟩,⟨(R u84 Z1422 84),(R Z5208 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2449,Z5620,Z2449,Z2449⟩,⟨Z3653,Z7104,Z3653,Z3653⟩⟩,⟨⟨Z798,(R Z4734 u76 76),Z798,Z798⟩,⟨Z1718,Z5324,Z1718,Z1718⟩,⟨(R Z2662 u116 116),(R (R Z5737 u102 102) u127 127),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R (R Z3994 u76 76) u93 93),(R Z7333 u28 28),(R (R Z3994 u76 76) u93 93),(R (R Z3994 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4271 u102 102),(R Z7743 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1046 u53 53),(R Z4874 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2016 71),Z5445,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3059 121),(R (R Z6804 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4416 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1226 84),Z4985,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2240 u108 108),(R (R Z5539 u93 93) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3469,(R (R Z6957 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u46 Z667 46),Z4596,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u126 Z1546 126),(R Z5229 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2489,Z5644,Z2489,Z2489⟩,⟨Z3776,(R Z7167 u108 108),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z840 65),(R Z4772 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,Z5345,Z1791,Z1791⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z5801 u127 127),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨(R Z4027 u76 76),(R (R (R Z7393 u52 52) u108 108) u116 116),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4042 u76 76),Z7431,(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4782 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1797,(R Z5351 u127 127),Z1797,Z1797⟩,⟨(R u126 Z2809 126),(R Z5810 u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4285,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1070 u93 93),(R Z4884 u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2023 71),Z5452,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6818,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4425 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z4993,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2250,(R Z5554 u93 93),Z2250,Z2250⟩,⟨Z3498,(R Z6978 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z683,Z4614,Z683,Z683⟩,⟨(R u31 Z1557 31),Z5235,(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z5652 u127 127),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3786,(R Z7184 u108 108),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4094,(R (R (R Z7484 u52 52) u108 108) u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z901 84),(R (R Z4802 u76 76) u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1829,Z5382,Z1829,Z1829⟩,⟨(R Z2876 u127 127),Z5850,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4315 u93 93),(R Z7823 u108 108),(R u7 Z314 7)⟩,⟨Z1116,Z4931,Z1116,Z1116⟩,⟨(R Z2077 u102 102),Z5481,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 Z3302 126),(R Z6859 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z493,Z4458,Z493,Z493⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5030,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5575 u93 93),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3547,(R Z7031 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z714 7),Z4651,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1646,(R Z5261 u102 102),Z1646,Z1646⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5680,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3858,(R Z7250 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4199 u93 93),(R (R Z7576 u52 52) u116 116),(R u65 Z63 65)⟩,⟨(R u84 Z945 84),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,Z5406,Z1871,Z1871⟩,⟨(R Z2929 u116 116),(R Z6738 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4358,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),Z4950,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),(R Z5502 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3351,Z6887,Z3351,Z3351⟩⟩,⟨⟨Z551,Z4494,Z551,Z551⟩,⟨Z1370,(R Z5056 u127 127),Z1370,Z1370⟩,⟨Z2413,(R Z5597 u127 127),Z2413,Z2413⟩,⟨Z3613,Z7061,Z3613,Z3613⟩⟩,⟨⟨Z774,(R Z4691 u127 127),Z774,Z774⟩,⟨(R u65 Z1692 65),(R Z5306 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2637 u52 52),(R Z5720 u102 102),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3947,Z7293,Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4252 u127 127),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1010 84),(R (R Z4850 u76 76) u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1987 7),(R Z5429 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),Z6768,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4392 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),(R Z4972 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2212,(R Z5525 u93 93),Z2212,Z2212⟩,⟨Z3415,(R Z6928 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z629,(R Z4543 u102 102),Z629,Z629⟩,⟨(R u84 Z1431 84),Z5215,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2454,Z5626,Z2454,Z2454⟩,⟨Z3689,(R Z7132 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R Z806 u76 76),(R Z4742 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u106 Z1752 106),(R Z5332 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2748 117),(R (R Z5746 u102 102) u127 127),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨(R Z4001 u76 76),(R Z7356 u28 28),(R Z4001 u76 76),(R Z4001 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4056,(R Z7446 u28 28),(R u1 Z15 1)⟩,⟨Z859,(R Z4786 u76 76),Z859,Z859⟩,⟨Z1813,Z5357,Z1813,Z1813⟩,⟨Z2830,Z5820,Z2830,Z2830⟩⟩,⟨⟨Z267,Z4291,(R (R Z7763 u28 28) u108 108),Z267⟩,⟨Z1082,(R (R Z4893 u76 76) u127 127),Z1082,Z1082⟩,⟨Z2042,(R Z5457 u102 102),Z2042,Z2042⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z6832,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z440,Z4433,Z440,Z440⟩,⟨(R u57 Z1248 57),Z5000,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2260,(R Z5560 u93 93),Z2260,Z2260⟩,⟨Z3505,Z6987,Z3505,Z3505⟩⟩,⟨⟨Z690,Z4623,Z690,Z690⟩,⟨(R u31 Z1565 31),Z5240,(R u31 Z1565 31),(R u31 Z1565 31)⟩,⟨(R u57 Z2509 57),(R Z5657 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3823,(R Z7198 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4104,(R Z7502 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z905 84),(R Z4811 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1839 u52 52),Z5388,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5856 u127 127),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4322,(R Z7829 u108 108),(R u71 Z320 71)⟩,⟨Z1125,(R Z4936 u127 127),Z1125,Z1125⟩,⟨Z2081,Z5486,Z2081,Z2081⟩,⟨(R u126 Z3306 126),Z6866,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z514,Z4464,Z514,Z514⟩,⟨Z1326,(R Z5035 u127 127),Z1326,Z1326⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5580 u93 93) u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3566,(R (R Z7036 u52 52) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z723 7),Z4666,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1652,(R (R Z5267 u102 102) u127 127),Z1652,Z1652⟩,⟨(R (R Z2585 u54 54) u58 58),Z5690,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3862,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4219,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z952 84),(R Z4831 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u117 Z1911 117),(R Z5411 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2946 57),Z6745,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4366 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),Z4954,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z5510 u93 93) u102 102),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3357,(R Z6907 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z559,Z4506,Z559,Z559⟩,⟨(R Z1388 u95 95),(R Z5197 u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2429,(R Z5602 u102 102),Z2429,Z2429⟩,⟨Z3619,Z7068,Z3619,Z3619⟩⟩,⟨⟨Z780,(R Z4707 u127 127),Z780,Z780⟩,⟨(R u65 Z1700 65),(R Z5313 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,(R Z5726 u102 102),Z2655,Z2655⟩,⟨(R Z3982 u76 76),Z7300,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨Z163,(R Z4260 u93 93),(R (R Z7693 u28 28) u108 108),Z163⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4857 u76 76) u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1995 7),Z5435,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),(R Z6783 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4399 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1217,(R Z4977 u93 93),Z1217,Z1217⟩,⟨Z2232,(R Z5530 u93 93),Z2232,Z2232⟩,⟨Z3428,Z6934,Z3428,Z3428⟩⟩,⟨⟨(R Z650 u93 93),(R Z4548 u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u31 Z1461 31),(R Z5221 u127 127),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2461,Z5633,Z2461,Z2461⟩,⟨Z3739,Z7152,Z3739,Z3739⟩⟩,⟨⟨(R Z810 u76 76),(R Z4746 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1761 u102 102),(R Z5337 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2757 117),Z5793,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨(R (R Z4006 u76 76) u102 102),(R Z7379 u108 108),(R (R Z4006 u76 76) u102 102),(R (R Z4006 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4067 u93 93),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u65 Z19 65)⟩,⟨Z882,(R Z4792 u76 76),Z882,Z882⟩,⟨Z1817,(R Z5364 u102 102),Z1817,Z1817⟩,⟨(R Z2849 u53 53),(R Z5831 u127 127),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z287,Z4303,Z7798,Z287⟩,⟨(R (R Z1101 u30 30) u54 54),Z4921,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2052,(R Z5462 u102 102),Z2052,Z2052⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z6840 u28 28),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R Z462 u42 42),Z4438,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1276 121),(R Z5006 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R (R Z5565 u93 93) u127 127),Z2295,Z2295⟩,⟨Z3522,(R Z6995 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z701 u110 110),Z4639,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u31 Z1571 31),(R Z5247 u102 102),(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R u121 Z2535 121),(R (R Z5662 u102 102) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3828,(R Z7217 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4116,(R Z7518 u108 108),(R u1 Z36 1)⟩,⟨Z910,(R (R (R Z4815 u76 76) u93 93) u102 102),Z910,Z910⟩,⟨Z1851,Z5394,Z1851,Z1851⟩,⟨Z2913,(R Z5867 u127 127),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z325 71),Z4340,(R Z7843 u108 108),(R u71 Z325 71)⟩,⟨Z1129,Z4940,Z1129,Z1129⟩,⟨(R u57 Z2097 57),Z5491,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3319,(R Z6874 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z540 u76 76),(R Z4470 u102 102),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1337 u122 122),Z5040,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5587 u102 102),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3589,(R Z7043 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z740 71),(R Z4671 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1656 u95 95),Z5285,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R (R Z2607 u116 116) u122 122),Z5696,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3868,Z7277,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4226,(R (R (R Z7628 u52 52) u108 108) u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),(R Z4836 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u46 Z1935 46),(R Z5419 u93 93),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2956 121),Z6750,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4371 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z4960,Z1182,Z1182⟩,⟨Z2189,(R Z5515 u93 93),Z2189,Z2189⟩,⟨Z3376,Z6918,Z3376,Z3376⟩⟩,⟨⟨(R Z570 u28 28),(R Z4518 u102 102),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1392 u95 95),Z5205,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2438,(R (R Z5607 u102 102) u127 127),Z2438,Z2438⟩,⟨Z3647,(R Z7078 u108 108),Z3647,Z3647⟩⟩,⟨⟨Z787,(R Z4730 u127 127),Z787,Z787⟩,⟨Z1706,Z5319,Z1706,Z1706⟩,⟨Z2659,(R Z5732 u102 102),Z2659,Z2659⟩,⟨(R Z3988 u76 76),Z7309,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4266,(R (R (R Z7728 u52 52) u108 108) u116 116),(R u84 Z186 84)⟩,⟨Z1023,(R Z4870 u76 76),Z1023,Z1023⟩,⟨(R u71 Z2010 71),Z5440,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3047 121),Z6790,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4411 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,Z4982,Z1222,Z1222⟩,⟨(R Z2237 u108 108),(R (R Z5535 u93 93) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3445,Z6945,Z3445,Z3445⟩⟩,⟨⟨Z654,Z4590,Z654,Z654⟩,⟨(R u126 Z1542 126),(R Z5226 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2472,Z5638,Z2472,Z2472⟩,⟨Z3762,(R Z7159 u108 108),Z3762,Z3762⟩⟩,⟨⟨(R u1 Z823 1),(R Z4769 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1779,(R Z5341 u102 102),Z1779,Z1779⟩,⟨(R (R u117 Z2766 117) u125 125),Z5797,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨(R Z4022 u76 76),Z7389,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4080 u102 102),(R Z7479 u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),(R (R Z4798 u76 76) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,(R Z5368 u102 102),Z1822,Z1822⟩,⟨(R u117 Z2855 117),Z5841,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R Z296 u102 102),Z4308,(R (R Z7810 u52 52) u116 116),(R Z296 u102 102)⟩,⟨Z1108,Z4925,Z1108,Z1108⟩,⟨Z2073,Z5475,Z2073,Z2073⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z6845 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u106 Z484 106),Z4446,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1296,Z5021,Z1296,Z1296⟩,⟨Z2334,(R Z5570 u93 93),Z2334,Z2334⟩,⟨Z3531,(R (R Z7020 u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z705,(R Z4646 u127 127),Z705,Z705⟩,⟨(R u31 Z1614 31),Z5255,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5675,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3832,(R Z7234 u108 108),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4192,(R (R (R Z7529 u28 28) u52 52) u116 116),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R (R Z4820 u76 76) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1867 u116 116),Z5400,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2925 u116 116),(R (R Z6729 u52 52) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4348,Z7847,(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z4945,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5497,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3326,(R Z6880 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z545,Z4482,Z545,Z545⟩,⟨Z1341,(R Z5046 u127 127),Z1341,Z1341⟩,⟨Z2404,Z5592,Z2404,Z2404⟩,⟨Z3595,Z7050,Z3595,Z3595⟩⟩,⟨⟨(R Z754 u95 95),Z4686,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u1 Z1663 1),Z5296,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z5706 u127 127),Z2613,Z2613⟩,⟨Z3882,(R (R (R Z7288 u52 52) u108 108) u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4247,(R (R Z7641 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1002 84),(R Z4842 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1947 u54 54),(R Z5424 u93 93),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2963 121),Z6757,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4380 u93 93) u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1198,(R Z4967 u93 93),Z1198,Z1198⟩,⟨Z2198,(R (R Z5520 u93 93) u127 127),Z2198,Z2198⟩,⟨Z3385,(R Z6922 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z620,(R Z4528 u102 102),Z620,Z620⟩,⟨Z1424,Z5209,Z1424,Z1424⟩,⟨(R Z2450 u127 127),Z5622,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3654,Z7107,Z3654,Z3654⟩⟩,⟨⟨Z799,(R Z4735 u76 76),Z799,Z799⟩,⟨Z1724,(R Z5326 u127 127),Z1724,Z1724⟩,⟨(R Z2663 u116 116),(R Z5738 u102 102),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R (R Z3995 u76 76) u93 93),Z7338,(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4272 u102 102),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z4875 u76 76) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2018 71),Z5446,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3060 121),Z6807,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4418 u93 93) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1227 84),Z4986,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2241,(R (R Z5540 u93 93) u102 102),Z2241,Z2241⟩,⟨Z3470,(R Z6961 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u46 Z670 46),Z4598,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1547 u93 93),(R Z5230 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2490,Z5645,Z2490,Z2490⟩,⟨Z3778,(R (R (R Z7168 u52 52) u108 108) u116 116),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4773 u76 76) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1792,Z5346,Z1792,Z1792⟩,⟨(R (R u117 Z2771 117) u125 125),Z5802,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨(R Z4028 u76 76),Z7396,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30978 ok30978)
