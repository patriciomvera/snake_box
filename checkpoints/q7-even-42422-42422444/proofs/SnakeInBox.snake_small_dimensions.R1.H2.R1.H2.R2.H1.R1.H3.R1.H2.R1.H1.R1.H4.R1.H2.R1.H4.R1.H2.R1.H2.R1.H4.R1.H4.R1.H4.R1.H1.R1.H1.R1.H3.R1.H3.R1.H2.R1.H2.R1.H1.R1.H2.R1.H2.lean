import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s38633 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 891820484265033796) (lf 57349)) (node (lf 87046201075363972919787536) (lf 126452293746699) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 1080990361923141686) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 8191210127429340741640) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490004101) (lf 3408249) (lf 13490004101) (lf 13490004101)) (node (lf 15503515811) (lf 8265123213309972791320) (lf 15503515811) (lf 15503515811)) (node (lf 99739700883462732043010058) (lf 109959619199048) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291535) (lf 101164465717260) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1204243) (lf 1026919677798285323) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 8265123224305089069100) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1035947767908483158) (lf 1728595) (lf 1728595)) (node (lf 140754200477880) (lf 7305766419586253045782) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 101715094462613) (lf 123151745384459) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288703129) (lf 981883683269722164) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232909938767) (lf 1080990362862747750) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162395) (lf 8781442903887011250214) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335429) (lf 3227987) (lf 8781650092559614853200) (lf 1335429)) (node (lf 1335331) (lf 9150359763266782461976) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 9150485886046581620800) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720617126) (lf 1071931485487562760) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11611021453) (lf 123154362793995) (lf 11611021453) (lf 11611021453)) (node (lf 101166211170440) (lf 8855473066865280729112) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436448781) (lf 8855464086054305038408) (lf 5436448781) (lf 5436448781)) (node (lf 1080995317913600174) (lf 6272631656766815633428) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1220629) (lf 123154362794038) (lf 1220629) (lf 1220629)) (node (lf 62125695672337) (lf 1080958477025542188) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106587207) (lf 1117019159478976598) (lf 48934106587207) (lf 48934106587207)) (node (lf 1157561459784024256) (lf 7674566195271317061658) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10404368998033136959498) (lf 126450683002891) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 104465551409306) (lf 8855491096656953032756) (lf 104465551409306) (lf 104465551409306)) (node (lf 1843297) (lf 666607517547266056) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 8781587019075087368230) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 1080947480969265176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 8412697187890150195264) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098570) (lf 8781316788803793485836) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433745) (lf 1080947482513244184) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 94563100704812) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 126450683002956) (lf 14966989007) (lf 14966989007)) (node (lf 1153054011731837104) (lf 7010456384819777716246) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12147925125) (lf 981890280943468608) (lf 12147925125) (lf 12147925125)) (node (lf 132503030833297) (lf 8855301945472603127860) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882073) (lf 9150612001129799385178) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211529) (lf 855785095008075808) (lf 3211529) (lf 3211529))) (node (node (lf 10335977612) (lf 1117012563415990362) (lf 10335977612) (lf 10335977612)) (node (lf 175926223028256) (lf 1080973869248479286) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564843680) (lf 828750301493461000) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260721) (lf 891817192172601406) (lf 3260721) (lf 3260721)))) (node (node (node (lf 73735) (lf 3506539) (lf 73735) (lf 73735)) (node (lf 12148056197) (lf 9150485864056349065240) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852041) (lf 109956934762568) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726061) (lf 7453205258689818394636) (lf 15906726061) (lf 15906726061))) (node (node (lf 5435957257) (lf 1080958476085461003) (lf 5435957257) (lf 5435957257)) (node (lf 130303739076749) (lf 8855337969871575646252) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901283135817486237712) (lf 123153758814284) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523817079) (lf 7010510428015306260502) (lf 8523817079) (lf 8523817079))) (node (node (lf 86871553228934) (lf 109956934729739) (lf 86871553228934) (lf 86871553228934)) (node (lf 169328347856916) (lf 1053941275965358132) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245066907) (lf 1035951068054077536) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 999887084515426336) (lf 3326223) (lf 3326223))) (node (node (lf 14966595743) (lf 1035953267681312868) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 1026940568519524406) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 6494019600652427411464) (lf 15772442787) (lf 15772442787)) (node (lf 3309887) (lf 1071967774337515594) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548869) (lf 3195211) (lf 7674755370644922777670) (lf 548869)) (node (lf 15100813471) (lf 1117024657037197323) (lf 15100813471) (lf 15100813471)) (node (lf 11953940559313576148996) (lf 1117021358502264886) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029808136231) (lf 7674728314962298044424) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7379382255801213173892) (lf 3539321) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416508069) (lf 8855419023669752184856) (lf 12416508069) (lf 12416508069)) (node (lf 129207314800843) (lf 8634058121173113978952) (lf 129207314800843) (lf 129207314800843)) (node (lf 110621361578709332567638062) (lf 891789697939456012) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1812127763) (lf 1080962875676033076) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 9150566939844758159404) (lf 16040468655) (lf 16040468655)) (node (lf 12470404365078690807826) (lf 119855223881814) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105581) (lf 8191210135125922136086) (lf 2105581) (lf 2105581))) (node (node (lf 88520954912905) (lf 126450682920971) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614280857) (lf 8855446060660679245876) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825364418639) (lf 1117024657439916144) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293467) (lf 909828290939273254) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 6644080675) (lf 810731500911099928) (lf 6644080675) (lf 6644080675)) (node (lf 98531217821735768159698950) (lf 1008911876090331200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913040457) (lf 6051198665889813790732) (lf 6913040457) (lf 6913040457))) (node (node (lf 253969) (lf 900803497418096664) (lf 253969) (lf 253969)) (node (lf 10994466657705893576714) (lf 9150638986443679940632) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 8855473093253559795784) (lf 5436465227) (lf 5436465227)) (node (lf 7584211025) (lf 6494019607249497178132) (lf 7584211025) (lf 7584211025))) (node (node (lf 10268876947) (lf 126452897726518) (lf 10268876947) (lf 10268876947)) (node (lf 11216124835161333661712) (lf 1026919677798301748) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 48934106488855) (lf 1117024657037197398) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 101165405241370) (lf 3227907) (lf 3227907))) (node (node (lf 14698111123) (lf 136347495612427) (lf 14698111123) (lf 14698111123)) (node (lf 69823350956087) (lf 1080962875072053300) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018337) (lf 6493929528659879837704) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 7305703380186586021930) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275589) (lf 8043645190834743672856) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436416071) (lf 8412724209487914467392) (lf 5436416071) (lf 5436416071)) (node (lf 131407546245323) (lf 6493929530858903093260) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695879) (lf 94561624227851) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 1035922479140749356) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1008926169741606988) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 7010483406417541988374) (lf 974899) (lf 974899))) (node (node (lf 47832447000599) (lf 1026926277217255488) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607889) (lf 8265042163909842763828) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426767385) (lf 1035947769519194202) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 999900283084193824) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 1026943869403299936) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 123151745384502) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181475939) (lf 8191075019440519381000) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 1071961177267748926) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122439) (lf 3285391) (lf 1122439) (lf 1122439)) (node (lf 125905692565637) (lf 1008889885857775640) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 1035937872303718472) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080994218402152620) (lf 7453223273088327909388) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 82209907429036952849055752) (lf 98965106638900) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1062944631225090188) (lf 981879282807177260) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178595529) (lf 1117018059967332428) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523800679) (lf 6494019608349008805910) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945346069) (lf 1026930672914726923) (lf 48929945346069) (lf 48929945346069)) (node (lf 101167217918100) (lf 1008905279020646452) (lf 101167217918100) (lf 101167217918100)) (node (lf 122060489179290) (lf 9150666047623862812768) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227925) (lf 765702102512386084) (lf 3227925) (lf 3227925))) (node (node (lf 12819095703) (lf 1080989263955099748) (lf 12819095703) (lf 12819095703)) (node (lf 6644359235) (lf 1117012562409111606) (lf 6644359235) (lf 6644359235)) (node (lf 6778560549) (lf 7305703361494888349704) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 122058139484248) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286731) (lf 3490125) (lf 8191291226307494019142) (lf 286731)) (node (lf 15100813465) (lf 136347898544139) (lf 15100813465) (lf 15100813465)) (node (lf 15369543875) (lf 136347898544182) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941383) (lf 7674737322161552801800) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 614411) (lf 3359103) (lf 614411) (lf 614411)) (node (lf 12416508041) (lf 8855446045267516456984) (lf 12416508041) (lf 12416508041)) (node (lf 128657491869899) (lf 8412724213885960978504) (lf 128657491869899) (lf 128657491869899)) (node (lf 132507192090799) (lf 8781559983183671934988) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013707411) (lf 98964502642699) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 1008900882987483180) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 1117015860944044118) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640382) (lf 8191246163922941165590) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6789122479188201341064) (lf 136347495530507) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622809) (lf 8634103146174271488052) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195727) (lf 6493884492663606050824) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 1071957877524906022) (lf 3244321) (lf 3244321)))) (node (node (node (lf 873787397950718084) (lf 3342681) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11208532131) (lf 8855247886883911794712) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 1116998268757835840) (lf 127007486173379) (lf 127007486173379)) (node (lf 8121098341) (lf 828743704692031500) (lf 8121098341) (lf 8121098341))) (node (node (lf 385035) (lf 981868287690473479) (lf 385035) (lf 385035)) (node (lf 129204361732267) (lf 7379508371979579588652) (lf 129204361732267) (lf 129204361732267)) (node (lf 5302214727) (lf 9150639012831959007304) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792661942320) (lf 101165002588180) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12147925139) (lf 136348502523958) (lf 12147925139) (lf 12147925139)) (node (lf 12953460911) (lf 1116991671687888948) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151174) (lf 8486511200076538052698) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 738678305724858400) (lf 3318163) (lf 3318163))) (node (node (lf 14698111123) (lf 1008926169741606923) (lf 14698111123) (lf 14698111123)) (node (lf 11732417495893667069982) (lf 1035933474257109046) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332287299617) (lf 675614716802023432) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375405) (lf 7453367404769078444074) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3539301) (lf 10000375941) (lf 10000375941)) (node (lf 12148056227) (lf 9150449835259330035736) (lf 12148056227) (lf 12148056227)) (node (lf 4899528713) (lf 8634103152771341254720) (lf 4899528713) (lf 4899528713)) (node (lf 129207851638955) (lf 675616915825278988) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 927837191354318982) (lf 94567060308012) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1351104630041640972) (lf 864785692227010604) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1712209) (lf 1080983764853276748) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 720658409657204758) (lf 2023651) (lf 2023651))) (node (node (lf 84023517438318590189256710) (lf 1080969472745799744) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691405347) (lf 8855337974269622157364) (lf 3691405347) (lf 3691405347)) (node (lf 1794139) (lf 1080983765792981082) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 7674701306558673305632) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 1053965467167572064) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744801) (lf 136347495530550) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504023779) (lf 7305649318299359805448) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 999906881764573252) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 56628540137507) (lf 1116976278525280280) (lf 56628540137507) (lf 56628540137507)) (node (lf 936859236700815496) (lf 109959619117128) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826572574823) (lf 7305676342096147333132) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14026940557) (lf 900818886352863243) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 1053936877918847020) (lf 3288719399) (lf 3288719399)) (node (lf 132505178546321) (lf 126452293746764) (lf 132505178546321) (lf 132505178546321)) (node (lf 7986798647) (lf 855785094336987158) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619751945) (lf 1080973870792310856) (lf 18143619751945) (lf 18143619751945)) (node (lf 30239992635415) (lf 1116991671688151092) (lf 30239992635415) (lf 30239992635415)) (node (lf 745549) (lf 8855473108646722584676) (lf 745549) (lf 745549)) (node (lf 3211543) (lf 891813892295540772) (lf 3211543) (lf 3211543))) (node (node (lf 35736342749209) (lf 125353386295396) (lf 35736342749209) (lf 35736342749209)) (node (lf 14161584323) (lf 1080987063388209206) (lf 14161584323) (lf 14161584323)) (node (lf 129757741859012) (lf 891813890416492552) (lf 129757741859012) (lf 129757741859012)) (node (lf 3547567) (lf 8191246185913173721150) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3260753) (lf 8781650087062056714310) (lf 548899)) (node (lf 123705863905425) (lf 8264916047727113371672) (lf 123705863905425) (lf 123705863905425)) (node (lf 15369543813) (lf 8265042170506912530496) (lf 15369543813) (lf 15369543813)) (node (lf 1108016365720846534) (lf 7674755336560062316552) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589961) (lf 8634103130781108699160) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921869) (lf 9150593976835685220424) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994799) (lf 7305586274501646270484) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14161207443) (lf 5100716043) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622125) (lf 1035922480751755308) (lf 35737416622125) (lf 35737416622125)) (node (lf 1720468) (lf 1080989262411497558) (lf 1720468) (lf 1720468)) (node (lf 17249018049) (lf 8781587010278994346006) (lf 17249018049) (lf 17249018049))) (node (node (lf 828750302635278472) (lf 123154362794070) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12752142506) (lf 8634112153373526245428) (lf 12752142506) (lf 12752142506)) (node (lf 123160269373598) (lf 5903624711100845686792) (lf 123160269373598) (lf 123160269373598)) (node (lf 3227941) (lf 8781505954281794551846) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 2483101701) (lf 2483101701)) (node (lf 12013854883) (lf 981868287690719256) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177416278150) (lf 1035933474257289280) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1621357445350457416) (lf 7453151215494289850380) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 647215) (lf 1026904284635267083) (lf 647215) (lf 647215)) (node (lf 129204361715875) (lf 8412526040109193527340) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449731143) (lf 1117002667207360584) (lf 7449731143) (lf 7449731143)) (node (lf 132507191877809) (lf 7674755343157132083220) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268876933) (lf 900825487650652224) (lf 10268876933) (lf 10268876933)) (node (lf 11879686289) (lf 8265006135112823734324) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 1008926171754922074) (lf 66526963769431) (lf 66526963769431)) (node (lf 3514795) (lf 7453250305681208459296) (lf 3514795) (lf 3514795))) (node (node (lf 10805747853) (lf 1053962168632688730) (lf 10805747853) (lf 10805747853)) (node (lf 105565935485086) (lf 1008916274136809526) (lf 105565935485086) (lf 105565935485086)) (node (lf 141302345375905) (lf 7305604282303086018568) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522861) (lf 855780692129726512) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221666949) (lf 3359083) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436579) (lf 8412616101106624823320) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286981) (lf 9150620994035402981440) (lf 5973286981) (lf 5973286981)) (node (lf 1062978719843958954) (lf 7453178237092054122508) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3288473613) (lf 1008900880973791243) (lf 3288473613) (lf 3288473613)) (node (lf 95119232770189) (lf 8043681230626878980140) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 1035951066443415628) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859763) (lf 6493992586751244533782) (lf 1859763) (lf 1859763))) (node (node (lf 711652314142883974) (lf 109956263641095) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1466531) (lf 981883680853688372) (lf 1466531) (lf 1466531)) (node (lf 6107521051) (lf 8855464099248444571744) (lf 6107521051) (lf 6107521051)) (node (lf 3211535) (lf 8191246169420499304480) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 1117015861950873696) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620231119024) (lf 126450683002934) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15772475619) (lf 7305658325498614562824) (lf 15772475619) (lf 15772475619)) (node (lf 3522871) (lf 999907981276201030) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205138888510980100) (lf 3424627) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 1035911484024733720) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114362699776136) (lf 1035937872303800392) (lf 114362699776136) (lf 114362699776136)) (node (lf 69826438324327) (lf 7305703363693911605260) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879587985) (lf 981883683873701940) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 981879282807259180) (lf 4228243499) (lf 4228243499)) (node (lf 1080978823360086160) (lf 131949851967564) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2039929) (lf 936849887629803542) (lf 2039929) (lf 2039929))) (node (node (lf 10330573015638421454868) (lf 5771984907) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11437512784544503578646) (lf 8486484157588052852788) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701915) (lf 1080989263351119972) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 8191264186018032074788) (lf 3326231) (lf 3326231))) (node (node (lf 10625612834976808763408) (lf 1080990361923141643) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15235342531) (lf 1053967664244621366) (lf 15235342531) (lf 15235342531)) (node (lf 129757741613220) (lf 999900281473581064) (lf 129757741613220) (lf 129757741613220)) (node (lf 3342661) (lf 8781587032269226901566) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 7674755369545411149892) (lf 90117)) (node (lf 10625756967207516176400) (lf 1117021359509012586) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 55530505183301) (lf 1117019159478976566) (lf 55530505183301) (lf 55530505183301)) (node (lf 6912794663) (lf 8781505937789120135176) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268844169) (lf 3424633) (lf 10268844169) (lf 10268844169)) (node (lf 15503581351) (lf 8412697165899917639704) (lf 15503581351) (lf 15503581351)) (node (lf 99740291179273090748661770) (lf 8265123239698251857992) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291503) (lf 7453340366678639755276) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1543675923) (lf 1035926879402246196) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 8412697176895033917484) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1053962166686400598) (lf 6107619411) (lf 6107619411)) (node (lf 140754200477880) (lf 7453340372176197894166) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 88520954929289) (lf 125351037075463) (lf 88520954929289) (lf 88520954929289)) (node (lf 136902151184565) (lf 8412724202890844700724) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825364451415) (lf 1117019159881777254) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195163) (lf 855785095410728998) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597573) (lf 3342675) (lf 1071978764487606360) (lf 1597573)) (node (lf 2617548835) (lf 810731499434704920) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 900825487046672448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 5534689831825006821388) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11610988677) (lf 83571943850008) (lf 11610988677) (lf 11610988677)) (node (lf 101166882275464) (lf 9150620972045170425880) (lf 101166882275464) (lf 101166882275464)) (node (lf 5167947789) (lf 9150611991234194735176) (lf 5167947789) (lf 5167947789)) (node (lf 1080995317645164718) (lf 6493992585651732906004) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 29138736029715) (lf 123151745204235) (lf 29138736029715) (lf 29138736029715)) (node (lf 11215908654132681342992) (lf 900818886352879668) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106587159) (lf 126452293746774) (lf 48934106587159) (lf 48934106587159)) (node (lf 3162371) (lf 828753601236353050) (lf 3162371) (lf 3162371))) (node (node (lf 1302683) (lf 131950455947350) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 9150639001836842729524) (lf 1564735) (lf 1564735)) (node (lf 6510338137) (lf 5903633718300100444168) (lf 6510338137) (lf 6510338137)) (node (lf 3260711) (lf 999890383050309670) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3342687) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 1116976278525100056) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 8486484164185122619456) (lf 4899528773) (lf 4899528773)) (node (lf 1630363545429098538) (lf 5903633720499123699724) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695889) (lf 1116976279532273688) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 981879282806997036) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 131948912230476) (lf 16040730831) (lf 16040730831)) (node (lf 1085498367919390896) (lf 6051252714582900473878) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1237015) (lf 981890277923356683) (lf 1237015) (lf 1237015)) (node (lf 12953460881) (lf 900818886621462580) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769417) (lf 1026940570264436826) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 909828290536620064) (lf 3227913) (lf 3227913))) (node (node (lf 10738630796) (lf 1117012562409111563) (lf 10738630796) (lf 10738630796)) (node (lf 1441187619047604256) (lf 1117002666804314166) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140752589553824) (lf 7010483398720960593928) (lf 140752589553824) (lf 140752589553824)) (node (lf 3309873) (lf 909831590682116158) (lf 3309873) (lf 3309873)))) (node (node (node (lf 188423) (lf 3539307) (lf 188423) (lf 188423)) (node (lf 15369412773) (lf 900803496814116888) (lf 15369412773) (lf 15369412773)) (node (lf 5436416009) (lf 981894675969966152) (lf 5436416009) (lf 5436416009)) (node (lf 16175177957) (lf 7674566187574735667212) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288604689) (lf 1116987274648551468) (lf 3288604689) (lf 3288604689)) (node (lf 792728653582860428) (lf 9150485875051465343020) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461298454544) (lf 1035953265466703948) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147495) (lf 7305658333195195957270) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 981894675969933323) (lf 1253401) (lf 1253401)) (node (lf 1387137825643986964) (lf 1080962874132234292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 8855491120846208843872) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490065) (lf 1071944679627096096) (lf 3490065) (lf 3490065))) (node (node (lf 10671579287) (lf 1035953265466703883) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 1035947767908483126) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 7305676339897124077576) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 114361558040656) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3293515) (lf 909835982286176326) (lf 155655)) (node (lf 123705863954585) (lf 131950456062064) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953940561512800755716) (lf 128651317035062) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407143526599) (lf 882780299661443080) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 106507) (lf 3187075) (lf 106507) (lf 106507)) (node (lf 11208532105) (lf 9150566928849641881624) (lf 11208532105) (lf 11208532105)) (node (lf 129207314768067) (lf 8855419050058031251528) (lf 129207314768067) (lf 129207314768067)) (node (lf 110621361578709332299202606) (lf 7674755338759085572108) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5570224147) (lf 1080962874132037643) (lf 5570224147) (lf 5570224147)) (node (lf 11745452199) (lf 981879285223211052) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 1026943867054456918) (lf 1794259) (lf 1794259)) (node (lf 2097388) (lf 8781505945485701529622) (lf 2097388) (lf 2097388))) (node (node (lf 101715631349909) (lf 128649974611979) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526425) (lf 9150593965840568942644) (lf 12953526425) (lf 12953526425)) (node (lf 69825364418591) (lf 5460866824533992112136) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326235) (lf 936849888703545382) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335443) (lf 3178841) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 8264952076524132401176) (lf 2886000675) (lf 2886000675)) (node (lf 113812943986883) (lf 1026926274868248640) (lf 113812943986883) (lf 113812943986883)) (node (lf 8121098343) (lf 6124985642184786214924) (lf 8121098343) (lf 8121098343))) (node (node (lf 385041) (lf 900803493189845003) (lf 385041) (lf 385041)) (node (lf 90068884478223274941366282) (lf 9150666008041444212760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 9150620998433449492552) (lf 5436465223) (lf 5436465223)) (node (lf 7584210993) (lf 7453250299084138692628) (lf 7584210993) (lf 7584210993))) (node (node (lf 10268876947) (lf 126450682740747) (lf 10268876947) (lf 10268876947)) (node (lf 11879702701) (lf 1035926877187260468) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470487) (lf 131949851967574) (lf 52232641470487) (lf 52232641470487)) (node (lf 3252619) (lf 7674728324857902694426) (lf 3252619) (lf 3252619))) (node (node (lf 1794203) (lf 9060728918) (lf 1794203) (lf 1794203)) (node (lf 69823350956063) (lf 1116991672091082804) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332689952801) (lf 828744803935240200) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 792726998811541546) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3391845) (lf 10000343173) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 8412580072309605793816) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 8486511185782886891584) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307900137643) (lf 7010438364923710062604) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433759) (lf 864785690750451723) (lf 1433759) (lf 1433759)) (node (lf 11068262641749675245580) (lf 1080958476085542956) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972615) (lf 1026940568519524428) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 7305631311597431685142) (lf 811059) (lf 811059))) (node (node (lf 47832446984211) (lf 1026926274868150283) (lf 47832446984211) (lf 47832446984211)) (node (lf 8855301943827497320592) (lf 8412616116499787612212) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12691792317210438467608) (lf 8855491117547673960538) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178765) (lf 1071957877122252832) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 1026943867054456843) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744825) (lf 125351037075510) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181492323) (lf 8781370829800298774536) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 891820490707484740) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1237127) (lf 3309935) (lf 1237127) (lf 1237127)) (node (lf 125906229436549) (lf 1026904284635693080) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614601) (lf 1053952271081635912) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 738667310608580620) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 98959670804491) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693858444) (lf 1008900880974053420) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353743) (lf 125352782102604) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523800663) (lf 828755799991205910) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143619768329) (lf 1035937874518523976) (lf 18143619768329) (lf 18143619768329)) (node (lf 99517749035156) (lf 1026919677798563892) (lf 99517749035156) (lf 99517749035156)) (node (lf 120410617757850) (lf 1080987064327864416) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277077) (lf 7305703376888051138596) (lf 3277077) (lf 3277077))) (node (node (lf 14966579351) (lf 1080989262411497483) (lf 14966579351) (lf 14966579351)) (node (lf 5570650179) (lf 119855223881782) (lf 5570650179) (lf 5570650179)) (node (lf 1603336999258325028) (lf 7674638242969750470664) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473729) (lf 130854232637528) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548875) (lf 3178833) (lf 8781587036667273412678) (lf 548875)) (node (lf 12953329809) (lf 7379472332187444281368) (lf 12953329809) (lf 12953329809)) (node (lf 15369576645) (lf 900825483691229248) (lf 15369576645) (lf 15369576645)) (node (lf 135805726941351) (lf 891787498916200456) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 12416589989) (lf 9150593950447406153752) (lf 12416589989) (lf 12416589989)) (node (lf 128657491845314) (lf 8486511190180933402696) (lf 128657491845314) (lf 128657491845314)) (node (lf 132507192058063) (lf 1071933684510818316) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161191059) (lf 105557411676171) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 8855464070661142249516) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 123153758814294) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563509310) (lf 8781541974282720559126) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 720660063086346376) (lf 9060728908) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1116998273120764056) (lf 8855464075059188760628) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 123710025195679) (lf 7305541231908302716936) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 7305766428382346068006) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 9150395792063801491480) (lf 11476967587) (lf 11476967587)) (node (lf 927851487757353094) (lf 981890277923536960) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7584129097) (lf 7010429357724455305228) (lf 7584129097) (lf 7584129097))) (node (node (lf 647179) (lf 981868290710913048) (lf 647179) (lf 647179)) (node (lf 11611234467) (lf 810742496027377708) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 1053952272424058952) (lf 6375989323) (lf 6375989323)) (node (lf 132507192107217) (lf 855765298966937620) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268876933) (lf 136347495350283) (lf 10268876933) (lf 10268876933)) (node (lf 16174686383) (lf 98964502659124) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151126) (lf 8634085152666482901082) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326211) (lf 828753601639006240) (lf 3326211) (lf 3326211))) (node (node (lf 10805797013) (lf 1026940568519524363) (lf 10805797013) (lf 10805797013)) (node (lf 11732696719070564040734) (lf 109956263641142) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 141302345490641) (lf 8191029983444245594120) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391789) (lf 909820589123387434) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 11074117765) (lf 11074117765)) (node (lf 15369281699) (lf 900803493458673688) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852101) (lf 8855464081656258527296) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071986469458690250) (lf 8781325796003048243212) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187857) (lf 94563100622859) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 8265006130714777223212) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 1117012562409111628) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023635) (lf 8191075027137100775446) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279848181766) (lf 1116998269764829248) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482931) (lf 9150485879449511854132) (lf 1482931) (lf 1482931)) (node (lf 6376087635) (lf 1117012562812010586) (lf 6376087635) (lf 6376087635)) (node (lf 3293453) (lf 855771896036704288) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 1053965465221333003) (lf 6375596059) (lf 6375596059)) (node (lf 106115288670369) (lf 119852807929910) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772459235) (lf 738665111585325064) (lf 15772459235) (lf 15772459235)) (node (lf 3408183) (lf 1071964475802632260) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40133852209157) (lf 3482023) (lf 40133852209157) (lf 40133852209157)) (node (lf 56628540203047) (lf 981868287690981400) (lf 56628540203047) (lf 56628540203047)) (node (lf 936859236700815496) (lf 981894675970048072) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856897071) (lf 7453250294686092181516) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10805715081) (lf 98961147199499) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 1080958476085723180) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 1080992560946430028) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986667575) (lf 882806692101259286) (lf 7986667575) (lf 7986667575))) (node (node (lf 48930482233365) (lf 1117002667811340360) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638307581975) (lf 98964502921268) (lf 34638307581975) (lf 34638307581975)) (node (lf 794701) (lf 9150621013826612281444) (lf 794701) (lf 794701)) (node (lf 3227927) (lf 936849888569327652) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293663) (lf 125352782102539) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235326147) (lf 1117015860944044086) (lf 15235326147) (lf 15235326147)) (node (lf 129757741858980) (lf 909828288926007304) (lf 129757741858980) (lf 129757741858980)) (node (lf 3195205) (lf 8781541996272953114686) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 8191291228506517274698) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 8412490000317058220056) (lf 123708011454617) (lf 123708011454617)) (node (lf 1026930679425286276) (lf 8412616123096857378880) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365720846502) (lf 936823495189987336) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9887797121270329483274) (lf 3506559) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 828759099600830600) (lf 8855464059666025971736) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 42336231399437) (lf 1008916276150272072) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317913796814) (lf 675621313871790100) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013756563) (lf 9060401206) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446959) (lf 8855491092258906521644) (lf 62126769446959) (lf 62126769446959)) (node (lf 14094467220) (lf 125352782102614) (lf 14094467220) (lf 14094467220)) (node (lf 17248952545) (lf 999881586957287446) (lf 17248952545) (lf 17248952545))) (node (node (lf 828750302635262088) (lf 125351037157387) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12752142490) (lf 8855473082258443518004) (lf 12752142490) (lf 12752142490)) (node (lf 1008928926708908190) (lf 828743704423596040) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309861) (lf 7674737338654227218470) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3211615) (lf 4630585349) (lf 4630585349)) (node (lf 15235080355) (lf 1008889885857595416) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 1080969471202082880) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1621361844068073544) (lf 7674512144379207122956) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 81605370723245044590002182) (lf 1035911486239457304) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15772016811) (lf 8633886968994110799916) (lf 15772016811) (lf 15772016811)) (node (lf 7449862223) (lf 119852807929932) (lf 7449862223) (lf 7449862223)) (node (lf 132507057660081) (lf 999880487445659668) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12147957909) (lf 105562176585792) (lf 12147957909) (lf 12147957909)) (node (lf 16174686381) (lf 8412580087702768582708) (lf 16174686381) (lf 16174686381)) (node (lf 53332287348761) (lf 8486529214475047567450) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 7674638256163890004000) (lf 3547567) (lf 3547567))) (node (node (lf 87971266199692) (lf 1080983764853276679) (lf 87971266199692) (lf 87971266199692)) (node (lf 1581121) (lf 1026930672914726966) (lf 1581121) (lf 1581121)) (node (lf 140752589668560) (lf 7674539163777948139528) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178801) (lf 891809489148756016) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3391851) (lf 13221798021) (lf 13221798021)) (node (lf 12148121765) (lf 8486403077401597247512) (lf 12148121765) (lf 12148121765)) (node (lf 48933166948361) (lf 9150639008433912496192) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071985919098699946) (lf 8781343810401557757964) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5435957261) (lf 1026915279751708683) (lf 5435957261) (lf 5435957261)) (node (lf 130303739125901) (lf 8265042159511796252716) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192781) (lf 1053965465221333068) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 7305649325995941199894) (lf 1728691) (lf 1728691))) (node (node (lf 711652314142883974) (lf 109960223096904) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1466515) (lf 1008905279020564532) (lf 1466515) (lf 1466515)) (node (lf 52232909840411) (lf 1026943868799320160) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 909815091565248544) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 1117015860944044043) (lf 10805829787) (lf 10805829787)) (node (lf 1153027620231119008) (lf 136347495612470) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15504007363) (lf 747672310840082440) (lf 15504007363) (lf 15504007363)) (node (lf 3162431) (lf 1071965575314260038) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9740205143286557491204) (lf 3539315) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144912193109417990) (lf 1080947480969527320) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1663051) (lf 1053952271081717832) (lf 1663051) (lf 1663051)) (node (lf 61030076833839) (lf 7453277316283856453644) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14027071633) (lf 981883680853491723) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 1008900880974135340) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670224) (lf 136347898544204) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 206716307161176) (lf 101165136805910) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10330573015638421454856) (lf 119855827861580) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11437512780695877238806) (lf 8634058110177997701172) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701911) (lf 9150639029324633423974) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408153) (lf 828755801064947750) (lf 3408153) (lf 3408153))) (node (node (lf 10625756950164884619280) (lf 1117019160485757030) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161633475) (lf 1080989262411497526) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1071957875511640072) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 999903577189843006) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 936856480538820676) (lf 155653)) (node (lf 10805829785) (lf 1117021358502264843) (lf 10805829785) (lf 10805829785)) (node (lf 11953832472922519257092) (lf 126452293746742) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61029808365607) (lf 7305793433487435923464) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 13490069641) (lf 3449251) (lf 13490069641) (lf 13490069641)) (node (lf 1035923583015338118) (lf 8486484142194890063896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 8412697192288196706376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110621361578709332567834670) (lf 855760900920426508) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1812111379) (lf 1035926877187244043) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 8634058105779951190060) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 1080983764853276758) (lf 5839151171) (lf 5839151171)) (node (lf 16712122552) (lf 7674701301061115166742) (lf 16712122552) (lf 16712122552))) (node (node (lf 101715631349911) (lf 125351037075467) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416622745) (lf 8486511179185817124916) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451407) (lf 9150666053121420951658) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244315) (lf 882806693175001126) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 7084360455804573614104) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 105558888251456) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584145509) (lf 5682263784414951669772) (lf 7584145509) (lf 7584145509))) (node (node (lf 94567664820356) (lf 864774700399067160) (lf 94567664820356) (lf 94567664820356)) (node (lf 101166882259080) (lf 1035911485635477528) (lf 101166882259080) (lf 101166882259080)) (node (lf 12248998395249496195084) (lf 1026930674659786824) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1076488969238724782) (lf 828753600833699860) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10182836929063844724740) (lf 125353386082358) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11216124826914795126800) (lf 981883680853508148) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775721031) (lf 1080992560946430038) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 7453250302382673575962) (lf 3187075) (lf 3187075))) (node (node (lf 14698143899) (lf 131948912230411) (lf 14698143899) (lf 14698143899)) (node (lf 35738356211759) (lf 1053941277307781172) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510338081) (lf 6051207670890045292552) (lf 6510338081) (lf 6510338081)) (node (lf 3309863) (lf 1071947978161979430) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 55528894275619) (lf 7379562404179991855128) (lf 55528894275619) (lf 55528894275619)) (node (lf 40136939708425) (lf 8855419045659984740416) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545428901930) (lf 6051207673089068548108) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302663) (lf 83571944439832) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 1008900880973873196) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 136347495612492) (lf 13893198023) (lf 13893198023)) (node (lf 1153054011731607728) (lf 6493974572352735019030) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 30238247673875) (lf 1008911878707740736) (lf 30238247673875) (lf 30238247673875)) (node (lf 16174817457) (lf 900818887292551220) (lf 16174817457) (lf 16174817457)) (node (lf 53332287234073) (lf 8855473103149164445786) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260681) (lf 936849888300892192) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 119855828156506) (lf 1302559) (lf 1302559)) (node (lf 175926222913568) (lf 109959619084342) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 7305631303900850290696) (lf 1859683) (lf 1859683)) (node (lf 3326257) (lf 936853188446388286) (lf 3326257) (lf 3326257)))) (node (node (node (lf 319495) (lf 3162479) (lf 319495) (lf 319495)) (node (lf 15369281669) (lf 83568655695896) (lf 15369281669) (lf 15369281669)) (node (lf 5973286921) (lf 1008916274136842312) (lf 5973286921) (lf 5973286921)) (node (lf 16175177901) (lf 8781370831999322030092) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436088337) (lf 1116987273641295883) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907620) (lf 900814491930394668) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901350691461164236816) (lf 1053967664244621388) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121147479) (lf 747680007421476886) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619768341) (lf 1008916276754251848) (lf 18143619768341) (lf 18143619768341)) (node (lf 169328347742228) (lf 1116991671688069172) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489244874) (lf 9150639026026098540640) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178773) (lf 828753601907441700) (lf 3178773) (lf 3178773))) (node (node (lf 12819095707) (lf 1053967664244621323) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 1053962166686400566) (lf 5033730115) (lf 5033730115)) (node (lf 6778806309) (lf 7453250292487068925960) (lf 6778806309) (lf 6778806309)) (node (lf 3375425) (lf 999913478834339920) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548871) (lf 3342667) (lf 8191264204709729747014) (lf 548871)) (node (lf 10805780625) (lf 131949851967499) (lf 10805780625) (lf 10805780625)) (node (lf 13490495683) (lf 1117024657037197366) (lf 13490495683) (lf 13490495683)) (node (lf 131407143526567) (lf 8191237149027105013768) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 221195) (lf 3219847) (lf 221195) (lf 221195)) (node (lf 12416589991) (lf 981868290106933272) (lf 12416589991) (lf 12416589991)) (node (lf 119860593516738) (lf 9150566955237920948296) (lf 119860593516738) (lf 119860593516738)) (node (lf 132507192090855) (lf 909804096448970764) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10134659219) (lf 1116991672695062580) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 8855446056262632734764) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 1035951066443415638) (lf 1728707) (lf 1728707)) (node (lf 69826438225983) (lf 882787996242837526) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715094446217) (lf 131948912148491) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711688377) (lf 1008905281033994292) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 6051162634893771505672) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178785) (lf 101166210547750) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3227993) (lf 1597587) (lf 1597587)) (node (lf 3422871587) (lf 8412526029114077249560) (lf 3422871587) (lf 3422871587)) (node (lf 127007083520195) (lf 1035933474257207360) (lf 127007083520195) (lf 127007083520195)) (node (lf 7584145481) (lf 6272559594774731063308) (lf 7584145481) (lf 7584145481))) (node (node (lf 647185) (lf 83571944030232) (lf 647185) (lf 647185)) (node (lf 10994736874783047434250) (lf 1080947481909264408) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6376005711) (lf 1035937873914544200) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 855785094202769428) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12147925139) (lf 131950455947318) (lf 12147925139) (lf 12147925139)) (node (lf 106114751783085) (lf 1053941275965177908) (lf 106114751783085) (lf 106114751783085)) (node (lf 47834326425623) (lf 136347898544214) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 8781559990880253329434) (lf 3260675) (lf 3260675))) (node (node (lf 10671579283) (lf 8456421387) (lf 10671579283) (lf 10671579283)) (node (lf 69823216672815) (lf 981890277923356726) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510288977) (lf 7010438362724686807048) (lf 6510288977) (lf 6510288977)) (node (lf 3244331) (lf 936849888971980842) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3424613) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 8486367048604578218008) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5973286983) (lf 8855446067257749012544) (lf 5973286983) (lf 5973286983)) (node (lf 131407411962059) (lf 7305586270103599759372) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695903) (lf 900814492534374444) (lf 1695903) (lf 1695903)) (node (lf 1351106279510458404) (lf 7379562415175108132908) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714439) (lf 1035947767908483148) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 7453205264187376533526) (lf 679987) (lf 679987))) (node (node (lf 47832447049751) (lf 1035933476472012864) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466419) (lf 8486403092794760036404) (lf 1466419) (lf 1466419)) (node (lf 103972048137830297584074776) (lf 9150639022727563657306) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3195149) (lf 7305766425083811184672) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 1035951068658057312) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 126450682921014) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181459523) (lf 6272631650169745866760) (lf 7181459523) (lf 7181459523)) (node (lf 3473717) (lf 936856486981271620) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1368199) (lf 3342703) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 1035911484024651800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455598217) (lf 1080973869248512072) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856929895) (lf 828753600296828940) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715085) (lf 864790088797028363) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 1026915279751970860) (lf 1433647) (lf 1433647)) (node (lf 132506252353737) (lf 1080990361923141708) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523800631) (lf 7305703369191469744150) (lf 8523800631) (lf 8523800631))) (node (node (lf 48930482233367) (lf 1035937872303685643) (lf 48930482233367) (lf 48930482233367)) (node (lf 101167217803412) (lf 1035926877187522612) (lf 101167217803412) (lf 101167217803412)) (node (lf 999919527894007962) (lf 1117015861346893920) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326229) (lf 792723700276658212) (lf 3326229) (lf 3326229))) (node (node (lf 14966841503) (lf 1117018060974129252) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 1026943867054456886) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 792708307113869320) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506497) (lf 1071978769453793374) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 999907975236354118) (lf 286739)) (node (lf 15100813457) (lf 774702703892070424) (lf 15100813457) (lf 15100813457)) (node (lf 13490495621) (lf 900825484362317888) (lf 13490495621) (lf 13490495621)) (node (lf 131407143297191) (lf 8191246156226359771144) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879620745) (lf 1008889887871205400) (lf 11879620745) (lf 11879620745)) (node (lf 1053962173398212802) (lf 8634085142770878251080) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507192058031) (lf 5903633724897170210836) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10403111059) (lf 109960223064118) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 9150611975841031946284) (lf 16040583343) (lf 16040583343)) (node (lf 14161584277) (lf 1035953265466703958) (lf 14161584277) (lf 14161584277)) (node (lf 17249018097) (lf 936831191771381782) (lf 17249018097) (lf 17249018097))) (node (node (lf 828750302635278484) (lf 8456339467) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12819259563) (lf 9150611980239078457396) (lf 12819259563) (lf 12819259563)) (node (lf 123160269373646) (lf 7453115184498247565320) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326241) (lf 855775194571587622) (lf 3326241) (lf 3326241)))) (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 810731504266543128) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 1008911876090413120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121000009) (lf 7231790286609372577804) (lf 8121000009) (lf 8121000009))) (node (node (lf 385055) (lf 1008889888475185176) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 8043591158634331406380) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 9150666034429723279432) (lf 7449731147) (lf 7449731147)) (node (lf 141303419363537) (lf 891794095985967124) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12147957909) (lf 9060728886) (lf 12147957909) (lf 12147957909)) (node (lf 132504104607919) (lf 7379562419573154644020) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511405016791359471638) (lf 8855446081551400173658) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3449251) (lf 747685504979615776) (lf 3449251) (lf 3449251))) (node (node (lf 10805797005) (lf 1035947770123173978) (lf 10805797005) (lf 10805797005)) (node (lf 12953575599) (lf 109956934729782) (lf 12953575599) (lf 12953575599)) (node (lf 123710025113761) (lf 8781325793804024987656) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440941) (lf 936849889374634032) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499043) (lf 900803494129762328) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416069) (lf 1026926276613275712) (lf 5436416069) (lf 5436416069)) (node (lf 1071986469458690218) (lf 5903651734897633214476) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1140957193) (lf 981879282806915083) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 900814488574951468) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 119855223881804) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023603) (lf 8781370837496880168982) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 1116998268757737483) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 900818889976905780) (lf 12148170915) (lf 12148170915)) (node (lf 6376087627) (lf 8486529217773582450784) (lf 6376087627) (lf 6376087627)) (node (lf 3326221) (lf 8191210140623480274976) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 1080987064931844192) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695665) (lf 123151745466422) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789635) (lf 8191093033839028895752) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 936857586492899398) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9739988966106397196292) (lf 3359091) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 1008889885857857560) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514207752328) (lf 1008916274136924232) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826572574799) (lf 765688908372852748) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879456905) (lf 98965106901044) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 1116987273641558060) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670280) (lf 1117021358502264908) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16712130791) (lf 891813891356016662) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945329673) (lf 109960223506504) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437260579116744491030) (lf 8265123228703135580212) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826911) (lf 1035953267077333092) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 101166076330020) (lf 3277079) (lf 3277079))) (node (node (lf 35736342700049) (lf 1053968763756265483) (lf 35736342700049) (lf 35736342700049)) (node (lf 13624729795) (lf 123153758814262) (lf 13624729795) (lf 13624729795)) (node (lf 125909249589412) (lf 936849886690279432) (lf 125909249589412) (lf 125909249589412)) (node (lf 3227973) (lf 936853182003937342) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 1071967769371279434) (lf 1106053)) (node (lf 123708011454609) (lf 8486276976612030644248) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 8633977051981774651456) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 8191291192222633558024) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9887797121270128132100) (lf 3539327) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101166882275492) (lf 9150611964845915668504) (lf 101166882275492) (lf 101166882275492)) (node (lf 5167996941) (lf 8486529204579442917448) (lf 5167996941) (lf 5167996941)) (node (lf 1080995317913796782) (lf 8191029990041315360788) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161240211) (lf 119855827861558) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605713) (lf 9150638997438796218412) (lf 35737416605713) (lf 35737416605713)) (node (lf 1605780) (lf 1053968763756265558) (lf 1605780) (lf 1605780)) (node (lf 17248952513) (lf 1071939182068957206) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269787) (lf 126450683002887) (lf 1269787) (lf 1269787)) (node (lf 12752076954) (lf 9150620987438333214772) (lf 12752076954) (lf 12752076954)) (node (lf 123160269275294) (lf 7010429355525432049672) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162407) (lf 891803991590617126) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3244383) (lf 1409392645) (lf 1409392645)) (node (lf 12013887651) (lf 1026904284635512856) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 1116998268757917760) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 666609716570521612) (lf 1925227) (lf 1925227))) (node (node (lf 1187975) (lf 1035911484024225803) (lf 1187975) (lf 1187975)) (node (lf 15771984035) (lf 9150395803058917769260) (lf 15771984035) (lf 15771984035)) (node (lf 14027448523) (lf 123151745466444) (lf 14027448523) (lf 14027448523)) (node (lf 141303419117745) (lf 5903651740395191353366) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1220741) (lf 105558217064459) (lf 1220741) (lf 1220741)) (node (lf 106114751766673) (lf 8486367063997741006900) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882121) (lf 8634103167064992415834) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 792721501253402656) (lf 3383707) (lf 3383707))) (node (node (lf 10738679956) (lf 1080983766396960858) (lf 10738679956) (lf 10738679956)) (node (lf 35738356162593) (lf 1035937872303685686) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709957996704) (lf 6051252706886319079432) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211569) (lf 936845485422542896) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7231862348606289805445) (lf 3441003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185285) (lf 8633977029991542095896) (lf 11611185285) (lf 11611185285)) (node (lf 4899512329) (lf 9150666030031676768320) (lf 4899512329) (lf 4899512329)) (node (lf 16175177963) (lf 7010483400919983849484) (lf 16175177963) (lf 16175177963))) (node (node (lf 2214731785) (lf 1035922479140667403) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 8486403088396713525292) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 1080987063388209228) (lf 62128917192777) (lf 62128917192777)) (node (lf 135255098540210) (lf 738672808166719510) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 83573018345606) (lf 109956934729735) (lf 83573018345606) (lf 83573018345606)) (node (lf 1482805) (lf 1026919677798481972) (lf 1482805) (lf 1482805)) (node (lf 12765570287405265141786) (lf 8855473106447699329120) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260687) (lf 8781559994178788212768) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 123154363039840) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620231053472) (lf 8456421430) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15504007331) (lf 8191102041038283653128) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 936859785516154954) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9740205143287027277830) (lf 3252619) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 88859811120685952352403462) (lf 1116976278525362200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50033081294923) (lf 1080973869248593992) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438324303) (lf 792710506137124876) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14027202705) (lf 1008905281637974068) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 1035922479141011500) (lf 4228243495) (lf 4228243495)) (node (lf 8855446076609906933904) (lf 1008926169741606998) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303956299961) (lf 999900282413105174) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88520954929301) (lf 119852807847947) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512784544503480342) (lf 8855419039062914973748) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332690001951) (lf 1053968765098475622) (lf 53332690001951) (lf 53332690001951)) (node (lf 3490073) (lf 828759099599880230) (lf 3490073) (lf 3490073))) (node (node (lf 10625756967207516225560) (lf 1117019159478976523) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 15235375299) (lf 125352782102582) (lf 15235375299) (lf 15235375299)) (node (lf 6913024039) (lf 7305766411889671651336) (lf 6913024039) (lf 6913024039)) (node (lf 3211591) (lf 1071961172301512766) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 8191291225207982391364) (lf 286725)) (node (lf 12953329823) (lf 1117024658043895920) (lf 12953329823) (lf 12953329823)) (node (lf 97926681079912863791333380) (lf 1080992560946430006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 56631493189671) (lf 7453367386077380771848) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 13490135177) (lf 3506553) (lf 13490135177) (lf 13490135177)) (node (lf 11879637157) (lf 8634058094784834912280) (lf 11879637157) (lf 11879637157)) (node (lf 120410416439491) (lf 8486484168583169130568) (lf 120410416439491) (lf 120410416439491)) (node (lf 110620845065368920025317422) (lf 7453376395475658784780) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570207763) (lf 1053941275965161483) (lf 5570207763) (lf 5570207763)) (node (lf 12819243183) (lf 8855419034664868462636) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 1117012562409111638) (lf 5839151123) (lf 5839151123)) (node (lf 17181909176) (lf 855766398478565398) (lf 17181909176) (lf 17181909176))) (node (node (lf 101715094462601) (lf 126452897726540) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622837) (lf 8634085131775761973300) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451359) (lf 1117021358905032810) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277083) (lf 891813892429758502) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 3422855203) (lf 7379508360984463310872) (lf 3422855203) (lf 3422855203)) (node (lf 98531217821735768226848774) (lf 981890277923455040) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121016421) (lf 5903624713299868942348) (lf 8121016421) (lf 8121016421))) (node (node (lf 139275) (lf 900803493189844999) (lf 139275) (lf 139275)) (node (lf 1400875) (lf 8855491081263790243864) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8634112164368642523208) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 747678907909849108) (lf 1974385) (lf 1974385))) (node (node (lf 1243006692703223812) (lf 125351036895243) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11216124835161333678096) (lf 1008905279020384308) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232775720983) (lf 1117021358502264918) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 936849887898239002) (lf 3195139) (lf 3195139))) (node (node (lf 1269907) (lf 136348502523990) (lf 1269907) (lf 1269907)) (node (lf 35738356211743) (lf 9150666023434607001652) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690018385) (lf 6124994647185017716744) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326247) (lf 8781650069469870669862) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 864774697110732824) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 9150566950839874437184) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630361895557480490) (lf 6272568601973985820684) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433735) (lf 810742494416699403) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 1026915279751790636) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 8456421452) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011597390000) (lf 828750302432985110) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 30238650343447) (lf 1008911876090232843) (lf 30238650343447) (lf 30238650343447)) (node (lf 16174686353) (lf 8043681235024925491252) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769369) (lf 9150621008329054142554) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293449) (lf 101165807894560) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 1026943867054456839) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 119852807847990) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 720650713075810312) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 104465953390654) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3244399) (lf 581639) (lf 581639)) (node (lf 99517413499013) (lf 981868287690899480) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614661) (lf 1026930672914759752) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676909) (lf 7305649320498383061004) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436219409) (lf 94566456066059) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693907596) (lf 94563771973676) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085573321) (lf 1080989262411497548) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 8191102048734865047574) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 1026930675263766600) (lf 13745439023113) (lf 13745439023113)) (node (lf 101167217918116) (lf 981883680853770292) (lf 101167217918116) (lf 101167217918116)) (node (lf 122060489244826) (lf 1053965466563592288) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195157) (lf 7305676355290286866468) (lf 3195157) (lf 3195157))) (node (node (lf 14966579355) (lf 1080989262411497479) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 1080983764853276726) (lf 5033746499) (lf 5033746499)) (node (lf 55531981545509) (lf 7010555456314998652936) (lf 55531981545509) (lf 55531981545509)) (node (lf 3408193) (lf 1071971072872398928) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3375437) (lf 936857580050448454) (lf 155659)) (node (lf 12953329817) (lf 136348502573176) (lf 12953329817) (lf 12953329817)) (node (lf 125907571876035) (lf 131949851967542) (lf 125907571876035) (lf 125907571876035)) (node (lf 127008828350631) (lf 7453376393276635529224) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 352267) (lf 3416479) (lf 352267) (lf 352267)) (node (lf 11879637129) (lf 8412724187497681911832) (lf 11879637129) (lf 11879637129)) (node (lf 128656686538946) (lf 981894678385999944) (lf 128656686538946) (lf 128656686538946)) (node (lf 132507192090831) (lf 8191264172823892541452) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403094675) (lf 1116991671687872523) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 9150593961442522431532) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 1080987063388209238) (lf 1728659) (lf 1728659)) (node (lf 1720444884563640414) (lf 891795195497594902) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 101715631349897) (lf 136348502523980) (lf 101715631349897) (lf 101715631349897)) (node (lf 136902151184537) (lf 8486529193584326639668) (lf 136902151184537) (lf 136902151184537)) (node (lf 105785658228184424664121374) (lf 6272523563778688778248) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211553) (lf 999900283486847014) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3277145) (lf 1597603) (lf 1597603)) (node (lf 6644097059) (lf 8486313005409049673752) (lf 6644097059) (lf 6644097059)) (node (lf 127007486189767) (lf 1080969471202000960) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121016393) (lf 6493920523659648335884) (lf 8121016393) (lf 8121016393))) (node (node (lf 253963) (lf 83571944112152) (lf 253963) (lf 253963)) (node (lf 11745468587) (lf 1116976278928293912) (lf 11745468587) (lf 11745468587)) (node (lf 7449747535) (lf 8855491107652069310536) (lf 7449747535) (lf 7449747535)) (node (lf 7583965233) (lf 936849887495585812) (lf 7583965233) (lf 7583965233))) (node (node (lf 1220755) (lf 131948911968267) (lf 1220755) (lf 1220755)) (node (lf 132503030849709) (lf 1080962874132054068) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641372183) (lf 8412724223781565628506) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 999883785980543002) (lf 3293443) (lf 3293443))) (node (node (lf 14698143899) (lf 1008926169741606919) (lf 14698143899) (lf 14698143899)) (node (lf 69823216672799) (lf 1026926274868150326) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510288929) (lf 7305586267904576503816) (lf 6510288929) (lf 6510288929)) (node (lf 3309867) (lf 101166478983210) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3457381) (lf 13221568645) (lf 13221568645)) (node (lf 11611185315) (lf 8855301930079440338968) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964745) (lf 8486529200181396406336) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411765419) (lf 7453160222693544607756) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695919) (lf 900814488306286603) (lf 1695919) (lf 1695919)) (node (lf 1351106279510458380) (lf 864785691555921964) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040845519) (lf 1053962166686400588) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 7674566193072293806102) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84022336846697872777953286) (lf 1035933474257109003) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 8633977045384704884788) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449987383320) (lf 9150666044325327929434) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3244301) (lf 7453340377673756033056) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 1035951066443415563) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744817) (lf 131948912148534) (lf 141300197744817) (lf 141300197744817)) (node (lf 106993846205060452603936802) (lf 6493992579054663139336) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3522869) (lf 107764488273988) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 1080947480969445400) (lf 1368103) (lf 1368103)) (node (lf 114362699792580) (lf 1117002666804346952) (lf 114362699792580) (lf 114362699792580)) (node (lf 69826572574827) (lf 7453232280287582666764) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11879456909) (lf 900818890580885556) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 1035922479140929580) (lf 3288719403) (lf 3288719403)) (node (lf 123709085524113) (lf 1117019159478976588) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798679) (lf 792716003695263766) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945346057) (lf 1053952273028038728) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638307680295) (lf 1080962874132316212) (lf 34638307680295) (lf 34638307680295)) (node (lf 794715) (lf 8634112179761805312100) (lf 794715) (lf 794715)) (node (lf 3162391) (lf 8191147092427720228900) (lf 3162391) (lf 3162391))) (node (node (lf 1318945) (lf 1117018059967332363) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 1035951066443415606) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 855785093397463048) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522881) (lf 891817185730150462) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 1071965570348023878) (lf 548883)) (node (lf 15101075617) (lf 8043555118842196099096) (lf 15101075617) (lf 15101075617)) (node (lf 125907571875973) (lf 8043681241621995257920) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805189808295) (lf 8781541966586139164680) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887797105876965343236) (lf 3441023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12416491657) (lf 8486529178191163850776) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921925) (lf 8855446071655795523656) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994831) (lf 828744804740546580) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12013723795) (lf 109955995058187) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 9150620983040286703660) (lf 1450033) (lf 1450033)) (node (lf 1720516) (lf 1053967664244621398) (lf 1720516) (lf 1720516)) (node (lf 17249018081) (lf 8191291199919214952470) (lf 17249018081) (lf 17249018081))) (node (node (lf 828746454143238280) (lf 119855827861590) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819194011) (lf 1026919679543509044) (lf 12819194011) (lf 12819194011)) (node (lf 1008928926708908190) (lf 5534689829625983565832) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195173) (lf 8191210143922015158310) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 900803493190090776) (lf 11476983971) (lf 11476983971)) (node (lf 1035937878814244998) (lf 1026926274868330560) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8121098313) (lf 7305577262904345001996) (lf 8121098313) (lf 8121098313))) (node (node (lf 647199) (lf 1026904286984699928) (lf 647199) (lf 647199)) (node (lf 15772000427) (lf 8264952087519248678956) (lf 15772000427) (lf 15772000427)) (node (lf 6375989319) (lf 1080973870188331080) (lf 6375989319) (lf 6375989319)) (node (lf 141303419363505) (lf 8191246162823429537812) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1253525) (lf 8456159243) (lf 1253525) (lf 1253525)) (node (lf 12953460909) (lf 864790090273521716) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348809) (lf 9150593986731289870426) (lf 53332287348809) (lf 53332287348809)) (node (lf 3482023) (lf 8191102054232423186464) (lf 3482023) (lf 3482023))) (node (node (lf 10403094669) (lf 1035947767908483083) (lf 10403094669) (lf 10403094669)) (node (lf 12953575583) (lf 981894675969933366) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490593) (lf 7231817306008113594376) (lf 141302345490593) (lf 141302345490593)) (node (lf 3457325) (lf 101166881636400) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 8265042148516679974936) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 8855473088855513284672) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458493610) (lf 6272586616372495335436) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 2214731789) (lf 1008900883591462956) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577771) (lf 900814489246040108) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750395977) (lf 1026943867054456908) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 6272631657866327261206) (lf 1859795) (lf 1859795))) (node (node (lf 87421443301523) (lf 105562176995392) (lf 87421443301523) (lf 87421443301523)) (node (lf 12148170899) (lf 98961818484788) (lf 12148170899) (lf 12148170899)) (node (lf 6107586635) (lf 8634103170363527299168) (lf 6107586635) (lf 6107586635)) (node (lf 3162383) (lf 891800693055733792) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 1080987063388209163) (lf 6375596055) (lf 6375596055)) (node (lf 141300197630113) (lf 125351037157430) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369789603) (lf 828753600028393480) (lf 15369789603) (lf 15369789603)) (node (lf 3506487) (lf 108863999901766) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760533807327459983364) (lf 3391859) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 1026904284635775000) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114362699792520) (lf 1026930672914841672) (lf 114362699792520) (lf 114362699792520)) (node (lf 69826572574767) (lf 828759097855049740) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14026940553) (lf 98961818288139) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 94566456328236) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322158224) (lf 1117024657037197388) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16645021926) (lf 909828289865531414) (lf 16645021926) (lf 16645021926))) (node (node (lf 48930482233353) (lf 9060401228) (lf 48930482233353) (lf 48930482233353)) (node (lf 11437512784544503578662) (lf 8412697181293080428596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034775) (lf 9150666049822886068324) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293463) (lf 8191246171619522560036) (lf 3293463) (lf 3293463))) (node (node (lf 53330676293657) (lf 1080990363466727526) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161600707) (lf 1035953265466703926) (lf 14161600707) (lf 14161600707)) (node (lf 1062975421309026468) (lf 101164197281800) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260741) (lf 8191291221909447508030) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3195219) (lf 999913472794493008) (lf 1204357)) (node (lf 8265006124671624741008) (lf 8855211858086892765208) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 56630687899719) (lf 8855337980866691924032) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108012517094375590) (lf 999873890375893000) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95117487743109) (lf 98965106622475) (lf 95117487743109) (lf 95117487743109)) (node (lf 96768164659336) (lf 1026904286380720152) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388872717) (lf 8634103157169387765832) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855513644349823500462) (lf 720657310145576980) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7748434236364146507923) (lf 119852807667723) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 9150666019036560490540) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775721043) (lf 1080990361923141718) (lf 52232775721043) (lf 52232775721043)) (node (lf 17248821441) (lf 7010483408616565243930) (lf 17248821441) (lf 17248821441))) (node (node (lf 1270031589404983306) (lf 126452897726550) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 11946770586) (lf 1035926878798266420) (lf 11946770586) (lf 11946770586)) (node (lf 122610177917086) (lf 7674512142180183867400) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211559) (lf 8191246172719034187814) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3277151) (lf 2483134469) (lf 2483134469)) (node (lf 15235113123) (lf 1035911484024471576) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 8265123235300205346880) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 8191020978444014092300) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302673) (lf 1053925884748972056) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 900814488306368556) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14027448519) (lf 125351037157452) (lf 14027448519) (lf 14027448519)) (node (lf 1153054011731837136) (lf 828747003898052630) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1482901) (lf 105562176667712) (lf 1482901) (lf 1482901)) (node (lf 132504104607917) (lf 8633941016587685855284) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106505241) (lf 8855464095949909688410) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178761) (lf 8781442900588476366880) (lf 3178761) (lf 3178761))) (node (node (lf 10738679948) (lf 1080983764853276683) (lf 10738679948) (lf 10738679948)) (node (lf 175926223028272) (lf 1053952271081603126) (lf 175926223028272) (lf 175926223028272)) (node (lf 140752589668512) (lf 6493974564656153624584) (lf 140752589668512) (lf 140752589668512)) (node (lf 3244337) (lf 882809992917844030) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3457387) (lf 1105927) (lf 1105927)) (node (lf 15369347237) (lf 8855337958876459368472) (lf 15369347237) (lf 15369347237)) (node (lf 5973352521) (lf 1080969472141819968) (lf 5973352521) (lf 5973352521)) (node (lf 15906726117) (lf 7305631306099873546252) (lf 15906726117) (lf 15906726117))) (node (node (lf 3288473609) (lf 1053936877918584843) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577741) (lf 8633977040986658373676) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553310987325458780586000) (lf 1117015860944044108) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023543) (lf 828753600967917590) (lf 2023543) (lf 2023543))) (node (node (lf 86871620378758) (lf 109960223178824) (lf 86871620378758) (lf 86871620378758)) (node (lf 169328347856932) (lf 1035926877187440692) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245066955) (lf 9150621011627589025888) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 8781587015776552484896) (lf 3293455) (lf 3293455))) (node (node (lf 12819112095) (lf 123153758814219) (lf 12819112095) (lf 12819112095)) (node (lf 1153027619828400288) (lf 1008926169741606966) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15772442819) (lf 8781397851398063046664) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 111063023157322) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10268778629) (lf 3375481) (lf 10268778629) (lf 10268778629)) (node (lf 11745419427) (lf 83571340132376) (lf 11745419427) (lf 11745419427)) (node (lf 58829979623499) (lf 1117002666804428872) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324271) (lf 936849886958714892) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7674638256168252833928) (lf 1008905279020367883) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 1080958476085805100) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069898621072) (lf 1026940568519524438) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17181909238) (lf 1071957876451164182) (lf 17181909238) (lf 17181909238))) (node (node (lf 84122774184073) (lf 123154362794060) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 9150566944242804670516) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 9150666050922397696102) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522841) (lf 792724799788285990) (lf 3522841) (lf 3522841))) (node (node (lf 10625756967207516225552) (lf 126452897923174) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8338874188302428700867) (lf 1053968763756265526) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7449927751) (lf 855758701897170952) (lf 7449927751) (lf 7449927751)) (node (lf 3227975) (lf 7674737355146901635140) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p38633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5542c287770fc20eca89bc5830b0244dc1d9443b80de10ea8cdc1e10b3d466607d84f88fc321043f051979f120dcc77b480d8fc620323c0c88b0f01465604580d9059200fc04a519383ce460a8c8c10f0061463e0ee80d0a07f013c81f475d97c62f9c3128be084ef019413b40bb8eba02ea8c6c2c12317012407580a4a31301941b990dea30f03f48c2c4bf01a1460e07e9181898203428bfc33101a11dae434876aa2fb1ab4270517b877a07e28bcc7fb0e7d45de3c187fca2eb449c10050dfa1be02ea85bc2f7216d45ce07e90e0a2e31ff4404c88d1011438618180d08eaf018405d875711161cfc03c800721710d061a080d08fff02ec87081508eb702ec3ab875b111621f439f87ff00ee0024210516f80da0c14068516d88ae137a8b1c1d1011a458a8b5c5a109c545a62638490a2cf13042cf516586e61e928b1c10906e644228b0c0350131457e3a187aca2bb037c2589148a2b312a403083e722b1456e03091598896108a8abc0df096e180c8a45155902613823b0c7610175454e38683b2a2a302ec3ab888b0e7e01e28a7c06102d605428a6c5ab2099452e3a18816a2931144395c0610e55451e3ab80baa17342e413b5137a26e02ea43bc88f10ee1b3a8a0c061228145163a187bea287037403ec06100f9450601c8074a27f05ac06e82f10f4944f62fd86a4a277018486b513980c200ec22e8076a1d70ef419350c98b56138a3d2c06121d621043d28275002a001c86450eb80c21d1c3bb90eaa1bf437c13d51378eba1f7e43487dea26b1dcc3c247af90821eba3fac87d0fe920163f188048eb31d6405d50cf8176433c0cf504d8176138c8268756a26744841e25131a21a07e2897c06101aa025403b912d8e861d3a895c109029d44a669d847f19c50aa604782a8a24f1dcc3c85125903a1f8c3aa47538f5e21043a951238436170a890c8830fd120d6447883491072214441475f8ebe02ea88fc829108a226a88ec16506c1446e0908518a15742ac1af5119842e0f7288bc6eb0af61c4a448c893112242ba88ac4c301a1444e267859aa22301ac0f481588f53222c3d4510f87760c9a3d0c87d0f4144363c8874390fa1d0a882c0652209442e0b581f8a213018c05d90e102a9441e3d590e50649418e0259062a20b00dc03a474d911a1d3285ad0b506491cf639e88910e25440e2008516a1df023c032822b21de0aac880c79f21ff22343d550dfa1be1e8287ec21707bd43ee02990f981e2029286dc06521dd1e76024804b03811cc625e84908e4b1e743d287250e621cfc40190daa1ef1d6c05d472b81761d5c3ad87250e561cfc3ff90dba1b601e287ac0bb08461d6c879c87d0ffd43c63d28841100543be1158276a1db0f9c2978428a1d701d4002814ea1d3025419190e78e9a439644687bca1c712f406850dda1ba02ea3b9c87d0ee543863b990df90fa1d6a86ec75d20be053a3e1c7310f85436e00484228edf222c3b750d980c600e406e816b21af01d4438c0bb10e21cfa3c3c8690f0d4356233841aa18b43143ce50d3839e053a868c88b0f391e0e44687828ff7222c3fd50cf8f0622343ac50cd8f1a07ea865c10d02b11dd63ba88690f4543260a78075218f1dbc862c88b0e7d430e3c790c1911a1d9a85fc7310f4942f610b85c0a177225442dc88f10b542e63d280bb0e621d7a85bc22b04e942d605d87bb10e3222c3ab47378e6e21c2859c4130a2d1f66265859e8e771cec3ec50b1847208ec36e50a9a1522242857c6e10e2542b637d8361215722043e4c88f0f9142a639e887f0df5429e18b83bea14b1bbc20f8530a147033c2ce50a182420d8284fc7150e01427638a86fea1371b8437d50998dda1c4a1c4c1350711425e0fb83c0a12b04fc28c50938fca1f4644987d087130d4c1c48368a123083409b81bc8f9704dc28c47358f960f0439a87e8a11f224444987c6a1130e14844508d869e0d82845c08708ed42261a9908782760da2842c14906f1420e38c838d0e0521e643c86ce8efb047408d86dc8e731ce43be4833912620ca840c2170b8541fe39a87d506f120964498824a0fb0e6c1ce8359057d0d2644287ca866b0d2419a80d0a0f70524299507986160afa83bc6d110df1c5c37f44ff9122224c43744f589ea030c27f50758dda0ea41bb507387360e7c1199071861a0afa824c3f5209141be26283f5092941b61bf8366a0d741ac83686250c6233ba836ccf70c4e33b2835cce919ce18ac6715067a0ce386c2248e12a0d31c5c383506788be11347085065864a1e7444587ba8fb7222c3ed443380de10ca831c06901e6062404450618012001400084ab088e14a421081511002417e4348774a0bb0d4c1b3505b819200c282cc06f098a10ca75bc4cf01a13a7675d8e9d0a523ada82bc1e10b2d415638c8706a0a71bd4382505181f20d2a827c4df0ff641364458812a0970c243515049898a12322dcc5b90e15411e2d9870aa08b1c7c385503d87de40f22ccc4bf00de119c1f684348b2b16640668594a08707842da84c10b35410603484bf08d610d281fc06901ee11b4044503d897a123281dc4bf08d610ca135c26b04b200c281cc6e70a8e1bea425c88f109540de30a9026a06b139c27780d0a0671c44818c87f205f224c448502d8dca150437d502b8dce1bea814c50d0a1e00c2813c23706160a12812c31f0599) (ReplayFast.packedGroup 6 0x85c1ed5281869a0d4c940528f87460e6a946c7e3101d4a2e0d58566a5131c741a283dea50f1fcc40a528591021bea941c71d0e154a061b08904a4ff04f428d527d8bae1754018527b8ade273a93cc50b0ac90d0693189ce865f0cbc1a05277a4de26da890d121078149d610a820901a149ce09f836aa4e30c7c167526f8ae22622936c7b905a149ae15b8654a4d30adc1cc526784660afa932c091011e4962931c5731311498644186faa4bf130492ec4f301a1496e048808f0cc619744f189f524b31724323525780ca200c87990bf21ee004413b5255812212d4422525381da0342928c74d0ff9493e1f38451249b108c925d17900f1158626581db0ac208542cb524983c203ec8c0524785e60ef41d852458076037c22e8078a4871764329524185e60ef43af87e1076148fe01d8445084648f68bc8076a33b04548ce523b8bb21a8291cc6a90bfe1a1a91bc09523d607ea865c3bd0396432a91ac1d506e6053a919c19b02b548c61f691e0a3cb197c8f2510785860894883522f80aa0292916c1df043d468e2938154a03700e403c500d8bc2468a804d00d095a12dc804500da03612ac806522b8c16184436e522984560bdc15687ad0f420dcc85b5227866e0292912c30706950fe61fc83f70db9433e04782f9219d465e228860300f643168628276a2570dcc895877504e93f0e8cb8fc2a4470414093522187ae1c2a90fc0550a39487625f8434a4370b7c05250f18aee07ea13cd0f104f14866265843aa42f12b4422521580a20292909d12d012d4846367873b06f1483e84983bea31f174c2f846bd80d6463a35dc6bd0d761c2a906c5c70bd5482e17d90f6a413033c27b52078aa20682902c109033d480617c87810f52480400a82aca40703bc02982dd014948060e8819ea3ff0edc06851fd860e07b48c151fb83da3ada8fcc6a30d42176432c51f78b62137a8fac3e3084147ce34780d0a3e321243d351ef821a05828f6c5fb086947ae3a6878ea3d3133c8db51e785e2180435586869d6f0c5475b51e58ba61962878d0f1084d478e2ec861ea3c3132c21951df893e025a8eec6031d0d476e25f8432a3b30d7c3e487e7077d475e2d881faa3ab1dd413e472d82a2417c39651d3897e13da8e8c56b0b3d473e170870aa39b0f2c38551cb805e106a893c5a90a4e07ec8938150a0cb0bc430086ab20ca09da8e4d03f0a39433642290cca2ab21148aa51c78bd2092a8e2c151226a06828e1c1270ed61cb28e0c6590ba6178413651bf87da10ea8dec5fb087546ee3a18078a27f037c230913ea37320843e351b7862a1a8a8dac3e3084546ce25f843aa36313b436351af862a46b626680d0a20f0bbc88382aaa357204c26f51a981da02928c3c02b022e0da4136516d8e8601d28b1c0f109f1458633082e6a2bb1da4093515b8fde0f028abc3f307e21b728a7c1d31089451e02982e1014944fe35684af09c144de18a83b8a25f1f443e350ef8e2a1c1a864c0d9007e0b2486450ed82d6434a875c27b21d343c421150df8f3e43fc15650d983b244da864c08b21d142e603290b89127019486f488f81224572446c2f122ad1c9603387249117072486c488581c245b243ec4ad219121ee17990ea90f30bf48b14875896643b2439c08b225d21b6037918690d707248a74869839244fa432c4ab22b5217e045916090b30bdc877407980c201e203ac06100e901ee030807a80ef018403b419f811a067a13ac06504e902660458098813b022c04e42ab811e0aaa0d0c08d0341109603384248847019c211409581160252241c0910905108603384208853019c214442780ce109a13cc06504f109f6032827c84f7019413d415580c605520a8c06302a1054e0318152829f018c0a744818122120204bc08b012d026e045809a855b023c15644858122121242bc88510f1209e44288268fab22143ea484d910a21323d9c88f0f65142643e85088e5321f4394482d90fa20b23ccc87d0f311da643e8768908b222c8a3472391161c8a403c88b10c91fc644588068fdf1fc43f747cf8fe21f3a3dcc7f10f711dfe3f8877e81d321140744839908a20e2414c84510512046422881090ab21cc42f484f90e6213a410c89310411f8e44988588b9f1f8c2e747638fc61d8a424c7e310d9211e3f1885690871f8c42148318fc620c240ec7e310391fe63f187f890832104435483f908221523cdc8410f3520be434883e904721a4417479390d21e4a40fc88d103d1cce44687328e4f223439347f3911a1fca3cbc88d0f2d1b3e43d86ce904321d436745cf9092173a40fc8470b9d142641085088ec7208c2844733903e1422074c76301d1006e399801a8e5f1cbc00d472d8e5a006a394c72900351c9e393801a8e471c8c00d50cb81ba018486550b780ca42da869c10900c6434a8d3c6f50dfd40ee037903aa06f01b481b428580da0a1221ac06f0869057e035815e82c301ac0b0408980d202220aec06b02b9056e035815a886f01bc21b443980de10e28d2c6f5213941661fa9058a04f01b4813513182ee07ea0acc06b03ba06140ac50cba26201d20bec1dd00d605f486551a38bbe00c23b3c741111a1d9c09351a185a2467e3e687b790e61eda882c0df2209467603581dd03060562872c2f301c60ef419143a1822e0e823d5d0e50f5544ae0e8806506e644aa89bd1372212)) (q (ReplayFast.packedGroup 6 0x3e5a9bbd37300d601bc0368fe91fb23bf47c785290e0a1bd4301899ea6e70324062859ca6e30324062806b26e24dcc0b793758b3a3bf29b9c0c9018a16747f4537181920314034859d1bf14dbe6fb816d1b554db613e877502a94dae06480bd09ed4da603580691b660dcc7004fa7a6d23e7c2ff8fa6a6d3180c3009018a6cf01bc7ec53658ade22ca9b1c3a921324d861df935f8fde2272456c57311594d760d581bca6b71f241b0535992ca22a40fb8938a6af180c765535580d601a477c8df502d63d129a9c5d10c3d4d463a288010896108400480768ca3193c3288618a48f072c923534f85e242e2392c72504ed4d3636b86db04814d2e1f1844108414d26111934785fe09da9a2c4df237746ec40b5343809203ac0445341804600a4017933fa052146a99ec4cd08694cee34b85d90c314ce606180c10d49202e1f7848c8ea7120c34388411015067e1629339033e001400a8752a6731e243c387af0ea20aa40038094a66f156c0d0515383b20c048a9475385de1d4a99ac1cf02120552999c06303ae1d7a998c56320914cbe17b827ca65b016423b841a8d871b0c38486c4a65704640b0532983aa055242cc0910c7e08ac85c827710b21e9c19088490d0d1936264864d07fa123a993c06b01a14c9651f8627147946ce23a91b308f14c8e28e850d08354c863849118a63f077c95d531d8c8242ec387531b837e485690a81bca63317442f8531786ae04c41b55315881e105c018531387520f02428cf7b1f1218fc7c8483990722142988c7c906c54c3e12d836ca61b104c23a50c5a18a01e2985c8250a654c2637a8700a60f198c385530591121bea981c50122054c0642787cc9d671a2c420875e9d4f11fc3204d9d9b3a05bc1b98ea69b3b36740b78eb2a10b1bcc84252ff88fe191a97ec50b0ad5493e258924ea5f71b9c97d507fa0fe225a896d12d06f14bee1bc86fb225b1cec444485f806a01dc896885e847f215c44b423d847a08fc36e52f9811e0bbc3af52f78b3a02fc27d52f581fa13ea979c609084d4bc608487fea5df02442598844a5db0bf40ec90f6a5d70144974c0ef05aa0292973c6e90e214b9607c92e383be0342970c0f925bf078406852dd809a022296dc6350c6232a2650c62b0c5e189c6504891912221fa96cc5c90bd54b5e24c84971c694486890902aa47b48f4210524b9c7a05bc7114f1381f603b471d46c99e261804771437d8956112c925842686eb0dd4364837ca5ab0b0c15452d38c7e441a968c035259f126404b52cd8ab612023a9c2c50ea53c3623084571e191d4e04a875305514b2e30a8284a593077c963c307077148160e79204a58b45743a752c3a2961382960d12d01294afe2da84f6a57b011409346898c7e1a2295dc30d01a11d9e22d876700ed4ae608181091c491ffe03187fea26b073c0cf913502a1457e8af82a8a56f016c01847ab85de0c8c3d582a8a56b0bbc11282c305554ace25c85ff0845439e8738324a5631ab419352ad83c604540b05299899610e24dbc4c5136d49de321926f87460a9c1cc42df85be03bc052526386921fa2796c5850cfa1c3a4fcc9f907bd2806267904a93fb086c95649f9a3fa170a4fac38706d1278e1c69054939f04ec1c08368929f1c6438549058cde1c421a0c34124ed237628b87038dae17c21a0d26f13fa1c0c3858717068122f618683b88e0722f44fc8a010116023c384870313c6199c94c865f11ba218c42a89f50f72226433782cf140249bc4fe8317063e253c1c683d90e020e8c36f87108e0722f44fc8a01011a024404789050cc227d43379263139e142c381851703561034796856724b71644247496d8a16145a482c8dd25520484285813f0a2e2414200896c917b4aa493789fd0116023c38a870b0cca198c92d88dd13c6218c3dc88bd05a13cb67928f2d061e1a72957c65d0e1549ee26786a2936f0fd421a4703a4de27f493d8717139e1c0c28b850b0ade26da956c5c30b7e0f7c8fe83daa527199c385527b8e0639a493786ff13f939a6369851693431c543854989870e1c1a4b6c08b011e091c16887b5069221341b186cb0bd51c0e200870312da49bc4fe80910116023c4c485150ae615c44e789b70e2e04fc4d088dd1cd249ec3d8880f059e129418b84d109b227e4946c6630d8d49ee93789fd0e2e1f8c94c870a9cd3237448280590122022c4f1841b048e00bc1f7826d0ad606dc73449a18122022c38586670cca19844f189f913ea1364495d265251a129245ec247027e241244dc6ff0da217ca41cc7cf06bd1c0e381896c906f07bc2df4703a55226dc50085190a024ab44d0883710721bac2c1882711364abc299871324f61b4c93789fd0e2e1c0c94988bd029224aa949d26f13fa28041c7929312554abe50086eb0da649bc4fe85370a7e273c45e87170e0624ac1c7894f07521c4a956ca01011a0244280850b136e26842aec5830ab949be9378988a557142c28d526fa4de15c44db92a98a16146294cca010122023c331865f253227e2953c1ab03814a9638e83450d814a8e209851ca5431c6c385529f8e3613b42e1529d869e0ea41bc528f8fc61ec2940c2110b7949be93789b70a16048450086e1026e22f40d585670aea2684816888110fe1f248179281251e1c4a94dc2b7073d4a664fa92978cde191294ac5d30ca54a4e1d4894ea523) (q (ReplayFast.packedGroup 6 0x383e9d680c9017a13dc95084f88f371e6c1254d9383ae16ce297815080bf16cc03793870b66268c0378e0f1f763c446c989a30b6645b4090843d00de4e649c2846502ce037c06480bd00de01b402f8f9d20160bc4882873f257e4dfc80a5385a55240f29bfc1d725dd45b6037806b2761451e1648094a26b075c0a74f118b6601bc9d34e0f9c1e10f403793bb2731383e0378121087a00a400e93a70836146436b82930be5364e2d98d9300de11947ab4de983aa4e426f1c5a11bc5364e9cd8d93039201ac03781cd1e22268c090843d270a411c9d081c29b2710f406480bd09ee16cc4d1817101ba00dc6c9916d0f21364e2d085b3134605c406e81fa8b6701bc03489a31be216cc6c98e129bc716ac9bf4dd1811e08ac3934db981ae025a6c9c06900de01ac6d781690242378c6c98dd11b7206d46fe4dd182424aa4034806f00d636bc0b48103039e05443b890c10f06378c6c981210192049c0d08045008638146e8880b1c1e156c70a8de91bfb064c4574de9817a451c06480c50e1616dc2cb4de380d201bc0358daf0206378c89a8db89bc700f4034806f00d636bc081806d1bb2049c3b287690ede1d3c91a81511bfa02a41cb80951bd2378a2d9c06900de16cc83353c7807a049a2d9d3c700d201bc0358daf134604849e58dc502ca4f2c034806f00d636bc70981930a4e14f470a88c30b664f3e37f93cd8da614629e5c06900de01ac6d785b51c2a149c70953c780d201bc0358daf278e384a9e4c81d00354f1e29385370a7a37744ec4de9858a0b1c6f482931ba14e8638480c9017a4e8427c538f88924e3a9e2c37310d14f0e39f8074a7830b2404c43d587aa1c2a9dfc22304e94ef633883a925cd367e37286fa93474e6c4d18451134601bc0368d9f08ca3e726cfc9a300de01ac6cf93b188ca3c3a6cfd3b1134601bc6cf8fbb88ca3eea6cfc9a3270a10f40378d9f02de05ac7ab93bb0b71367e17889a301be367c0eb938522ca119421e806f1fde4ee438593bba75a4e9a9dcc0c7018a1c7c1dc53af81be0bc442287ff0e7e001403a49a3a70a367c03780691346384c0358db10a5e01b46ed843d0886180c705899f275a187438586b50e2e4eba4d1cd9f087a4ee49d6844d00de01ac0348daf0e16149c38b871b13454ee60378069276f113422c8e04a76b01bc9c353a580de4e949da844f08963f8a9dacfd708c23f529d8d3b127354ece037806908a2419a9d8c43d019202f435d84f8a75f367c0358069089a36c429789a3934618dc4d353a788ba1194800539ba73611449d3539b80de01a48334d9fa73611446cf53ab845642e26cfd39b00de4e646cf939b275610f403793b108ba4ebc80050db85ee436a9d8c46527354ebe38593ad819202f49bd84f8a75701bc22893a70b66119480a53a780de4e629cdc06f00d24e6c83353a580de01a46f88df7088e37d29cdcd9f273610f406480bd00de01a427c93a5089a11649d38e04a7531e5c3de53a7a6f6411a9d2c0bd087a032427c85b300d201bc709843d0e164dec9d1c4431c154e8600e90f9273f1994385539b80d201bc70a844d1c3d367e9cd84511b3e032406289990b3a36ca9cec8810f9242329cdc43d019202f4037806909ee4e6c22f93991c214e6e21e80c9017a13dc03780691c264e662318465201d4e5e954859ea71b158c405422d845e08b4410536b82da14a44574d9f887a032405e80690b424dfc9c6936b09ee367a9cac80121e6417c87b800f02a14dae2d0936aa71f110c704536ba71a37749bf938f087a01a49b58e1aa72717442f9539185fa45929c7c5430a8a04dc461538da6fe10f4037845108ca4dac807538ba506087a310c7c906c9187631086d10c394e2601a90d6a70f11942288fd6a70b10f49b5537f88c64dfa9c1c16b1d354e06370870ea6ff37749bf85430a6e269a9bfc44900d201bc709537d84464d3a9bdc029003a198c20d5377819200a49b852f187ce1202486c1cf25e1238e471890d048e27b2962d2c5012d4dc632e848ea49b0064003924ca4a3198c2f84f97a4a2025a769c1491e3537767698ddd1f2e4dcc03780691c3e112c80a4f979bba13449bb8f971da6031405e806b11524dc41c6821f26b22454768814912bd4de68a0873f04e62112769cddd09a23e5c769937780de01a423b51d9869e476291fc3e3247d4da68dc835e9f3f01bc0348e210c12384a6eed3731bb93c5e036806b00d2376c772816b1e693b4e7698f17133215144af4f178a7614fc4b24ed3916a22a429b88ae9bbb4ddc1c6806d1da63e8c0358f1b1bba36cc06380c5017a3e5c10f8f6102d6228c1b983b91ff53b4e6ee937700d63e7c78b9369072236cc035806f1e22113c06280bd043e3b4c06e817700d601bc788806d1dce1be406480bd00fa1d1c301883f09f61a9c31d5369871a4dda7cfd377071a37742948db302de3e5c03780c500da3e7c06388a306e60ee47f84f9787224dda6d9c06f00d601a470f8db30a5238526eed377018e03140348ddd1f2e387c9bc83b926d2246a9bcc06b00d236cc1c788af123605b49b483c91b913e5e9bb838d1f2d48ee30f923b0c413e5e03589ab018e031449f8f970772246c1d48f089f2f24fc9bb8999018a02f41c8821f115e07dc0b78f609bbb01ac4d580c7018a01b40348fa31bba3b9c0b788af071e24fc1dc891b0752) (ReplayFast.packedGroup 6 0x1b0aa2bc66b2831515610d85bea8a7091ca28c34f06bd513e1238364a89b172c33c8640a8971c0414686c0a89313b435f544789da16ea1b1d30106c5511625e85baa8870ceca1a541187525042a20c3a3077d50fe28981b10acd50f625e848ea87713b4a0e543987ea1314247543788de013c23b515ba2b62272a1ac25f05c94fd61f793f4a8670d3c85554318dea188a681cd330a72340a310c6210df550be81485170a320fbca16c12f006150ae318863516a150a6a148c910a922a3aa14c5430a8e2962a13c0cd0771464628b851907de4642a12c57b19fd49863709260a847017c4b9493980be24e2890c3a9224150861a78362a83f1c5c38543c5862e0f12899d1330df5507638d85baa8370cec17554198dda0ea43885417840a0342a0ac1a3037d504e07d84fca8231cd4846540f89921a82a06c5d1280d502e37486710e1d502615182d30541501e37a8618a80b2cd41d48b22995319bc33c8ca88c43188444054038b0634328aac0e722a94ece9d98198a8030cf417553a58196087a448c8910df532be9d28caea73b4e7481553ffa52e19bc9fec85511321c429fdc2690bed4fe633892e6a7ef076c06853f584be17da477c05f11dd4fce12f85f8a7e3021c0c953ef88d20a7a9f6c30f0d412cce37086e716654d1607093448ea712d43a9419f85e6067a91bc0d7246d48ce0f59232a24f073489350cf83a2433a8c3c10d230d4e8607093a0a28f038c8a3535181c24d42958c0e725614bb603292eca263037489852f789824bda1bec0e106f948e625c9238a2570bf489553eb8cc24a1a9e3c105278d4f0601f93c09ba301946e8538f88a24e3a9d3c451274d4fa60e99336a347075c8d153e7842216fa979c4b925e54b6e31392daa3bf036c8ef52e5860e4b929f2c03d01291576281855ca3631c6c8d8487d81ca21f243dc0e310f521d6033887490e700d44394481895212026dcc03d1b714b2e18992caa7c70ea484c53e183da44da90dc0f124354f7e1a98398a52b197c94a526d8ade15cc4be48ff91fe49b405253dd8922123c28583ef0a354f5614c86c2a4db008401182bf019e123a75bc6090e4924ae0d589078ace1b6c1cf48ff8182030c15f802f091d23ee267830f01a123ce1d1932091bf091c168486390c6236c32f88de90c7199c33089e490c34994123926d10c51b161c88706894b218447886c512164f54048808b11e6136425288ed063e231c33386611202241c201892a894b1294488489f8aea203e0d5938a894b23cc44f88ff27aa0c5c99083a30e12085c2b888fb0a16218447886c512161364048808b0a2e16fc47584010aea129484c902f101d218643088ff113f15cc47948618d8a227c408850b0a2e104c4308668913f1b14485866727ba2402430d3d50d8a242c33088c7063e23b44088317113e1c2428592a90a2e0164206812f042e4c8401885c30b7e07b42f084ef09ce4c6c75b92bb0ac6196a408c8fb0ae223ca3dcc56f11f51b1632e89070cc6240493288611022218c3dc88f30cca231c9ea83170e120244045808f0ae615c416888ff11f617a425284d10d8a4f7c47886350c52243c8d28340a7bf142c32e8709011a0244045929f0b76145c95481b3099e10340dc848f1cb14f56045808f27aa242c332865d0cc6231c483890124ca218c3dc82cea7ab4f54483808b011e4f744808667118e0b3c048808f0f621f8c94b8910a7bb1c2431286310682469c48753d58116023c33088c727aa0b3a9edc6f521054f5632f890127aa18c448753d58f6e1fac32f890127aa18941a053d98a2e4f5e36986fea7ab1bd484188ed11d60efc1d489108eb71d6c001801324794f4e36c861ea7a3174c32f85f2a79705ac9c853bb81be1c929dcd0c700ed4ed61f18424a767057c8f7819aa49b0b0c872469f89920c3c327869e8e4b4934392459b899e07b42cd532f84564cba377c6ef0dca1bac6c153b18c6618b431b8d72a75b4e94656866d19654e96338866f194d4e66530862b14b5419e8338451273132ae31286330c6232aa650cca319423272960c03525814e8e03480eb1d6d4e8623085b109c54e6e15a82e8a717142c2b353878dba455c9bfc5dd00614dae1f691da89030f9424b8480a68f08440ad5079846e41e2960c0d5258201d2203c04708aa17a420352bf8e364e7a34ec23105091a6e34d80cf0d394a1e15b82e4a2db0bcc073904d8d5e4132882c405250e137a4d1c609268d017e4d1805f08a201ac034844d1b6142a6854870e9e2315442cb4e0f8d1a18726fec2a90f5e4be26fcc0c7017a0e2c1a549a39346114402f4de3a552166a4d1c9a31bc605a402f85291bf237f445782111332150c1c889a69bfb05a4294812100d601a46fe4de39e2201a44d1812100d644140c9806d1bb6017c21e88a306e637fc70780691346048403581931b8e386c6f188b52772170a707ce0f2745441602f93b3087a032405e805f1e2213dc03485b51c3e14bc10888ae9e23268c0908f110a393eee090851c9e23017c21e89a302c601a40b28dc727664eb42dc93ad0192031405e8f109bf3268c0348df91f76059c0b48df69f77017c03580691b56113c77d4f11a71613f26fcd3a5276a017c4d18121087a032405e806b00d213dc78885b51bee065c6fc8525115d3c46034806b276a36ac02f89a3024206446e0936b1bed)))) (q (q (ReplayFast.packedGroup 6 0x421e1c2908699bf15c466f555ba1821ff2a82d07306cd4f7e0189505018e0ee49ef5559871a4a221c7c38f20a9555e2bd940aaaab46a4aa9c0550381554638486feaa9f19bca0c48bd873e22f41cd554d8dd231e2aa5c31d063202eaaa4c303073141f61dc907caa8f131c24755458502187aaa1c7090bf153c611994f0aa8317442fa553f869e0de2a9ec663272554ee33185f8aa730e2c0cd51a9837a46a40e05537809e0a7aa9ac2650bf154ce8d0835eaa630d3c3738376aa5f131c2ce551980be22a2a8ad50107315416a8c9504a9cf10cc30e46e3869a1b84a7345878dc21b9c3718c0484b3161c20c8413082254541a9813f06d60964a82952d80be256c2b98964aa5723f4a8255158b0e5454285880f035615aca94c4c712f5549e097851aaa4b098c1b555238b9619b4321458792da161aa90c6370c5a2e72a8fc61f0c320a0c350551d8ae62d82a8dc57316c51c0e28b87090e052dcea8d8b810aee2dcaa8dc57b0af22d9a2c3c5870a3a04fca895519818e0afaa8bc3db05260f72a8ac5872a27542ca5c54fba9f60e6ca88c1df0379543e31b8b4caa1b2e8431b8b4eaa1715cc2b78b58aa1354041cd55078a8e14e42a18a54aa0b54040189503834e41c27fbcff70a82152463a4ff794ae14f453a4f55aa063fdc2d88f54aa0716a42d38f509feb3d4c7fa85ab1ff554061ac835b006153fe10681c301d6064aa7ec5730ade299aa7dc1bd038203b410f5091826e0704838909100420292a7cc5730ade2f1aa7bc31f077d53c618182bea9df2a04a3bc57114d14e0609390c303f5161e2c393198a16203c0d5856b24ef131c4bd8516a10715cc67d50238ae633da667c57319e925ee1f7848e8b5b19bc9c045878b2a52cc2d684130b0e25eca7c84f50ade15cc2098cd118c6137465d857b0a6e407a4bdc5ad0826161c4bd856f0ae6334431b8c6292f715bc33192830ae6309ca78948b178d1cde2e5867924ee4b9a2d6d4f729de161ca7c9477199e19bca6c857b0dd61c3c44c87370ae652fc4bd870921061ac42d691a70d36408a841c57315d20c5c18f8c2721060e3436986d50da20f7c28d85f5036641ca4bdc97b0a3a04f498c85f0a9f325fca5f54f78ade161aa77c58711ba15bc3708ccf28ee19bca779381112e220c2b986fb29e314e465d54ef8af653662b98cbaa8ef15cc668542d826e51da850c5010d9a42822c3c587296525fe33189a08b0f161ca67897f1a6a19bca168413199213d464184d90c6e34dca6c8c3f21060e3437a869b1fcd50b62c38d350cde50b469b94d9187e1c649ec54d996020c7ca748bdea6c34d84388542d99fa2f7c1a7851d024204dc1b08a810f9e222481653198dae175c2ea942d0a3525fea67897f0b0e53643378571297e32f489385830dd6140ca58870f112a53741a788770b964f6c66c5127997a160c575831f26c62f224bfc58712fe104ca6c85710c6e3192796c5010a2d25fe2b8897f0a2e147436b813d29a217d266dc5832701161e2c38663134234dc3709283187e34cc58089b111ba104c641862f1a624e4c1218bdf069e0ea4a2891d90f8e1f3c3e4831d205e1f4444487e728324f8c83a837920564c4c33e81cd269e152400a91268b0f336ca6f866313424a0c796847f19be1b8446e841318ca18bc2c38cd891bb198c46e4f2d8cc6268494194bf0cc61b8498c841329de53c42c3d393048615c4a6e94b113020d3c1d4945123b21f1c18e902f0fa23cb49f190750b0e154c116934ea9e353bca7854f58c3e186ca79c4cd086553be2b8862f18c94c6698c94ef29e315c466c54efa8ea160ca76c571197953ae06581ed20f953a6a0c83a926c1529615394a4a9cf048485654e58b061c3a850d0a10a35538e09b92a2a9c32c04a6fc57115d553765ef94db8ae22f22a6cc57119b9535e0a4838d1df9302e37086e71815535618f94d3848e4762a68c2532051333e2b9856f199d533e6998cdb8ae2336aa66c24f05d1532e09b851ca99319ac36054c78ae631aaa62c5390a8631eaa12c5792849332e2b9856f1995530e1d49116a9832dfc2b88b64a97f52fc2b8856f19bd52fe69b857319a552f6147861ca9772fa462383a91aa552e65ad857116e941c61cf9071073552cea59856f296f15cc66a54b5869e42b2a59cce10ae234e2a55c80f295552c66138c290ae230fa613c56f0ae6309aa57ccd7295b15c469754ab892652a61f783fb0a2d529e8148516a94b0e8c1ce54a388be11642268ffea943160c685549f8db20e62a4ec53d1a15526e1f7949980b2106aa4bc50b0a2e0fbc20d80590a3152562eb82530be54c663319318a927518c96c54918242146aa47d489211952361d4948b0b5e168c1e0935f2131522e1d4902b224221fc2d2902f2131522609092a8a90f356c2b98ceaa90b142ca41c05b00ae146aa26c679289a42ec973548187720e62a3fc24728fb0ea48ec547b8d8618741478476a8eb513485d9474a88b511424854799082200aa3bc20f038551d633c86e90e1d4a161a78877250951ce2978e3ea8e313b4361546f907e200aa36c57b0e1d511e3849446a8d70d3c3788820a8d30d1c3635467972a18a45ce50a78746429aa32c34507b151663359458a8c74c041b25461a6c25062a2fc247286750cc815545d848e42ae1a790ab0df5516e12385c7069e20e42f55459862e) (q (ReplayFast.packedGroup 6 0x160c662559d8aaa3f7aacdc1ab101e302c45e559984b219a4a0f4a8b951615c453854c5a98a354aac7c6e91a41496e407925b0ad5316e6048c5b1b0e0ea4ac75597818202fc1dc5595962e091c5ce5593ab12091c2b88b08ab2315c46a7558f963a2e8c6048d8529aa316a693c3931df63fac7ef8faf0c7e302469381491551563610885c2ab132bd41238b64ab030fb421b525d89d64972ab7cba70c662d4aa95c5c90c8153ae15192dd05394f7e1a993dea9b718a46bf54c58ae233ea603c4ed08ed2c6e5d08b1b28be301a83dc58320f552961bf9288a8ff052477d53dd8aea4f8a937d26f2ae9498e1d483bea0f7140c83d507d84b21c7c36d81ab251615ac2c985910b6e123c0df907d0046449e06080a49acb311c5848be91a9e52eca6a4cdf863e51fa667cb1f048e2e9a582c6ed07522c12367c2470dda514cabc834f0f9e154c3674c0b834653aa5f2c6eb223e1c3a582c66f063e4d82539c6eb0dda2f6a50cc38d07bd280e1d4915b2831235e37a886e8707030c2cf425984b20e0c46b912693eb04f4a1749d1951e1504685491da872547a46bc38304b255bc66548bf8a72151c53b43838706247436d835906b622fc46b8d6513a218d428c851714e6325246bc8bf123a0d6c1ac834d0db627d450185190a2e048409b813d08022c141b188d7143200c42a4840d15b52c1648e86db1406146409e81370a2e27d445f835306b228aca958549081a2d22501ca0313ea172445f9263160a2b1458092850a062bea582c24728665372501c8bf123a0d4ca5c88bf123a0d4c4fa8b270dce2e3436d81ab251615ac2ba847b294927d61c188bf123a0d4c5c58cdf161d22fe48e835b06b21b6c1c189f5160a146428b8137027a280ca628547081a22fca804a0394062aa40188545081a32c2582c9f5123a536c6678c0b0ade2f94a2f8b0498170d3436d81ab251615ac26393dd0242302c8564ccf93ea0e0c6674363848e0d8c96c55338ade5602a82d43329f1529637d888110fe216c8179259294a42ba5e3c573178d29ce09e840d006127d693189f529b615bc53954dba4c624741a9950aa4c7247436d9262a6ff0e8c97d49f593ea0e0c2b98af493eb27d466fc91d0db60d34123835f0f9a213c88192d893eb24741a983830ae62d9248ec91d13ea2474ab794e119be1724a9995050dc255bc48e85eb29b64dfaabec6d70a1a53d29bfc6e10b9217ac5ef4d378bb64dfa66fc91d070655bc66f8d36aa8b1774aa25533aade2474a5c93df827e0da41bf93dea9a706ac1cd548b8ae23382a32c6eb02924f8c88fd11f0a6524762b7891c91231b84448545d8c6a2d1a985c71d28c9498688b9261112d2c46985887e8bd7091c58885010bd5340e2a3948a8bd7091c1a7835f0f9a213c88185ea923b2474a99956f14e715cc57494d3048e29cc68185c92afa1404366851b080220e641c92d89a07534c5f28d0328b955f65888bc694e7534c090813714e6188248ec91d2ade542a426c84d06920d941af81210d9655f428d51b9848e0d3c8dc558588021472a99c3832ade52faa7ec34f2a65247609f836906fe24729efc13f06d641cc0d1950304a209849ef850d0a3124762b790871239534e37286e717a52476a7e813f06d641cc0d58a73027e0dac83981ab04a2098448e86e72b0a26e4a695585827e1bec440884b06d641cc0d182432a064b64200851b0a1a4f7a48ec91d29a529ce29c854714e553f61c1813f06d641cc0d594bea9a7098412890290a31533e1288261006152b683981b306d151861dc8315062218729b4c34f0dda215a6fec2ef1bf94c0e07386ad05ea42d2942c6e725090d1e1a384f10d852d66897836087070e0c5ac8259224f335cab794ac96b70ea4337946087072d641c189f5aade533a39bc0bb105e16321c1d56f0b922d641c189f50e6e53b42e486eb0a0615c45ad8aeb1792091c588c34f26d11cde2e48b75160233f45ef82470dd60d3c1af87cd0f8e213c410930325b10e0e39b871904b20e0a4facd3929fa2c4239bcb592ade53845ac956f13ea52c4ac694b9224e091c39b94dd0ae25624abc4737a972091c38a8bdf28a21f343e3909d234e215481786d50e6e34c2893cb592ade27d42e494b12b1a561418f94d30ae2449aac6cd392b1a2c42a81c02b2a0556362e494fd97ea344ca7e8b8ca9a72dd45ef958729a5562e65e858319c156262c18cbcab0f2f7c1d48d38ab0b2fc469a8b891a1e53f6123834f0a0646e637991b928a1535e0a4853f083e3c3a5accb592a0a55bc2ca856f0ae632ec1c795830af653e4a6b94fcaa0b55bca594c27869e1bcc42b438386a60e0ca8283690366309c3855583a55a0574015835b20e1556636987ca984f55643344b5984b255bc665856f13ea55bc61394b30ae632ec5748b590af6091cabc8bc693eb0d4c4fa55818ae62ba2abfc3910e0955f620085eaaaf715e42bd8d04aaf34f8c8479450aa67091ca9955778af215ec53953fda7fa55d62e48642aae70d3c84b5571863e4d8aab7c50b24c706ac945856b29d654ba4fac13f13e9425e84b926306c146b603791acaadb15cc6335301a60217aaab5c1ab0a16525c2b552fd83564bf2a7dc1ab29f555a68ab841aaacf0fe421d550586a60e0ca825033a0661beaab2c0cd09ed558e08c815caac303ec10f955f819a13eaaaec05f12e1) (ReplayFast.packedGroup 6 0x1e8c3a28075000e09da91ec16b26a2112c82f886b002e001491e490d811a2432afdc68d091d57e69508258867b0cf419680d0abef012c04455f581f64452af9c2af073957c609d8518abdf198c2f955ed86124b82758ceb11bee059c77d540181425002ad8d3a72b62382a199c3330d2a1b0aad9c6d30daa047aa96c663292a54b412f833b272617e42f982eb0baa174c02a80a1254256cc0129416abd7175420885f0abd3085c944419f81b2067aaf3c6632a6b1064a9a55e58dae145aaf1c7830e81563e370958eabc3184c36e55df842e070aaeec5750b7d54b633192a104b2174c2f885f304ca094c208952d282d540e20c9502abb7175c12b85f2abb303049d255d78062069ca844fd3a55a065a7dfc1df11793eae09b92a89edb10449a04f698d1a195273ecfbf1fa21c347e94e7583da0e6a735ce6b1f5639f41638f6c9cd739ac16182c91ce939ae73582c51ed15756260859c825b04b40d481c0aba7416430e55d186060c2432a55cf83ee3d82ab2c0bf2ac9573602d85f0a3bf01048ef55cb86a60da2ae4c1e3270704540ad4e9f87de00c26d0d5c51d3e4e0c6d055c782060542ae2d5c31b6205c476855c382ca059c6e3500989664022ae0c63f055556fe1fd848c8e6b1cd41af4383817e0e0aac7c6ef2b1d04d609a8196ab7b54bc2b555bb862a1a92adcc6ed253956de297890cab6b122c94a55b3a0b600c427b80c72aed56c62218e12ab5f3f1c7f4870d1fd556ae28981a92b5656b6aa3856aab5715942b3848f0352416a897d451225e4a720d2c1a50acd56a60d5850b0b3a159a896c6e1225a426aa83c03700ed3fdea838ff6ab37046436e43578892118c6f8435586aa0d5c01855038822540aac4c1eb0331560e26084f6aaef1a9436150338dc240ca42cc2ff10b142a637090a8a75f01949d75503827e4c5aa7fcfc50b623d0298bd31706d60d5401854ad9fce1c347e2545d93ba27142bb89aaa14b140c2c190a4a82f40a4018812f0a314fd6abb8a810b0629d29efca8d279315dc53f475b80ce1d6a089c7d5112d044608881130db929ce3708a72a6ef030c066821ea4b707842ce420d841a505a848c0a1037d241e2e98661056e1954848925b0356241c9f0839ca6e707b41dc526f8f521e32848c5d30cc20adc32a8f292122496e15b85d30cc2196432a84c927ea12328ffc3b523fd42466b281ab120e0e749b991faa0fb068c1ce4f298cc241126b2c0a1067a0b9a693d4ad06cd2d5e108929e96674a2c93c8511091d2c6e5b7853d16a12b2e937890493eb132c23b45eb8dce17aa47cc1a30b3d0d8e12c83630e3e1c2c33488f904b2085ca7f48f984b21c7c38582170a1606aca6293cf037a0d649bb89f486c70d8c56586db0a32145c09e88f91636106c1f793cf2b352c6e1b18acb04b21b6c28b8519026e23e437c93df07260d6409e835b087a103482d848f279e3f7c58d86a709da4a7c7f181b3037205f42548f291d023bec90280db09321e2c40e84e0963718c458d48f9a7be2b2c36d8519027a0d8c28b834d16ae23e420d83ef279e2cca47cc2590db6145c37c8519026e0e4c09e835b06b24a7c20681b32a02416c247925b1e5223e42ac8fde96af4f7c1b18acb0cd21c2c83e8d2696672ccc37d95a311021724a2e88770a0615c45ab4acbab122b2c1b193df04b21c6ca62870b0d4e540c37c85a129fe42441048d652b360e4cac188bd0a321474758843d288e13b477d81b50a1a1f6420a81030b3e3f8c0318e810926416c7eb84a70116036c01e8fdf04420f9c9e484e2ab4f2b542b88ad8991331ac2b88c88ab3718d4acd857115b2517c5db559b95aa517c5d9558995960d8c9ef86350c4e096438d86f9298a1c2ca6094ff16664244a2384ed041235941c995830b3e133c26586c30a323bec37d95a308ee0a3c28086d30dae22042e486231f1a21dc1b88b2aa9832d1c2b88b42a123096410890909637048458d86e10c42091c583857115e52c6e67c85711aa12b2eac4836327be566c3188b1b0b92569437d88811096530428c851d0a02100494292d9048e2b2aa60c63116361be4090813707265302ad2c6e10dce303aa60d4c10c62212c3e495a50802103496c8493048e3f7c583847f15e556967e785e906c9566695681bca98318d431894c128be2f02ac9c6270c622e6aac4c36327be5314693c6311a4d530631a863115c1349e5be8c5b8ae22d8a58ec05f11990d8e9ef825918b61c6c69386db069a1b541ac85190a2e048409b813d08021bfc13683931eea238cac4942f1fbe4f3c1b18b1d048e2e8a1b1c47f16fe0d8c58453cf835615aa693cc5b298a4f7c9e794c12b26096438d94c529fe0844a81820902b61c2c6b283930a3214747ba850d00b6124c20d826d288e08cc2cf84cf1a4d4f3e12c8c5b0e3656649e755a396c256862b88b7aab330964a628d6529ff096438d85bf0b86302c275859ea98b096428581ab20e200bc92d4d65841206cc45e4c5ba7be5664334870b18b6531436d907d0a32145ca60812108023594a4985712b11531612c93df2b3219a4385959b29823594ac994c521220e4cac18f7520e6068ca7f859f019e133c26392671a4d53fe2de8fe929fe1474acfc1c32b3b03c491754ff9eea04f4136802f09265672848c137212214740e192ad29fe48baa62c2110b6e0e4c7f494c50ae2))) (q (ReplayFast.packedGroup 6 0x40bc459857b222e36cc80a8fa31e363a744cc82fd0a5a180c08181d502ce053c11691d4916722843c488b507620324062859d1166017c037806d00d601a480a8fa31e36387c75d90a91122180c25c8427020607540b3880120be054245ac8a102f20ec429c92a9131d22863c483b11142269c6ee88b3a5522512450c1790af63774954856f13811e261d88179255225da1d8c1790762261a37bc6db07350ec60bc86f7131e1bdc4a28ddd019203142ce83b1138215bc0bc43b182f214e40358f1b1b6604dc1d8816b26c90ec637581790a7201b47d1806b1e3601bc80a852d12ca031405e8f61043e06cc1dd8f2f039e04242b781a10f1222443f082fd07611bde06480c52b511ade0bc86d30dee228445986f91bba26e44a286b70f964aa445a81210a7626ac47a89412ae522ce45089d511421b4c4d381790a761f2c46148a18dee22cc45080c9018a16746ee817913721b4c05e87cb1186087cae748a18dee22cc4dc8179018e0314037806d1142269c37a83b90d6e267c4d583a91fde180c7ca48a1916605e445081790af61bdc45989b900de01b437a89ff137a0e447eb86031f1926f60bc857b126a031405e806b043e22d40fb81491da126e60bc89531bba24fc2bd8956916722cc4a288b30aea272249dc573127522ceaac88b2928324fc1d4891a916726e406288b30dee02f410f86df02f2017c06480c50b3a01bc0368069137a15bcad48940937b2244854830103ee3cdc7ac8dc9226612e430193ba916705e436980c9018a16742b7928b116526e637b80bd018a087c37c817901920e4c4ab859d118a07dc7a449b58972088c87446f782f2273437b89778ade271237bc9d9139a25dc0bc86f700de01b4854866b0c3a42a42b789b50ce219e44de89b913bb1c7495749d98dee27560bc8539131e273606480c50b3a2726369928a933301b40358fa306e63c6a4cbc64f091d264e09b8192931f15bc4cb497782f2263c2b98976931f05e42bd89878ae6264a4b2c89106e62c446cf48fd91fa281a4a2c17928ba15ec2bc8996916b23142bd88ae8def278c45a838b0dee230a490c06f00da01ac7858ee10c123c0247ec4db131d1bde4d38931029205e429d86d301920314037806d0b3a283c45086f70c3a19ac5f285032516270245ac9a702f20324062806f00d616744508fd91dfa14a47f448a1941e15ec4d346b7923615ec49a436f82f215cc4c742278ae6261a0bcc9990d6e2764036806902f20dbc47e8921029222d41c282a104c62724113863113a9089e036806906de23f40bc8921029222d41c282a3068a277411383a912890dbe490836f139a05e406480c500de01b41a7861d0cd627742ce822706e62282113c06d06de2734037861d0cd605e435b89d9019203144ee859d2066149c29493671fe2089ca3048a182f2228411389452832044c83a48a180de01b47c3852f1f1d1dee2e9865f082617c21b7c6b713b218bc4b28627139217ec0348029082646ca113c179071622d40a4892082f31adc4ec806f00d605e478785410a7a3b8c372822702420dba113c8b500d601bc77a838511fa24841a7838b128a1adc4b280691b5e276474c836103161f1c76587d101ba0de403e83a5077a1cfc776847521a20a4c2098edb1392088c313827682f33b9c0bc838b070a251449088fd069e089c292836f02420d843e3902f27c627721b7c6b700be25944ec806f00da146495186d30dae2724313861f1399089e7738179070a23f4490834f0716251435b81631dc62764372806b00d236c485592fb044600e41d2919682f33b9c77186b713b201ac03488b50a8205e46d0813f00d601a435b89d9116a15046d88ee31dce05e476880dd2b8a017c37288a111fa40b4856862110fe1b341138039104a01e4299873f0e8612dc4ee90d125da268c819417980d601a46d888b500be228406480c5017a087c1e483bb06fe0f4c78388fd12423bbc1b782fd01be05e474d803700f24aa43a185971e3612dc976417983de04840dc81791ca21dec86493109dcf01ac06480c51df614949ba4ee380da01ac76f8f9d00d601bc0368ee30d6e276437280c9018a0e1449088fd069e0dec3e9873b0f9222241b086fb0242149495485971dcd3e76035806d0d6e276445a85411dc91ade037806d00d6377435b89991f3a3b8c2928ee49f3b37744cc86b700de01b429785271f391ade49086b71bba01bc4cc852f0a4e052445a83911fad1ade6ee80c7018a01ac35b88b512422774b04838f133225141dc852507523c1ab04c6b7116a0e44037806b1de91ade03680692c1223f41c382a104b601b403482a3018e02f4037806b1dea180c4e686f52c0a4f6c38086b7069558264909609071a25140b180bd018a087c490834f018e01ac03489dd07721bb41d4929d1b5a3b243e9817126b55826037806d00d601a41508ef50486277430186ed139a44bc9ed8944ac0f199438e833f0d8149462099250ac0b01bc036861cac0749ac15b949ea4d719849355601882625b28a3c03d228d4ac617a92b0a01315d48044f698cba3da285ec71f217957fe33393f2a74707b49d153c181b24f029f3c71727cd4f9606b93e4abb7199caed537980ca4de286cc06321b1437603190dc9b3b059c6ce49fd8e3e27f2920c1cb24814e560319394a1d3182487489a2abfb115c01d8076a6a3) (q (ReplayFast.packedGroup 6 0x5241d483bf104e1fa2b1ac3150ca9564eac98b8f0c562e4ab19c3c927c158c63fd882aac5f2f94068562d959e109ab15c07b22f345e44cc4763842e16fa00dc763003558a61788276ac4f413c4cc56258b8e51aa7cbc0db133212647cb562383aa571ab10c0f905d557f607095fcac3f12649a2561d8c562a6ab0dca33048e2a72a9cc20f2a714fd6af686bea7bf4fd49ef8a94ac3319842ec8654ac2f0acc1cf51cb8042472ab0ac25f2c27199c2f955ed899e57b2b08c29d053e021c1c94e7583ce39d2b07c0612c1d3e0617d82f705de3e02b07c06300ce36bab06c0df0d5e3f62b05c06101be0bbc05d5609805e009c0109514a28b45148a0511f8dd6447c3895381820607249c055f18cde190aae7c4cf26dd3da62ec8f68ab531a349215573861e57d2aaccfc10c063e0aa68c2fd04f552963018af4a1d7180c17e90eaa91f193c15f4eb789723adaa3cc0d500f1518625f8438904f1f5441383790d9a14d29afd35f262551762dd80fb0b7d478e35091e30d4547ae06b8db923d6080a9f6c03900ed4dbe18a86a08f8307fc3c987c09ba74dbc0bb816b1df536966d2817702d63bba6d2cdd31b5122d66d281771169374e0b68dec9b4b374c0b68da4a77700d404a538d8ae22a229bac10902a14d9e08481a0a6cb131c9c65311898e202a951c3f308354986350861aa28b45141914ec183963b02914c6bb01fa13e28fbc6030e49475e233936aa3ab0f9c2588422a36700d403b51878dce1b945da517d817e033427c51758e3e16fc0c9851903d64caa8a8c4bd12f5421e00f9086a25f07ac0af51178f8621ea874c05b006210441aa50c9811e023472b50ab8bda0d523d5c22505861eaa843c02d083541fe7198e231c5648a4716506d839245d40a74ff582ca38c27ecc2ef064d3e8e7c383731f813d8681f85c29eb31fe43aa4f558cce17c279bc661283d3cbe07981dd043d3bb638b85c29dd703948eb4ee39eaa3fd2693c0f3043d2d6626283f508752bde30093490f4e211c31c4af5a4ae108c579c01315e3006485c4aef888e47da573cedd0ad6159ca9485f4959f51e43434ac18cc64a9247ac65f11e92ace031806506f5234633282e48e531dcc39485052b8d06060c08701821a0572130c26102632bd40988af30c6218ac5768aef0ba21c042fa8243159d1c061308af502622bcc3188f3715d904c6380826115ea2b9c37281311566234456a86350c5e2bb4577953d048642ac5604acf84c22bd4573813115661c043728fbb0c4128564448d9e93130c4c34e48d18e02098457a813115662b0457b909b110221fc3e4902f1ec22b3c1a2871d11a2523c57448d184c22bd4380909b10fe209457386e50b0641ec4488a1507460e2c1ec470195ce098457a853915d6150450a853d15aa23443808af30c6218ac5768aef0ba2104c95185f50a2e04e4a684701810e1c6c276929f1dce16ec23b820b0432132c0688333237d0d9e25484e086ab016c136426195ce09840988ab306aa2bac38b86ff0da61b7c57b8519158204841a78391071a2854567814916b24a721aac26102622acc57b8ac1069e0e441c68a15159e05241d4852c84c31c1c38a8af304c22b54316836684c31c5457990530e0a2bbc36986250a2e104c576413182622bd41c3826115da0d5438a8af30c4a0d9e8298aee86ab04c44c48af484c30e1c13183670daa1b6438087090be504c67978ac11eb22bb4318863515e62b540988d27159e2bdc576824304a2098477188d107522bc450a8087070a0d545758ae71a0714e4930435589da3b9c23b83ed06aa00c4095836895e323446818aeb09da1c6c19986c30d7e0a1c149865d0c3a2bc415f842d28722b9c0188149230e3bdc77f863f1dd53b8e468868d1dda2bc444a884b25b21004a534d2791a20d14a52837f2616077c771868d06a6349a771c3470d8613a406883110c3a11ac151413182622b3c1a9906c82632b040988ee29ddb19aca0c8af69dc72b047718a151f462b9a771ceed1dc53e8e3738541205a21fc41285170a162ba483d8af682633e8c36b86d90da2234420a9387026214627d1c6e71fb23e8c3698ae70a8257c450a4fa3882a2344206835515da2bdc1d4907f0cd61a3457893fd054e3e8c1208f9c9f4723447d1507f8c32186c23386c3051a0d9a7ecd02b10fe40bc7b04fa385023e7681486dc9ec32b9c57b94c327c62bac2ba943a9eb3098c2e885f52a7a2bcc79bc63708262b52797caef0c4e18bc3158aed15aa2bcc1318f0b8cc63bf620985f89ddb1b6c8434ee789da11e2771c13b0a353b7636b85670ad60ff4aa3423f847e1c4a76dc13f255120ee2c681a10f0620ea75dc31705453a762ec861a9d374f6c1c6902705393a6602d8e9e9ca319949414ddd8dda44ba6e4c2f1277536ce376907f21312f9615d82af04b12c46073917c93b3201400d49d580c245424e6c037020a03740d095e300ed101e24b84069393075c29395c6938b12dc9a549c1895614a49a549bd81ee01a40f6918093730c2c068499989620f9c210498f88ce48c24c3c105038e06824bbc5a9039a44c23b3c0370ecd25960e78150928b0f4438549418c9e4fb247ac5d30ca922d60b58edc91673e341b98fc69143037c03c47898bb249aa296c6eb20fe445a1d8c3b1019203142ce817900de01b4035878911421b8445a909b10fe) (ReplayFast.packedGroup 6 0x389c8ce96ab1b155b963fd9037204e38dc2fd9687084d4536256914cadc710f40698e3b1e2603dc7138d8b1c7a5b860bb807cad2b40d4b4a96df895e38eab4ac2f5087a168481a8e3b0d5a138cb4a8686adbb07b432791d0acff38c41448e2882a701a43cf87a321fe417c0a9815106e64ae47188e33052e079495d8e2901a238b4183967eadb75a5c71456d9802e00640a8877504ed5b5e400880320be42fcb6ac151002a09dab69c06901ea0342b68c1cb05e62112b67c08f05f243da0c2c1851c615b3605680b7095612a425684af1c6e38e471f8e4116b257b410c8e2ea2e70bc417b8e2f22e638b295bc3f52075455e8ab92b6ad9707ac0ad56c98c06108ab55d6b31c5e039c01c80790e7e1fecb468e41099e132471f8e392d562662b63c0f31e26362cb598039264d5b1601c924ead87058471156c1895e3902a39d1fb28e526f625b89bd1c7d5afe00a8274ad7b14a471e56b5ad5638fa993c0e100f1063e0c78e30a2db03ccb5980690956019cb5e801300320f9c71c96bf2d6a132499386031c560c4c06881c503c2077c71f8e330b4e45b4b5d532781e65acc03484ab084e14a42928e231c7e07740c195c9264e57b48fd8e25062638bc71981d11c56039c9a756bdad7a5afe720968b2d755af607996b309565ad421184210c0614a42928e2b1c4638fc18981dd099e4c9ab5ac0f32d6601a4255880321e642fc40b96bd2d7238bcb5a96b6ad7b43cc40b96b30956133c71f85a72d6e5aee71796b9853238c2b5bc0e70d5e138ab5ac5a71c7e078406882ed061e0c4c7168e2b0456180c13b56b3888e38f2b58c30f09925abe32786a4ad5b0b0c192546f8bfe38d4b1f8443256651bc31c56ab8a4a38f29d5c08f27555aa630484b921e61e8421196a78032268ab52c0e705fe112c75b56a3a2a238d2b50c06901ee47ea4dec4ab137a38ea887c56320dd211e1d186ab0c020bc48f38685097212bc25d84b51c6e38ec71f8e3903da211c003822b1c5a0c344de8d8b00f21d1c3e1910f0771211e1fa86ab0c020bc413b88472076362a423c7a7108e18ec857889d0fde1e843df832707821e9c86888470e7e18ec03e817711215a7e35586012d365a76047808d1c5a0e5c712569b85e2019485c875f216a08841158841058238b434383970c7a0e5483856698c024314b345699898a01bc355860105e24aec71690db0f4e2124343863d28715a5e14b8e30ad231aac30080b7038a0bc471d968b1c6e01bc26283f520925a5c7199691257638b486d87a710921a1c31e848ead2f07640e88e3f0ac63892b4ac84110355a4671d83170d560714178826f2d2238940e381cf1c4e388c0af80f3030a0a8ab48c601016e158c71f83971c5a436c3d3881d1092138c2bf868aa18b000c00890c4843317ec0f084cb00de185471582f12d2249240688e3b01e6362c23189451c72086482c4945812212a43ab421981e60784265859d08f208640af8944ad23185471582f10bf60c3c34c8e2d011e08acb4890b8ad2738ec25490591c715a460f084cb0b3a16d471d84a9287238e24a2c3ed0c2a551c31e864f0c9241fc0f08315128a0ee28b2ce23249645928f8c68723e209dab45c5ff08921ab407384ab2d22108c879968aad231ab4073844909565a44b45c8172d155a4600c80090d5a0bd40739691064a0b042ff844909561d0c3d0807904ee362c715828b1c520b0c71690790c7a48e440388132d155a462ff844905ea1ab407384ab0f7e1eec3e290f3100e2074959842724721a2c27183e107ce15ec31e8e392a8e38fab46ce2f05ea039c2258eb71c565a34b47c2891c615a36717844b0d5a12ac0738e29007201e43a4881d2d172c442b984e2ad13113471e5687889e38f2326c4b90c9a3902b42c1c52d06389c0c2815ead07071c9568e24acff59fc71756818d521aac71d8e2f060e21b2b3fc22525a959f687287c1877a072c3e0567b85ba5672b3cc0a1038511162228e0b08964012222c43f088a386ab3bc69d0549442e7a38dc102de3b1a76cd02b17f93a560b7817502ee3a52724c0dd2215391672282c705863922722ce45058a3b6275cd6771d72126c71d5677893e125c71c5675887646fcb39c3f70a2d46ee07091bb06cd59c61f192b2acdf07242948152acdb12ac2d8844709c5217e06a885eacd7125c1b3863f102a20242414367892e0d9ab34c2ff0ead43c60e7905f0f0e1e4c0a890f10341599e070846109c6452c03b415782ae047ab32d12509c1598e73a94aa8d130bec3444e9d8dea1a3474e56618ffe4e54b2fc017084159761cf81e50731596e5938ac5048e2fb2b2cd11d078150c62ec9430acaf03dcafb56558e2a1b12b29c65d1341594664d857318e15536375954cac9f1154807564d84a64f42b25c65d254159260b08192ac8f090c9c956458db614629afd35f27c53a8e16382c51d45590e19d86c0ab8b1b5436c86189d5b059c7564e178a0651aa6e7c1752b8936463018e169b1f198c9414d8d9b1e373c6c682c31b21373e16282c71b9d4f4e36a93d2ac830b0c717563f9c5217a471a5177875237ba6f0c22305fa42e243ac8751b9b45dc9f44d8f9b1e37341648de0a203440486d563d8cca2682b1dc50308fe309c42e8640ac7300c40d89508a3cb174c01682b706b649ac8f2839f099206c424653fb8cce10649fd56378dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x78471193cba796389aa47c1ed1c7e4b2e259913b96b238e2872d24b1b15160623196fc86475bccb7a96f106460e9607180df06fb389c8b68d8a86475c1c0e280cb1c620a441448d8b1c520184b8296f90e8e38fc3e1837d1c660bcc9778e390646388c0ee8e27077a4934872946f1c5a0b047208237291d0c8e718829106fa38cc1798d8b2e0a1d1c3e196f91c7e1d0c03082891c525c1c3c0876f22765bb47208e2703b60e9495c83231b260b0c71b90371c590df6b83876f038a07a40f285b31c464ae471b913b02a239041be92ca874b07140ee81db03be434c7118e25257238cc1d28151011a06842c090f68b6707140f481e503da388c95c85b31c7d5c1e39f97052de551be17a946eae0b5bc406f970380fa5c062328e3cadff01d403d80e108ba114471d8e350b3238da869c1dd03b6388c8698e24a1db077c0f481e51c4e43b471156fd895a2752b7dc779100a109ab7cc1ed03c25bb471356f79c7a5bd46c581c522da389c0b685a91c4638c40f18291053238947158e2f011a01941de80e32da21e340ff56f59c7a492c0bb81dd1c4d5a662978426a27744ec0ef8e272d3205acb79d13d1b1544ee89e8d8b2276023471281db1c4e05acb76513b9b1638cc18081c5227605ac7188e27051a0a240f08e2f1c5238fc06f86ab007212ec386933313aa2104228845d08c61a2c71b8e351c7617ec2cc513b9b1638cc18096ed1c4e076c0f08e251c7e12ecb7980391c520a1c89d80df1c5d5bce0f08e3f09760c0403181c521ae037cb78d6cf1c5d5a6689e81ed1c7e12ec0f28e251b160374b4c890caddb5b3cb7650eda1da3892b76d6ed1c82032c71791459b1638cc1de82f301ba5a3c7148039228a0b041618e2d046e40dc81382bf1c6e17ec327924f1c715bb66c580dd1c665b3c71786ab10f61efcb478743228238a2b67c28d1c6151be3558326a27702340e2946f22755a6606680bf018a362c05582fb06020bd47168e331c5e4c7c0f481e503da389c71192b91c7e05ac1438e29007201d439f876f10d751cc435490d921a51ce2938e3ca35f01bc06892bb05da0c441838e2d1c5638bc11591af04ee1e9c42491e70c7e5a6471c457f85fe129c26584bf098a1a2c71f8e3b1c72118c07089450afe138a1bec2371c5a08c471480272d9e18541be94731c6d5b3e017959b2d7a38dab20c6152b37133421d523d88a202e405582ed00da0f9cacd85fb204e0a1434e8e2d005638a417780391c5e01e439f87fb08425904711852f247a47ec71f564183d20582acdc0ab249e51be01c967ea76b136c0fd53a981f21af296ec4a907ca120a924ce3507c651ba8d1c28f2d1638ba8b6c18f227b0a44718418f831e38f23bac6af06cd063eacd8e2b01e601a4b678e3508b244f471d84c322da38dc1f1818f1c5a4c7c1878e3324921af471f8e23096e0dcc875418f9c5645b471b86032b3644f471d96cf1c6a116407980690eea032c18a8e33031e468c0af8e22a3470dcc85b87a7100a14a49da516da27a38ec23592dc8eeb38ac11582f7054e130cafa92490d7a1dd289ed6cf2b3638ac079806922da38dc26691a31c5a0bdc11593a901a21af40f0877583be076c7118e3f1c66389483f852706e61dd431e913ca753566c71583091c5e039c357969704560bdc71a8e292c7e011c16196ad2752092a96ece2b2b36468c716822b2d9e03cc0c792dd011238a4b1f802300664cf42fd90db0f3e1e5c718824b05325902acdd59b2d9f063c71e804f01e6022481f84691c7645b471b559b9c56390471a959b1c7a1164b4b93beab371aacb5d53bf9c5258fc57b53a1887a117421a83ed1c69468e26680f300d24c7c1878e3301a21af417e81e103b6388c71f83732572468c3bb90bf277e5b6a8d1d1a31c7946be30186011c6e46bc720536d861638b404783051c5e0c4c720806305da033c06580e7095e1ab43b0875910921e0c343868b0c7e1c3471c8e3f0b3e15442b18e252572068213ec1d500c60dcc9b690f722121e8400a827ca6db003c008936ca69f023c115934ea66b0bb418283071c5638cc11583730eeb09f43ba9334a2ab1ab48aa4859896a21623e2d6e904010df630a8e3701a6030c05f80c106fa362c07b80f32da638ec7138e2f0d5e0bbc16183250f8a2074b368e3c86fb089412186151c6e17ec06980c30072114403c924f0e7e1d0471c87a906fa1e5c71782c3256a092c31e897b2c7d0df607e8e3b06fa12ac2578e370c2a39021bec0f91c4e03f471d80d3018602fc01c85fb011e4e8471b844b06fa4c9c3a287932d9e02d417c82fb1c66390430686132b36388c0b5852f1c7e4f842ce83bb0b420802acdc161022e566ab67c06111162114b41d6831c454e8607c8e2701fa38ec01c8463264e17ec39f874921a22074b678e2b0c2a390435493a11c795b3e11282f704ed48f607e8e3b2de2034c07a8d8b01fa38ec07c8e272dda38ac060923d1c6e5bcc142523d81f2389c07a8d8b02d60724047806101fa38ec06980c3017e112c91e852f27da38fc39f87490e86211440e96cf05f638cc72091e90d4e45ae8b5859cade700bc061843aade312a425596ef9c722d6471b56ed811e05ac0e482f711164e4425684af1c6238cc71f8e412dd70f1c9f056e982c605acb73c15b1c454b5617792d4ad5714bcb61519d83ae074c0e68e231c4a) (ReplayFast.packedGroup 6 0x1a9c35684231c46149472085fb1c7e1a7c8f48e2d1c66023c0e583bd2da21e341008163225d3ae61fa84c500de10f42d884d102a611e4b5b84af1c8250e4acd8699010a03424b4c37d09a238e475c84a909bd25962668153121b0c24b6941879c56088c71b89a30f4e201448696b502c6061c71d8e3d06fa38ac71b822313461e9c40e916d1c4e1aa4b36490d89721824b44842690f30c2488a483181ba16ce0bb807689a719ac20e861c880f1e9c86888050e7e108c004807a86470becae041879c7a03dc260818f1c6e45b4713806902a6113406896b91c5e038c0c396a106260c3c7198e2b1c5a072c1de860321b61e8c3d087930f7e08047ec85a10d4e13f20c3ce371c8217fc717806901ee054c06882ed030e26e414582831c5a0b8c71482c315b9061e71b8e410bfe12e48b68e271c5e038c715861d2d2e2bd452d829d0392061c7114273a72a10820c7d1e107da4d020a9c1c5064638ac0a98e3b06fa063c2038d8b22da389c2d98e3f03d607b40f38e231c66389495c82fd06e6023441890dd09a609ca418c5b31c7e07ac71184071b161eee8b688311c4d16ce2038d8b031e10f40a98e3b017e16cc0b18089009e115471a45b382a638ec2038d8b22da389c2d584ad06fa0c8c7158065038a16cc71181e903c638cc71282fd011a02ec3c98969040116ce0a98e3b095a063c21e85b31c6e03343dd81e51c6621e42fd84388f77101c6c583231c561eec17896ba8f7738940a98e3b095a0df44864407831e054c71d827d88c238f20c7c1531c760df40c784ad1c7e09f49e58d8a84fb38f41918e2b02a638ec0c784ad1c7e07b471981eb1c460dcc0f08e2703ce4ae41be85b102da09ce4b4906c831f054c71d81c5031e389c1398e3303d207940f68e23257238fc2d588311c7a149c3dd815084e7054c71d837d04e6101c6c5827d031e389c1918e2b00ca071417e80bb0f2621e471181eb1c7e16ac4b4896504014106011808892d30ef4b5d496583d65bdc71f4879864638ac0a98e3b06fa09f40e282fd231120c60b68e3c84fb054c71d837d064638ac04680b11c4a078c0f281e71c4638cc71f947304f9101e0c78e2702a638ec1be83231c56101c0468003001e38940f181e51c4638cc0b593b92469101e0c78e2702a638ec1be8273064638ac0e293cb0eae38fc17e8e3303d20794b768e231c4a4ae403e90f10e89063e0a98e3b06fa09cc1918e2b038a063c0ed81df1b163894719808d05fa1d5a1bec0e101ca0df2139c5fb0b6638dc0a98e3b064638ac06680cb04e6362c8b68e2710f211a471a8e3d0c0216c472088310b6638dc5ac81531c760c8c7158065038a032c71c8eb907ca137c40b881510261fd44048845080e120c17b82f11c5218f47168e2f04660b4c15f48798b6638dc066843884e721e41918e2b05fa09cc71996ed2de643b243cce3d2dea2594001948e9063023c0488e2d2d5e38e22d9c8310b6521ae21f91f48b67054c71d85b31c46077471381eb1c7e16ac71e85bd088e149463a483182a638ec25585b31c46078c712808d038a0c8c715806503ba389c07281e91c660bf487b90f303d638fc06680cb087a45343538e3d0a4a109c97985fb0d4639022d9ce3d02a638ec25583231c5614a42d98e27031e076c0ef8d8b1c4a38cc07088788b6714a40a98e3b088e16c40b685b30f771de4418854a8b6705b41918e2b2cde16cc903415382a638bc43596b91b15054e4358d8b22da389c1918e2b038a0bc40718153087a11ac2368e3d1c6e38d430183e315ea4b2c25b87a71c7e20140f584250a52388a0a9d17d10d6362c8b68e2701c60c8c71582f100ca071405f86a72d2e38a4869822302a640fc044963f2a76008c4b494d10f7e1eec3d0884504ee4b2c2fd90411c6d5346713887b1c6607940dd4153864638ac4358d8b2d2e38a41118317053a45b471380e305e201940e280cd017e058c0c38e3d1c4653443df887b1c6607940f68e251c7e023429390f702a64b2c25982771c6e38e42fd89b6a9a30c8c71582f1019a1e8413b85fb0c0644ae21c8e36a1a7434c71e844d26d638da869ce3508b238f2435c3231c5621ac06e8e2703ba076c0ef8e231c4a38cc1b996f521a644ac3bb905f000e42fc3a296ff0bf65342875c6b909f909e61b9860308a214bc875801904f121ae43583231c560714b348e370c06114457a82fd1c665bb42d996f3a18e01f2b34d6f52cd15bb60ef81e91c4e05ac7115669acd238e4048886b1c7a25961918e2b279638fc232807d0e7e1d0c3b792ed1c6607a40f28e231c4a149c95c8964acd30c8c715886b038a416421e84671c6a00ecafd8e41291e0bdc716864f2871523eb7a83231c5601940e290d7011a38940f181e5291d57ee17f966890d7033405f80ad2dda39049e58e3f096e12cc71b8e3907ea21ac21e89b72bf613e2435d6ed1c8202b49e58e3f096e38dc435873f2dea01f29e5c3231c5607140f581ed03c2388c9e58e32addb02b405c83231c56071425d8e3f03d607b4a47d1651c654b2e05c83231c56180c25b827b1c7e07ac0f68e23240f0dcc719486ba1a21e043b780b9064638ac96585fb21b609dc13d8e2d002a481c71183731c66077c0f68e2710d638fa903c1c5019a078c0f58e251c7e12cc71c83f50c9e481c24a52cb815a0c8c71581c5291e38cc9658e3f03d6)) (q (ReplayFast.packedGroup 6 0x134c08a8e25011a15b471f84bb0e56362c30083a50c711d5e1d286090c734df4b6d456d874a0554016801f0056054c2b684af097212d46e68e3b1c6e38e42fd91db131e4adc21e8e351b161aac92293bf0e8e1f0c41f83250c720b042f1815f1c620e14136456d80ca0e942698117022a389404681550ebe1f0c85f856d1c661cac6c5916d1c4e1aac43d472b89a6019408a8e25011a055487b8117019e00b43958e372d0e5aa2395c43b086617ec352c43d0ead15b606780c1061a38b411589a3065e38da269c117019e030408a8e2502aa009405480b703a6071c0e88e3f1c4e38cc8fd916d062239046c58e2b065e38dc24ad6871d6d0cbe0a991ae822f00b40128153065e38ac26980d101a6045c720856d1c721ef471b84951c4e03ec9d48e2f0d4a10cc21e96908d4b00940a984d301a212547138f13022e39049d48e2f0d5a12bc069872b1c660cbc71581151c4a02348c4969a892b1ef471b856d1c72045c720802502a6134c06880d3005a462424a84bb095e41b43528e3f1c7638bc31e91db2d2a13c497b5189822e390419786011c55125608a8e25038e0cbc71581171c8218041978e2b00ca0454712808d02aa00940a984d301a2034c3af884101761e1c3de8e370ada38e408b8e410e5638cc080802d0342154424a863d2d021a1a3dec1171c8200940a984d301a2034c1978e2b022a38940aa860909721ef471381c723451ef6069916d1e265acc75b8d8a8adb045c72084b508f600940a984d301a2034c1978e2b022a389408c8155020215b48e88e3e822f134c90386a30d4e054c08a81170e5638cc972934b1c72009406880d31c4a0554080839f07720eec19a8e2f064e1ef43c193e92311481e08a811702324b949a58e390bf648ac9038e36a697193c1cf52e589a61cac7198119022e00b4add85fb245638dc903848f1c71481e012815309a60344069832f1c56045471281550962468c0e38e2722da3c4cb5987251b15468eb448af48adb019404681d301761e1c9f444d3a3460cbc71581151c4a04641be8ff51c76390425f84c1097a38dc71f856d1c7218242ad8e3d0a4a134c68051a3a3465a1471851a3894e0cbc7158065022a3894046815501761d7c87b8787217e43cc8d18e41240e131425e8e371c761824b5384a72d66108a903c1151c4a02340aa84a7065e38ac03280bb0f0e468c72090f721e6040471c93e91c7e132c71b860907ce5a2421151a38202133c26491f49feb00940a980d306fa03442618e3a95e32bc42144f9da09238e26e6c4b9096a5bba395c1150746045c1cd46a5805a129c24746178972468c6c5844b0bfe1caa197c119022e00ac142832f1c6e183e30786170db90cbe08c811700560a143068e410bf604547128155083a0cbc89e8d8b1b9a1a940e98e3f098e130471c8e3b25ca5a326e6c4b902020df471d84bd098238e471f83e708a2373421146a58c1a44f46c58e41097217ec04686a4865f046408b802b050a1834720802502a603441978d8b234603dc71d432f804a054c06880d30232045c01582850c1a390425c85fb022a38940468155065e1a96b43872a865f00940a980d103a6071c71f8e271e264b84b46415580560bb419792071c820a140aa8e23022e0464306415585da00940a986a5240e3904015832f050a1a5c068868d0bf63e7471b80b9016a04049a581551fea362c2289395029205ac2138e311c4e201414487492d8e38a29cad6bd02a13fd68b68291051e03dc04280831c4e38bc71d8ff50d5e112452f4155ad7a05529a5c2ed004a054c35292071c8200ac19782850d2e03442fd8f9d1c6e02e4055877920be20143a292f308925af421352f39c763c4c07b8e271b1605ac228807ca5cb38dc14282870bf652f471496c51b154b2e0169640a40f481c19752b9804a03dc8c24f9d8d4a0cbc176802d003e009401582850bb2185ca808f9c8d4b0cbc3528e41240f0bd4b7851f59c7e45ce9f48e388d4b0cbc176802b050a1a942668e37099238e41f384cf1c7e130c71d832f01720404016801f004a17ec22484230ffa1e0ca8093e90c1a047471246a585da0094197802d003e54048b986a50c1b1834af05173805a0cbc176810102a60464289811d1c4612547128e390d4a17ec30a8e3710ea12162cf8e3e865f0bb4012802b02a638ac17f82f105ee39047178e2d22e6121415f832f0d41121671582f71c5a0bf4719839722e60bfc7208153090a462671f880dadba144c2cf44859c560bdc71682ff1c82193c71c863d05fa38cc1cb8e2505e238bc0a982ed22e65b4c6c5802525ca389c05c8101005a156c9f487850f161d0c406848500120f9c71b94f31c7a10f441851739c560bfc72084c91c72133471b83e7099e38fc01290f11c760bdc71682fd1c6602e408083971c4a4fa43c290f32d665b22878c2ff1c82054c2619172a1db07348a6457f8c020bfc13b87a7103a21242bf50d38056054cb6185fb21a60a0471550d3a1a60df4110802702a60bfc876808f012238b471c83030466131471496d301a2362c07c8e2704ee05ac868873f228143b617f84af06fa088485c50d3804e075c0e481d51c7e389c71984cb25c941b625784b91c7621b471b48658bf618544328e369fb30a1c714469f895e0c0487b4201900a38d421e85b106fa3ae471b8067095659b41f189c12696) (q (ReplayFast.packedGroup 6 0x388c0e7808d023638dc03181550956185c3af87611c821f0c40284490d5e5a641938e3f07764f8210cc11b022e3fd408e4201823638dc08b8e23011a073c08081552d7a442208fc19d023638dc08b8e23004a054c08e8313023e129c25580d11c763c4c07e80f71c4e38bc6c581a982d6451208fc1170236067408e83131fea17ec08b8e23039e023408d8e3702aa38c414891491b150476ad995c50c321b5c08f411b822e388c0318155040208642fd81a9076638ac30a8e410236389404681cf023a1d7c3e188410c1e38ccb678e2f0d5651bc308c3a90d15183e08b8e2300c606a410c83b31c56046c71281cf02aa023408e875f10821d643c186151c8217ec080802d003e00940a996812a02183c28981a10d0e1cac31e906f0b3e47d208ec219076638ac141802502a6034c1be80d1097e38ea08dc11b023a183a1d9c3b31b1608642fd8201022e388c1b986111c6602a40e781471c4a0e5c71690db21a21cfcb814611822e388c10083731c66055410c85fb0352182c0a98e310c2238bc352c3c70771184610c8611099a05541d281a90bf60ecc6c593ab1c5a045c711820106e638cc01683971c4a10cc04686a48c230e940d481171c4608041b98e332d3e3902305c307061a38bc71683a527550ece10081171c461f843ef8153043206a408b8e2322da389c0e483b3257238ec1be85fb1c620a6414b8e2f1c524df4b4f808d1c823894308860b0ef90ece2fd830705060c347178e2b1c5a0e949a741a98352362c10081171c460ecc3f0ce3306e61f7e89e8e2a876706a46c584a7005a00940a983b301a20c54720903b2dbd0ece04280f72d2506a608b924b035202b4b8141a980e2129c10081171c46009439f90d1035238ec25784ad2d9a390471f83b31c560dcc3ef8e331c625bac07f41a9805a129c08080b7022e388c39f876f02a210cc0a98e3d0a4e38fc0d484ef1bc506a639f90d1015a129c012815301a21f7c7158311137238cc0d48e2c8fbf08642fd8201022e388c012815306e6436c71992bb1c590866016821908751ef601d91bb266238e23bbd6f302a115861cb8e2c8433045c71181550202129c26584c5097e38fc71c8e3b03ae02441be82190ffe10d62b08e228433045c71184cb28e638fa100c1171c4605540808201094e132c26284bf1c7e38e471d81d701220df4a399108840300b42198117087a086482f87450402362c3bb8e2b086a38bc92583a500f91e96233924b227238d21d9c4af076510d60a98435060a41b41d947778402362c10c905f0e8a1ddc85f843d02aa1eec3d28e2f015a10d2100c2190ef2207421e916d08d611a47138e3b1c6a38f42d88969040238bc21a89652d811e9621e81550f4a01e23ddc8a10f4b001c13a4219887a045c711802d02a61eec71987a5015202dc0eb81c9039e38fc7138e250236047410c8e2b08761ef49158f130fbb46bc72047bd886a38bc0aa802d02a610ec2fd922b04f639043d386ad103a45aa10cc31104311e9608b8e2302021e923ddc1171c4604040ea87a5829e15863dd90e4886b045c711806302aa0404016856106120c1418383031c8238ac7198e2d03aa023c21a90f706fa38ec2198601265e42fc23587771b16492c91a4561822e388c0aa8101004a054c068886d2da6034c07c8e3b1b16389c0b581c9029e437482f80030e8a09f403b4219804a054c06881171c4600b40eb81c9039e38fc7138e250ac2046c3de41a9835238bc10c856dad9e38aa1d9d2cb1c81086608b8e2303aa023c031815506e6086425384cb099a02ec71f8e410fbe454a10cc1171c460dcc11581a91c5e0754047806302aa00b40128153086a1eb43ee90f7055a0ecc33e8e41061225940688d8b01f2389c0b587a48353045c71181d5011e018c0aa802d043238942b68e3910b238ac1b987e1086a1f7487b9247095212cc7138e3b1c7e06a482147e1894e132c26692f91c7e1f8472048598432389408e811b0056183c42c80cf05091f863f0915290b30864712811b023a183c016843a8adb0864712811d023600b4262856d1c561ef6307843a8adb131410c8e25022e388c0ea808f00c60554080802d04560dcc21a87ad0fba43dc15683b30c7a443c85b8e3f0f46162482f9328886b1e848de932e8433045c71181d507460a9c080856d034215443958435043238e4837863d20fd086608081171c4607542b681a102aa023c2a8872b086a38ac1b990d91c7e00b421d85fb10b24cbc72087a304321f7c9238e268e57132c2628e3f0ab638e221ac08f02aa045c71181d500c61cac97c8841005a1ef472084350bf6412471c86ab0c7e1a1a21ac1171c460754031815521ee1d0c0168435087a38c414882891b16406c714472b805a129c39587bd8c2a10ea395ce41096a3e722b6c1171c460754047806302aa1e143c387430176134c715856d062639042578e3b094e045c016903b0866362c21e8639a49601f22b6c4a7005a00940a980d10876185472084af2dc610ca269c7850f4208ac1d0c37304e9045e08b84d31c820c3c18a81150741134e08b84d31c5e045418383030741134e2b68e3709a638ac08b80cf005a0a0c21d456d89a638ac2b68d8b00c204547128117062238cc1858e2d074a040425c90ce8adb045c2698e2b06220c2c7168e3322da389c1de83a50f560a2c71444d3874a) (ReplayFast.packedGroup 6 0x4b5c01983ed20b5166eb6784cb1c5e10ec1f68e3500760fd471c8e3d08c21abc8dd4485804a054c29496c287670e9401281530e860ecc03e43ab9c4607548b241858ba617da055c0dd030a389a002c3a51c5e0df471d815300e2101c4368e371c465af49258e23074a38bc1be8e3b02a601c4203886d1c6e114405680a90156001471f918300da38ac30196d92dae108a002d24b1c460e94717837d1c76054c038840710da38dc22880ad000a0eacb4c806d0c0638aa002c4511002201482f87491b26001403d44079b160e9471780ad004a054c1848305060639047158e2d0c02436c2428e3708a20ecc20344859b1603747138485030b0614269c02502a6056a242ce2324960e9471783051c560c1c71983730612390430083031c5a436c868873f0f46417c1be8e3b0152053c002807b087a11749b58e348757054c069837d1c760e9471788791c8221b40688e37097a08641f38e3884331144959420182a601b44dc8e2d0e8e1f0c39f880700c203448b78313062238bc7208e33074a1aac25a925528de0eac344415988ce38d46c5806100de00940a98e2b21e2080471c82191c82055471782a3248a1cfc86884851c66134c71395731c5a42dc1b981591c45134e1d2802502a6072c0b09164890b054c03781551c5e0e9425f83152bea034481a8e2709e209ec97b8e3e84f707349774219840238e40378e2b21e2362c21e84bf09a2054c25a821901a2034c78995fb1c4e0724b4142199c56180425a8d8b02a603048d78e33043238b41818e2f05460e94afd81d52d0a388a10cc22b21b618fc86f420180de38ac8788d8b08ce38d401d843d004a054c23d82011c82180410c827b1c5e0c0c71690db21a21cfc03d83b382c6056c925427b9c5618046c58317074a4914355829f0e7e1d1c12190d1100e1f0c86d827704f651bc1928e2d045e0c341688e330f620ea43f186470d0908662338e35007610f425f806f09a2054c068886d01a63c4c717943900f2389c355863d0e7e1d1c40387c3108e21ec719420187ea01bc2338e351b1612fc0a981551c5e491439f90d10402034427894390c9e38b486d85fb0d4508066c584671c6a054c03781551c5e491439f90d1061e38b486d85fb2b35055607e8878823f389c6c5816b023e05547178e31090a02b405b806d03534e44715411f82a6047c184918282ab05ac05680b7004a054c0368e2b278a017c719807d27c21d141dd87930f8a16840aa411f9c4e362c71782011c5608646c5811f035108667138d8b040238ac08f82192552166a10cce271b1605ac0a18153206a497c71e819323d2185471b84510a522952100c11f02d602b405b80b9004a054c9e28e3327c20eec0aa85a124be1f148f487930bf64d420aac4a70b39047e18983151c564f14719411d898e158c246411b8e1a26b2012c025034e389208bc60924ae2bcc2144025823638dc08b8e2300c6055404681cf023a38ac08f8e2f04020e942fd80251c7e14bc25b8761100a2bc2012c11f0402047408b819d2b66046c71b8025096238e4326861e804b047c7178219004a054c1d283b301a2045c71181cf011a018c0aa81010eb21e0c0d085510705047e08f8e41023a38ac08b8e23039e023408d8e3702aa0404012815306123fd41d980d12da603e407e8d8b1c4e38ec0b584ab1c6256dc86e8e3f06e61216b758e328767047c72081171c46073c046811b1c6e018c0aa84a70992133c26187611c7238fc71d88050765080608f8e41022e388c0e7808d023638dc03181551c5e0e942428761100a080426484cf098638e471f8e3b07670f9c29796b3084108060ce802d003e00941d981171c46054c0ce811f1c8238bc10c8201023a38ac1b98e3309a638fc01280d1074a073c0aa808d00c612143ac878302024ce4327917289a70094068802d003e4ce4a80880d073d12167178219023e39040ce811b1c6e00b400f802502a6129c25880d11c724ce432783b3aa020e7a100ce2f04320474715811b1c6e045c711802502a60ecc7198201094e12ac4de80d11e26362c4348e26840338bc1d28200876708641d2811d1c56080408d8e37022e388c0128153094e12ac0688e3b01ee3c4c6c593c51c4d08661d2811f1c82047471581171c46073c08d8e3702aa04040a980cf062a0c3c7198e2d06e6134c10081a1096e1544242411f823a38ac08b8e23039e046c71b81550c1212e410c83b31c5e0e9408f83730c1638ca1d9c219023638dc08e8e2b0c12045c71183031c5a5af499a4219823638dc08e8e2b0c12045c7118101004a054c10c80d306fa034471d84c1097a38fc43a8e388433046c71b84b9023a38ac30481171c46073c046806302aa1d7c3b090bf100a047c10c8e2f0eae268c6c58019000e10a40a490d68433045c711811d1c5638c408d8e370972073c0aa808d00c61d7c85f860905264d24714411f823638dc25c81171c46073c0aa808d023a38ac3048892823b00ac08e811f074a38bc1828284823f047410c81171c46073c046811b1c6e055408f8e411c620a446c585ff2291047e08e802b023d086608d8e37005612e4720811f86260a1208ec19d022e046c08e83b31c76067408f83110432045c71181cf023638dc080802502a6130cafa80d11c4e4bcc07b873f1b161dbc0b5939487675b3c717819d023e0c4410c85fb022e)))) (q (q (ReplayFast.packedGroup 6 0x43dc9d587430bf649142cc8e3486170ca408b8e3700de12fc0a980d1062a0c2a197c287000a063c71582f1030e362c1d28061004a054c85c8893000e0dcc86b84311c450c2e71984bf02a607640e58e3f0616389a194c18f02a6001472083291c6638ac17881871b160e94012816107550ca608b8e37097e0cbc143c1171c6e01bc002818f1c560bc40c38d8b074a054c25382010756492c71992bb1c5a0a1c71d832906fa39042cc8e35007601d439f90d10c02436a143c2871c7e00140c78e2b05e20e940c38d8b04020eac71981171c6e01bc25791fb1c810df60a981171c6e01bc1948e41096a38e42538005031e38ac17883a5030e362c10083ab1c664aec71685fb21b64164868873f0f490ca61438e3f000a063c71582f1074a061c6c58201075638cc08b8e3700de47ea143c005031e38ac17883a5030e362c10083ab1c66045c71b806f02a612b425d84b31c76390471c831521c50806012815302c1045e0128153040202dc0b081168403063c7158603000a0bc40c38d8b074a5a1c3924147804a054c0b181472dcd045e1008e3b000a063c71582f1030e362c1d281531c46045c2fd82871c82130c39584b71c7e047c185c5b50b390a1e0c38d8b000a063c71582f1074a125208bce23000a063c71582f1030e362c1d28061050e390430484b9022e0d0485c8893108a001c0a493c2850f388c1008e3b000a063c71582f1030e362c1d281530c0611441a08dc9111e223471c8e3f023e0a1c71690db21a21cfc31c4287aae6193c0149546840300140c78e2b05e2061c6c583a5089612ac8fb418f800a0c5c0c38d8b050e0c4c72083291c76063cb468e36831f063c1438005065238ec1858e2d05da0e940c38d8b08c60df41418e29136e08020c7c2870626390400283291c761ab4257830b1c5a023c1888e3305da01b41d281871b1600940a9843d06fa38a4118968b1c6e063c71f859b0bf6058471181d526d9063e0c38d8b00c200940ec8581108a00cc409818e86fb00e4161822522be01e2194c287061638b41898e41000a0e940c38d8b0d565a3c714910706fa18f431f87bf1c721d0c8a892451c6908061188005030e362c143830b1c5a0c4c72082ed019e01b40128e390c7e08049228e3500b600c41f683f31c6e196c22885ff0506329a143c06d02a60a1c71d90e31c72101c1948e36880f0a1c71d806d02a64612194c2871c7601b40a98329230238fa194c2871c7601b400281871b16054c06884c31c8217fc17a888f060b0c14718428780da001418b815301a20a1c3078e372d16185c1424287830e362c00283a5004a054c1948e370c2a132c2628e411c7e38e41408161050e182a194c5fb094e061c6c58463000a1abc1d281532d16390426784c90d2e38fc71c9159100643cc40287c3102e1d24b5b887d00fa16847138163043e0eecb0683291c5a0b0483c432585820c921bec2ef2d590c16b42828783ae388a002c0051c5d02ae225932680f75ba471340058ada00140a986010c06390471b830923590016718807b000a031c0a986a4800b061c6c5806d1c5601ac0028e3305fa0eaa03dc6851c82061c6c5815300f638ac05590e101a238b420390db21a21cfc26981872e02362a03dc5610d0a39040c38d8b004a054c8b783051c6e11441be8e3b097a38e41f38219100a1d241438e29007215fc03d80050863058c0ad437d86fa15fc7ec4305894e0c14012815310da132c2188e3b1c7e1d5c01990d320b51d5e0c38d8b060a054c4368e3b08c61aa41be93270e92207427185a71c7915862b0856c8aff061c6c584510072129c0128153249e01e471c873f098e1fec71f96ab084d15863428e41030e362c0a982ff015643840688e2d080e436c868873f0ac238dc25c872a8ac3061c6c593a1030e362c269c07d02c6134c92540ab85fe061c6c58153019e129c055872b1c6e21b426584c51c7638fc71c86a908c625142bf81d303b208ac71285611c651cae22887248157061c6c580ab00091a160c38d8b02a605541848e3b01a20df423184a7099a13242678e371c7238fc8ac809121e620143a4924f007238a41438e2b030e362c012815325da01f471996e907720f34713418f80620fb41fa8e351c7211541b34187ad765a5c3428e4100d2063c71d80f702a6061c25f80d11c521f7c35582ed074a45b47138601044609dc83287a105861efc716887b061a38ca342c069031e38ec07b8153030e12fc06883a522da389c18783151c5a38cc1de96970f5638a20c3c18f1c7603dc8b68e2700d2054c71b8685030e390426180d106260c3c18a8e2b1c5a38cc86d87a10f7e4934b6d41879c6e063c71d86ab2d2e38a4924903f08da44f40c3468581ee01a40a986030bfe38ac72083132229063e3ef802502a65b0c17883a522da389c0e4818f1c6e12ac22494a4831f1a1471e872b22da389c0e482f100ca1abc1d2806908be453471f818f010a11a43ab84af0952390471c91fb1d7238cc88b881a8eaf0bc4032904c8e570bc404880b3002238e41fa84c51c7a117cb5b88170f4246f413b468989922432342d16d1c4e16c471e464d895610fc8da4617862e39042678e3f0442019c1be84a7046208dc7148e2d058646746fe460f9c5e1abc1d284cd098a390471c8285046208dc71492d31c59182e231806101220bd4253915513aa) (q (ReplayFast.packedGroup 6 0x5669458159279d04b66ad8d130da6061c440884b0259061e0a98d9e825b1b4c36a8bf52966061c5c6813f06d6090c28d84010c6235aca42817925b2359c31a868d1ed21974ad48c9b068e08cc74f825b245e04b20c3c519069e344c0a9812106c21f3c50a41599cea54ba0a9c5410f962a520a7c1ed0b39051e33082b70cb105061e583b8823f099c0a0836a822f199c12f939281ff0c5497140b980d2505a03dc3090d720d2a039c0e5242d00e665092db195632d2003c69b0d46132432c4005800e00e471580051c660bccb784005807238acb6780391c56080471181871b1601ec713816b000e02e400280d31c5e03fc17a82ef00e639047168e37204e48f42fd86131c7248fc32896a2807338c400382fd1c660bfc7208005017a43c471d82f11c5e080471181871b1601ec713816b017202d406981171c5200e48a087450e921e4c40e84632dd638fc2d5887d276a4d1208bc00705e20a4c717407b800e001407c8e2f05de38b417a8e4105e238ac05c81871b1601cc71b807b0e7e5b942428e3c80f7001407c8e2f00e638dc00382f11c565b1cb3f4073800e0bbc71682f51c820bc481b8e2a800f080400280d3030e362c00380731e2612b4257811f1c7e390471583ab1c6258cc7194073800e061c0a3800501fe01cc71c8e2700f638dc08b815920b101ce1008e23030e12d42598072822f59fc1008e23030e362c0b581471c5e001406991410e7e1ea40a781171c59053e3a387c3028e38bc003807b1c6e001406990371c821aaca37887b0776565c7194147800e02dc1008e23000a034c06081871b16054c07e80f920da38ec7138e41095a047c0b58e3f1c5638c4b7593911c65047e03d8e37030e362c25684af1c7e390430a859a80f708047118005030e12ac25c84b71c763c4c039ce41023e38fa012c35306d5001e0c78025029e1cfc3d482011c46073c7128073000e38acb4e807b1c5e0e5c716967f022f089496a402580e6001c715969d00f638bc00280d3030e362c03090d7006600ec01c83271c69001e0c38d8b000e38a4111800501a601cc012873f21a209d40a387a9022e38bc96a8e2d04ee0804711969d072e4de40e78e24828f001c7148223004a1cfc868827500e6001406981871b1601840a3969d108900960038e29030e362c01c8201000a034c9258074800f08040c38d8b249601cc1008e23030e362c01283bb000e1d140d487931c4e09f60e48e48800f001406981871b1601d40a78003000d06a61e48e30804b045c71780730402388c00281871b165a7400381d7039238fc7138f13029e1cfc86880251c6e5a949f08e40804b00141008e230392389c78981d71c7e073c71280c3017a061c6c58025035209f471a86af0f7909f602d83ed0062088413b85fb237d06a600282011c4607247138f13030e09f46c5414f800a080471181c91c4e3c4c06981871b1609f403e4007822e38bc1008e23000a034c06181871b16018442290f721ae4ebc39f87a1000e01f413b843d083e17ec895411780e65a7403dc2011c46001407c8e27039203f471d80d3030e362c03088450e7e045a039c2011c46001406981871b1638cc0ea80731c5e03e4713816b03525bc4039c00501a6061c6c580610402388c71981d5029e43dc3d088450e7e030c03d8e35061638ac1b9939111261eec18285fb00e602ac8df8e36861708047118e3303aa061c6c58061000a034c0a788450e7e01ec71a830b006600e4193ce290462001406080bd030e362c01282850bf600c474f83ed1c72223c71b430b8402388c71981d5030e362c030800501a6053c422873f004a054c86b96e91c4e0c2c789407b830e362c01d807a829f38cc1008e23000a02f4012808f0122000c0088e2d1c72053c71482331d3238d403d873f21a20e84b478e2a80f7001406981871b1600940a9832900ea3c4c03d414f840238cc00280d3030e362c0a783ab1c55053e0028e33065e389c78980fb030e362c0478e2d0026000c18b82011c46034c81385fb029e05bc357846300f21cfc3a387fb100e1f0c41f8865064e18ec72086c30d164484497414f8bf6061c6c58013001e080471181d5000a034c8a0814f0e7e1d1c3fd88070f86219472086ab0c224ac2197c1871b16000c1008e2302d6432a185c1871b160014069827d00f1053e0a790c722810c1600280d3030e362c0308e3b1e2603f471392411c5d0a1e1189156831f080421a41179c7a1184b704005822e38dc002818f09960c1471f418f822e38dc00282011c460754719828702a601bc0eb8e3f23f61f72002c30b1c760a1c08b8e37000a063c71582f1030e362c1d2832f1c6a00ec22b89d5218a02442fd913a865f0ecc7168287022e38dc0378005031e38ac17881871b160e94030815307da0cbc87b80911c721314068830f1c820df42fd90c5080f10f482c437d831e38ac3008340865f045c71b837d08660df41858e3b050e045c71b8005031e38ac1d284cd098a390471c86ad012210dc2fd832f2d3638ca1d9c30b1c760a1c08b8e37000a063c71582f1030e362c1d28061011e08ac9d592f921ee17ec3d78743065238d41f6837d136e4cf471c8e410c7e0ab21bec1871b16001421e83b2865300ec22b932686170a1c08b8e3700de00140c78e2b05e2061c6c583a500c2054c25f832901a20c3c716808f0616) (ReplayFast.packedGroup 6 0x219c0e280b5015215f47f180fd08521a9c31f842307ce3f7c25e916f09f23e3423691f71bed18fe07e81c517423f3c02f84510c6637dc81f828f052a3e347ba8223007e4d243cf879704960b1c7d7830321c6460c7ef8fe907ce1d5c0e68efb03063d1a214c0b5038a2e847e786870d1618f48a88fdf07ce18fc21184291f5e017c2c5830323063fa22bec0a9016a219c40b86a9089248e427084e30846109c31e84990afa0f847ef95471fd12fd6027846d207e567412f841b07e21f2a5d2c1e525752e8e06c90e701292e8622196708e1b07643868eb287574e3c1d58ba108b6114c7084ba19ffe118470243ab875640025ccc7170b752e4609e812f1a6d2e1e1f690d496c3189c6534b3f8faa0dda596c1491e292516b0389450b012aee1c89052942b11e48df84768d631ac4a8e8b868d632d845d186b10aea28545d08bf50da21bd45968ba5173218945c8961513c62aecab88b3e97eb2d844378ba297ab4cac8f7851893f31c7c4fc83ac96f7103428b4b61942a2e84a86863117222d842b8960116f52f2626786a08d632d842b8880f16f513fe38884ff0d612d3e1c8906895e725b48a8927895e31504a3f4a15942a52ac5b08a1524f2568256cc665208928eea4b92788c23094c3084a15a542198c5c88a1514762e8c94f8b4f234a18a45cc4a3b8cc62e4494f8635169d1f0607187c0942b568c2c8896d0a164aa40d9856b07de4dc21d5c3ab201d27563338337286927364329027073126f64de8d7f0cf236124dec66f0ce235ea4dbcd831b1219b46c349ad8116018406a938892d3130c8754965835646a24a2c4c326164a2407d80fe921b1964329830f0d4522869fa86c68efb1df47228e46912753fc7e3488d81f2087a426c84d15622afc1a7812113c62b341b087c70f921f443f388930722284c446834f06c21f1c3e8908515ad224e57283a920ea0efc447c26f062e0a72446c3a915c921ee0a4837a90f309bc83a4875857a0902434cf331dbe05ac6eb486586220a1242cc31103ca0ee2426c38720b9212e8c58190908f424c1bb41858cbe061241fc041080a3d6404b483588f649e2415c54321352036285884c900f14e46cf47ff866a1c741ee47c18f8221ea3f0c6330c6232e23efc34307bd1f760f681bf099e06ac2cf47c5899e47a4b2595ba8f8707240fd47bd82e64af23ddc17113991eae38a96428f4b1c7c38b83928efb024c7228ed705923ba21fcc3f908651d7e33795748eaf12dc2978428815b152c415882d0ff61e4421080b7015a07ea3a9c4b70b52149421096310a951d1e22d8977221a20c2395c1731dd6430c95e4725820a1d9a352c4b325991a460df805103791a1602b8053038119461bf95ca8c73196430bc4c91015184e64d856f191d00e601c93b10c2618d43178d708c274ec43098d76834b164c0d246138bc64ec4a6d4611a4fa17d2174c661056e0ba2307c66504ba506a305c65d2b523da482486508b37514484794188b031c74332833f0d8d15fe34891f28adb015c02681968ac313646644531898e4b7a269c70907b1125677c8eaf02ce37d2242c5791a1d11162bb8d2a886b34042bd8d3087d334d4abd8d5087673ac41d98e9702ea36aa1d9c16f02d2366a1d6c71f25210eae22284571c250e8656d856f15b10d4604582ef058a42d2182c66509f10b2e32e92952546194a143c06d050d08a66e9910a833b0b2c0a9d19f06bd052e33385f6825b1b7c36a86d30bf604b40a981590742052c0ce82290a821f2c5404229825a426c2fd86d30daa1b7c0a983a102960674160815904520d44697422985821b540bc86d328be52e409f92730a36016c31a91a91906069c20694ce833b0b0412c863d0a06160c114909b112242a4440887f07460eb43358835104a15c41cd8531033a157423d83e70ea64a543188cd6845315043e5947682971b4c36a8159075653840a9834f07421b4c36a8159025a1b7c1d9909b110221fc3e488350fa2209455983050a06160c83d92850a662244298814b07460fa41af8361073608a40218127033a1d942ae80910e450c1609686d30daa05641d083b3213622243f7887f0fa240bc440885b0f920c140a9834f0dbe17ec4d88d33086a34d47288c3f2832514494e90752242498c071867d029a4df221ac6d30daa05640bc86df0da2241433783a307320a9c15995751a5e4fecaeb84318822145a1d9c5410f9653ba1d5c3a50da61b540ac94b8874b1b4c84a43a18da61b540ac837da9da33f21a8c8810f9209649e8824304c651445ba434786f2149c84c432f82124712193c1490a8244b2185c35121710c163c482b70cd60e641d1903284eb0adc7b4418f827a14620c3c6d32165054e369818717da42cc0a9418797aa1b4c2f187cb147640b444087c9031e061c28c418f8c622fc431a8bb9031e13c42748bd50da61f2c51d902d10fe40bc332870b0d6a2f5409681790daa1e2413a90af07460e6c1cc81a32c5d063e0968bd50da61f2c51d902d11021f242a0863117e22f2436a818f06761b0c335868d0d2642a413ac5750b062ccc5ef418f8bc6063c100c71d03531c2c32e8258831f15c45ef94fb030f048409f8b272cb60d920a9cbb92a5a18dc5f8412d82a62e3409686d5027e54920a9c12d02a6197c333825882a71b4c5fa834f0dbe344c0a9812d0df622043e4964706bd))) (q (ReplayFast.packedGroup 6 0x17c48d8385072225ca1c2c3b312360e1448d805f122a0d3c45286e700da01a4466829f04865144a1987c7205e1f444ba83a9068e257a466c3b31236017c48a88a5062e0a4c46687e724c625d2466c91b00be245449a88cd2bde1b5c3e4911b2119233602f896700be2294037806d00d2189c4b5861d12ea19ac2cd8243048e0a7c19d88cc870b0e14477493580be246c4b889350c62259a49ac91b0766017c4b88915114a0e1447789350486097c58e831f28fa25d249ac3b31236017c4b8806d00d218ac14f893512d5273e7f88f08935701bc0368e0e934727dc31889e0932701bc034930c92af199c20993f2929318ac4f0493b8c4e27a249ac1171bf1246e48d8b570761246e06480bd00de01ac03481370326084427d84769167199ca0f48a384c60a821d9c3b312ae22bc46288b311450666035806904220662474c1cd03f50ece49d83b3141e24c44d388b3914a031c06283a9077225221d9c06b00d208a406380c500da01ac1d983b911d222cc77d48e9818e03141d983b9114a15040358069135645dc1d4816f1de10ece062806b00d20ecc0d98121132623a449a86e1117a0d3485685411235264e0358069027e0eca4b7c54112bd255e09b89ce92a714a47c6494980d6252477885291f8d2546037806d0cd619c4337896b286225ba4a4c06f00da01ac4a4413580d601a409a49499f463c0249fc0c9018e01bc03686f5247524ee83483b0914b22944ab49398caa0962452c93b114a254449f8953127201bc034863108ea104c4a4494d9fe23c1a49fc6a70192031c037806d11ae25343518671202e180c7d248a5927e254449c806b00d2268c4a98541114a08444c949a38e2e235c4a689a30c4a25224a8c951127624e42768e32927724ec0bc4e3380d238ca848c213212142de36d903121670af41cf50af80b2554a855c2b725360e7436c81ed226e49aa4e7c06900d6065a09dc13b2c8a273a425d2ad1095425682c92948e07104c38186fea11f19ac2cd507f829237727acd5430dfe1b442fa4b758cc61c5444d4b7396e63d645ba4e77a0fe39fc0738e76a0ff036406d8fb4a0f70fb423480c30865110e221964e84e714a4009d661002609ca72cc08b012239622afc55f098e56fa837d6fb02a109ee2d5827aa0db12e421347bb8dca1eea82ec4a90932137c89280989ce7023c04580911ce5413633291b09fe33fc429785271fdd3fc67f885291ff540ee03384b921e910260228408a063144c8185037842206f2818c5110061406e25786ad09c53ffe07c83cd06953fde2e181e10b753fd6276846e9fb3051c264926a9f6f152429e8a7a9ec7261caf18ed69e3f19842f082b50ca91dde0b787769d8305bc7b14ebd9d7a073c0e481d51e3d3af675e81c703a23b2275ecec11d793ab67568dee9f5f0adc8b049978992265a3bac0e708aa1dd27cec08d229d3dd6293842884f712a4072827b23553ade06a8eb69eb32e342c18b689e7f52846ad4f3b8af215dc6404f2fa05640c4a0c4f13a95649e2751cea300093ba6a8088bc962b2c5c58f8625162915a624485690ad647ec36b865a9daf00dc06e817100e93ae60b48fe29d67023c17790f689fb03f427e4eb19fee326429d8a6081573fac7ba8fe31fae02ac7c64e978e1256324dbc9bd136d378e6f19171133138d63338e352bb64c52740c2b711e939261bf95e89c8f1b6c286850f299e49ca722d15b27f134467fb8a7d18fe15146884e418a4a149c7804e3f8daa1b6430d4847908e0f0271cc5751c7138f6264848c9c77504484681ef0f8e16fc81793dc9c7307bc9af4d9782da365a71ace350be138de60b8635188138d693e82690bf138ce0378477127138c6127825d006138be0f795dc9c5b50acab74e2b9c563cec3558f5e9c571abc3548f3e85f30bf417c8f7a9c5319e48544e2780be4d623ddc6e70dc22f722b0ca730de6304209cc4dd0ac104ae0958139006115f60e3857c8e8f071c3dd403b80761d1a712c4b72d31388e072966c9c271baca364e11811e582a702c0df00f937f610d9174962312bc5884ca1805632821b1c5e306c5067e0e8819e9bc712c49784dd3892e4b724b4c0fd12d1373638f94548ec71c7c3b1486b895621aa03dc0fd00f508d611a90aa9b3f03548d9433f867e23426cec03528f1366e0c18f2e928313244a049c982d227224e2c525138926e603689b89b17197c8c74d878cba56a26c2c08b219135de25793029acf1bd430d4cd783c24d1a655c0711b39328600f95aa97431bac83d4af581be493a4dac1692b85268e20993d88f7f199ca21475798e6323c2bd8c828d1759dc151460988ce474a2bec0d703f510a60e7937488470634b2b43258ee61e84b5f923485370b149dd40b5821a4442055c2231346434439f87a10f7e1e9c402879f21fe182417f84b9048609bc3268fcf064a3a0402a80b5087a108c00480ab1bee0a6c8c592e905820aa47d743258d16088c4d187a7100a1e8430482ff0972036c2be90b8816b088c4d187a7100a18243268fcf0f421efc3cf879705fe090c13787571fbe18fc2f1829b01de10a405a80090582092a14dcfb70536039c356832523151d5e1f384288d171824335826f083a18741a0463f80aa0fbc20d40b58c124d243d388050f420bfc25c864d1f9e48bc74080db016a112457a4429889226d205acba11f9e) (q (ReplayFast.packedGroup 6 0x74a804909803a5422481c01d232123f600e942e91df00749c348e3803a4c52462c01d263d230e00e90e09183007497048bb803a4aea45bc01d13f922be00e9252915b007493a48a9803a497a451c01d23f51eae00e91fc8d6f00748c94611803a460a19ac01d066909ae00e826a81a3007406844d5803a40d2018c01d0061125600e902887ab4afcb25836286ff01bc935436986fe0cdc12d836887632f043188bc28703307c3188c2086e319943d5436d8ae232121b4d30f054a418c1ef41998ae2322a09ac2b7293e051a064c50b03564bf4064864b0739032600e81ab279e1c2c24585b70d225422063c6db279d031693c870b0c9624aa05ec57318d101be00e900c80db3ac4688406b8cc21c2a034c01d0c21017e00e892b25160acc81840298e365122013c10d02b50076014801d071a00a482a801d803a246c02f401d80be00a40638337026a01ac0348413003a0dfc1e983c705260ec43b180271186238c49889a7116a0524761402781920314037806d004e4f4ca69859e804f031c0148345004e24ec4fb4027818e00a41a288ba803b017c20980c700520cdc0368069003a009c05e838082f31c7c84040bd818e00a419b801d017a02941a280c900de01b40358069027e0db41b495df27a605e497a8199092a23f445680c6833304d40cc88c280bf00a402f82170e3e031c06492290b85017ea118029018e04d400e817906e20dfc1e983d500be546447789150a8e1b9c1a790ad02420b7c0e14371a846031c0148345026a0dc4460863711510dc602f80c7019200a41a284fd02f225c41b883cd0d6e4d521b8c1792846151c036806b00d2245437384d51de23e0c6f78ead06e2059c09f90ad11dd1356035806d018e00a41a28971019213f40bc806f00d2228c77a8edf1b563be417e80e109aa47da451c17900da24540638029068a25c406484fd06e63e2c35bc4db12b5066609a80c700520d14460837f00da01a431882a104c622da09dc3e3080904d609d81351326508a09ac0c700520cdc1c5806d00d20a8400e802704da00a41c58134827700a409d8199018e00a40368069003a009c19b838b070309b41504199818e0e04014806f00da0d141c581990d6e264c9a9805f2aba18ac4b54381805201b40348381114522b61318029068a22bc45688bb929222be313863113ed22b6014834504c627a2452c8a50541031e063802900da01a41c582a2818f23141d8806f00d222b4036829f08ea104c4f68027115e0d5401480c9018e283c8228a070cc222ec3509604918b22b445783b1141e00a438f806f00d211d4036829f004e104c1aa88c5239e00a4037806d042e1d8c99087dd0c3a268c315893a915b22bc0368069053e090c02f942311de24544569432919b1c7494648c5805241141d848bb8c4a27ea457c02900da01a41bf82a2915b22b42a4853d115d22b64b788a8914b090ca1942038e3e43f20fec5750ec5009609f80248153080c05481fc8d9336fc762816f1e790ece6c68e6b02de1df21d2c71b260d0e1e9e6886e870b12ac210436f8aa2123213cd2730db6146a113c25b24e500a60148227070a0ecc49f80c700de01b430e80c923c60e941c9422786de00a44fb806f00d2017c4b58475044e27fc06380c90d460e1445d88a5018a01b403583b912520ea47fe8f951e0e3fbc6ff867702d632ac75b8f5303723a12113c9ff114a0e1445d83b300be25ac06380c500de01ac20989e10c6227ec1c38903077224a44cf834f075205247208db280530dbc1c2805f00de01a4364802912ea27fc462847508ee283cb0289ab0d724544466402986de0e1402f8029141e508ca8c896b12de01b4037861d0cd6017c4528f2f122900a61b7838500be031405e806f00da01ac0348179043e00a4a1195191c4e25ac2a3861d1e2e3b446e38f570cd642a481984b704f100a60bc836f070a0324037806d00d200a423b82271356187424786b9115a23360628385017a087c0bc836f00be22940fb88cd0a8e14ec4d348cd80de01a478b8dc71eae3d6c79e84b11b911b2602f91a51bf225aa1b7c05f0d920dbc6fc897486df031c062836f0d920ee41c283b300be2294037806d00d62c745079519122a257c1d481491dc2180c78046c992a217ec1c288a50192031c06286a30d9222dc4f889e9124a0ee41d48e45119a2482364c6c906de0ecc1c380c7018a0ee42fd80c90d46229403786251416242449686e9069e0ea442388dd8c0224d2364c0c70bf60324351806f00da01ac03488dd119a376c36481770c06369a46ec3850c4a2302466c16d02d623321b7c95111ba27b402f89730c4a0dba6fcca0f07610dbe5038a0f06dd25460378069261a25426edc06f00da01ac7728c078c063c3a58ed09d070e1ada4a8c8dd070a0ecc02f88a5018e0314a119519070e25d4477891507720ea44a889710e2a198c44d895f048641fa4a8c9750bf60324063806f00da1a9c4a886a312cf3e6449ac6031fe5237631388dd0c5624d246ec62700be2c7448d88dd12cd2c763138385163a546420988b6963b0e1445280c5017a01bc6038a0f02f2087c2a381f7163a3c5a603d37b25420e1402f80c5017a01bc036817926b2087c2a38f35163b180c7ab4a0f80de01a4603493580be01bc0348971261a27a248dc06f00d211d2466c06d00d23e7c6ed43858766) (ReplayFast.packedGroup 6 0x13dc1d545db8676199417282b305d61b0c0788edb0bb6143428b91d32b0618fc30c9279199604b276dc0a312510d5e1ab8df508a23f52724c39326860a9271bce5109e529566a185771a3513cea9684f282af06b40ab44f384b24154279853d0a922952279c6351c920964789905509e604fc4f6851b1c6e43f476d8eb6a1fb04fc37386fb11121fbc797866b24c6448418b81ef2b3e1b0a71bc6e70df621fc4128c55149630dc5d08edb1c6d13ce724863504b2415478986e70df622243f78c2b09e633ac2b8956b1a8513ce37c83931e5e498c890866b062e07bc36190fd09e613ac98d81a301a130ae61585712ad638da885cbcb0ae22f82789cbcb0ae255ac5f04e499e26392412c4f139e2614f42a48f0720aa2952789c63504b2442c1a28dff16ba0e8c789857116ed3c4e7898f08a217442c12c83450dce1bec43f87d11bfe0e8ca98826f286652d41218121053e462caef510b8c6a0d148858dff17960e8c2b88be117fa3c4e44885751e25442e31a910997da15cc5e551078dc21c4274bc2112b3e3a5a573c1ab15cd39ae2e18e6b037d16be2d185aea1fb030414194eaa1eb085c12c50f1821a5b2a875d39914bd43a6061834aa1cf17449a983ed29e943962b88b00a1c72e14870c57316bd437e2b98b88a1bb4374315950ea1bb2d443178b9aa1b333042b8896d1a01435e20990c98a2e4324286850f21a54356132825312a127c64f88564a1a709941298030a19f4e4ca4a82650061432e24a8f5aa19357942fa50c78182033c27d50338d1e202a1e3c71d07460f1ca6490328bf317e42f990c5883225aa714c5771ac123361a288cc98a331546278a4b186e31442a08e28a18730ac2b88c40a16f42a4a2c9132a15b41543138a4d187215041ea50558e3604dc108851d0b864e7cacf504d989e18bc60d50358ae6338a6b7d1291add40c619d93ea985b15cc61650299ac233c62b98cf0a02f15cc660500d994a3fc63178d749e7f3cfc6974fef8e3a134c3604fa5882a11e4025851c9f4713a427880d09f2b0acc1724903831e240a2eec5dd1f293e7e2ce8f9983ce15aa7cac6d70bb63d6e0958518841b08340998190906f20dc1e04f5380b654da52aca550c6a29da79ec33b20993cd6456929e9e632d2431a8b829e2f2d1431a8b6a9e132d5431a8b96906b15d441a4f078a8618d4a4e49fb89aa27ec0684f01899e0c240684ee9882a49fa770c6d7134f269c28c4ed19da2343c2a08a909da3151c29c8a7a9d8b546c5c44ec38ae6330a75bcd431c6315c467544878b22159485e8487091250f2716c087026e54e2651c57319cd32660978030992715cc8354ae1825e27e252cc57314d51f7e2b78d3a8ca31aac1df43b1992218dc6ac43818af614e48544205876208141c086511c5a18c43ef8ae128be324c45b87e194b2297a3efc20519320e0419b83b1040a1f843288e2d069e18c445b8a5f1bfe0e8c1938c7c843b08743ef4c95a98e3252102c3810fc2081484d8e31133e0e2c6514205977622043e4865116960d3c1b0812104093ac633490449c6332444038c76916f0e2c45b4205840a085c9ae836c8ca304fc3284a598a8231f21c0c3b10fc229644fe86311c5a0e041a783a91c62322c407850b1d6215d484d8db326be05b43e58a5e9c630ea41a786311c6231f2758c87f205e220442d87c903564f8c2ba928b125649e436d82a708f6534c45e925903be27fc3488121003a42343584ead82ca4e0252cc7e10762306c1d489fd16960d3c7568c85101e142c2ba88911b664d7c0b687cb14b13ab62b88c669d3f19ac74cc2430b353a1634692a49cd71a4487c45eb8bd62eda723c7570af2160c63a473d8e7a1f1a2d7c5af26bd38c637685830a0638c271ac1490a5938ce0a485831b6538c611f85e52af1389e19b8dff8e3e44624cfc217133e1d8a1d8c3b117751f8665287e1196d37e634b869901a137be2c1935e9bc71a5c99d84c52485376e7838dff02d63d4a6e4d08713f117ae2b88bb283534e7c0d443398b9217aa13cc4950a31099e28d82790a1e1434133825500610cae195833901a136f60ee815e867b068c19e48b5916a36f4798816f1d8536f645a8dbc9b8f156c6f14dbf80de196a651cca314b2150463b4dab98de369e2b88c8c86db0db4633422786a6089a69bcbb90ae62eca688cda51e7932ae60985731831282e09f8519004a14742868a0a993318c4649cc6d0ae6325a05ec0bd19252e96637857319312e465a4857316850816ab68c908337066c0cb820502c12c7614094f4941f0a8414e804f01ea0222505c05b0835281e649853918f127fe0f2951093fb04fc4f6851892bf0d0c4af49fb843a170a00ec01d216d27e600e933e91f7007447d49f7803a4fda4f8c01d206127b600e8e4693d30074718412b803a04aa4f0c01d1c6915a600e85689357007477449a7803a2e424d1c01d1749267e00e89f8914300744504945803a2512298c01d0a61264e00e8d368fff00743ff457f803a15fa4bac01d21c525ce00e915692e3007474c4155803a055207fc01d01fd25be00e963892d7007493e495f803a45fa4adc01d21d1254600e94a692930074ab9493f803a545219ec01d067924ee00e95ec926b0074aeb420d803a0832498c01d1d3d24b600e91fe92530074a0b4925803a540a490c01d24b9246e00e9316922b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x347a291c3a90a3f148c293851f2421148e11f85231b6518866ac86271ab9183e5fd86271801176e86b80248b032f5c2a08a3c89e32dbc2a08a3084b7356429c8d1883e31b4caa28494810700940f88083027e099c20a840d04b6246a041c1f10cca4a0c0f8833b0106199401286f9086a13a42ed41e583ca44da1ffc61d0c36475c73441ad80ae1472041c1f10676020c3618693004a160479e843509e2093c0d68929092a264c216840d08e60ffc145849127a60562278c02503e210d419d866505ca0acc113c227125113a612784950a3204bc4f48227881a2542041c1f11ca207c411381f1004a13a42788f3d086a3b840d480830d6a183c159824f05020d64120460f92521254216840d07fe5714b31460da84a3cfa2d7c1a7006106b6016801f126a565c016801f035a069c1ad89ab073e077c2d745eb9676189c59e45dbac22409c172408386761be4068869505060abc0418e3f2c2210b41cf81a713d116be16c81be886b028c30741ad805a007c49f8909055e06b4068436d8c4e29da0f8c02503e20d8e3319251082654d436b952712d50c2e21a8579280507c60f8802506c60db412c84ed0e3617ac7d28ff713fa0c2c0d585af0c4e3ada2d7c5af16310d8e0f880250df209642768b570e36507494f8fa51fee42042ba89fd03de0e4c1b1830b035657248b4919b0fb2033c267847707721b0c14785db1f8618346288d6f07525562306d35f2159176e99285410bb50d8e012825909da507438d929f03e242040f785751fee3e942c390b706160d8c0d590c28bd71c6c2768217217a0d141ee87c50d85176e5ec862717ad16be6ba8d7d06722e7a1b6cbfd0c4e30121b4c08707160cce1a282a505461a7418983111fdd07c601281f104b10c2e45e82638db62dec48a419b826e1f2c287819a83e313b41998f350d2610bca3d40838c3a1b0c1418fa280db12ec386402580da07c404186f9004a00e20f8c0832a5a282a041c06d04c6437418580830dce1be41b4862b18da15c4645850b1f5643ac0f88c7c86d301b418582630df2437404186e718d215c4643850b1f5643ac63c81f18a8207c2131c06d04c60c2c5a6862706a62d2a118d4952bce08c2131c30b00da0da495f952d1ca20db413180bd0486189ca19900d192216bc826436d9776189c5de436986a60c2c036836d06d2189c279cc670ae255ac642436d80da2d8464f436995ba2ef419c8c9c861701b431a862f061643745c78353abce198c193d5eb04d50c2e317863700da0c2c193853d1a3d0c9e31b862f00da18d46b88ced180215c4a198d450486142c573430baa5a18bc31a806d19c615c4ab58d3a84d75254494409f8ae215cc6984083977a18ac5e0406d813e089c04f80830df201b495f8117040901b604186f904d6027c5c88d3704c6090c127825d2866125403642639a6e1b9c37c8263040a0cec33282e505d60acc0518929092a145c03683ef0df64bf443f94b1296640bc1d48e47213109ae04f80830df2394410282638cce576ca9a8231abd624a20fac5751475027e04186f9013e08140fa826304d507d60fa80830df2027c10285d104621b4c36d850d29ea41e41cc8859073d08c612c81f50df2020c04f820504620e4c8648519031e1044097892921a60a04507406d8f9601b2135c9252a8107d612c80830df2027c102871f21921d8c84091511816130497e859e804b04fc7b680250a32143c13541578716055a0f8d11b296904ae2d68835252d027ea968083141655ac2f58c892982569c19c836c810718d431b808303e2027c29e81171a31027e0f8811703e204ac04186370c6a2fec0fa8c530c422a6c68c8d79205621fc41283a911222e8404f41f597f61c7c19b884b06d22e4c1a78dff074634641938d7883e304ac04186370c6a07c429e8d19123a3eda0f8c60d0256020c31b83530462174427985fb0dc6176c815887f0fa2209458e8e370ae2354468289bf1a963cbc1d49121029219fc33e92fb06ea07d40f8830a9c6f330c67c8ba119a12c769c68a6e8bb730bc2b88c4489e72f3c2b886e317cd08c62e885db0f9657ac9c995350da624a411894f486a7183431b8083025618d45fd902b10fe20943108a9b1a322c741a9927320e606ac2798d3e963b2fec54d814918a640ac43f87d1172656e46bc46218bba08443e581370386143490f8620923b176c3e595eb0a1e433a310c6d3163a1252306c12b010618dc30686211f6d212e45b8a9a8c431c7c8918dcd043645f426084f901ee0e2c9d9460d8256020c8228669042e18341a9813f24e63db40de81a704d5183631b80830256183482286690ba218845b186e30ae22df2371c80f298a4bf42c886d5123918860959045042e020c334871f273a50cc090824303864d74aa0959d245e0e0c2e0460d842e2cbc5e78c0f0ae22f9ca6286e326b9176e09b8e970a3913ce5d08d78825704ac08b8258876315cc5e74157826e083c0e1884b037904ae04186370c6a328c1d8409f8aea203c69f408389e64afc279811709e6020c12d8025010738dc31a84f31e0e1eec37d887f205e020c121809f0c420484127825d04f1027e5948b3b1e123cc4a618f16810718d42798e370676199437c82e505d60abc1598e490bb61a4c041850d0f95020ea79812b013e125448a803102ae18340688083053d027e02a809f0092) (ReplayFast.packedGroup 6 0x352eac38c3e9a4b34940bb816d1b5934966e1816f1d91345e0d280d0999b03f46664d11899e167a679c0fd244a55241a54ced85020a7a0b3c77d02ce3632672c5190da655f2671c04f01113366027903f28d20222668d12f02be07742df4ccdaba20d2a665d5892765331e0d58511091615aa657c0cf284d32a66af857319dd32967f984511c05328630085ff1f25327e06080c30d453276184834a967f1bb43888b3f112d31466568cb90c4e3292185c30b18a1243603d82a28887528c221900508924002215c3f508562432648c625155518363068d430ade356a645c4f90b79322606790e8990f189458b4a5594aa0fa2642c64b073d319eade856687af0f5c0df4a5598ce0c2c312942514a90c2e1858d490aee348a633cc510c4a3cfa628c30b1ac130be2b78d46981715dc6634bf982121dda5decfb91dde3dfc6888de896f7170c2df80fd0d762d8626084f894a7294c232845908be3822573d5b1274e4eda363c65d0d8d2a9e78a8f0d1b61294e553845508ba386a505ca5f14a6136c52b44d789ae2a4426c8a6893db2b9c6eb44dd941627b226bc4d709ba29ba58ecf8d02de3b7a58cc20514c12bfe57f86010c063f6a57fcf870bfe3e4254cca991bb217fc6ef4aef89f2130c4ba8dbe95cf3e1c2258f8a800f001c32a4ae195ba412c00385df20b52b760378654954f40142318e0a953318046c84a599eca39b41638f7a85a70b4ca7847579c8e1d5c79d8c9a94174eb45054a3b898216fa222c28929e9087638f821c87d311141f44a0b995232da436c86d0b810fa66878d6b0b060fa2222d57b088a0fa24f6ccaf1965278691790f9070616f204fc09f199a15bc66c47d98e3613b4a1d8ff51fee1f624e8c5490a7a29da4e3c8ad0d2123ce09b88f29307142c492c8bf07de15aa48dc24305a10e9e2a1853d1a1905361d3814d06f1095612a891a923b00bc19d89e90cca3e52479c2110386028c99187ca832708443e58137038606f428e92ad0832064c24a95db231522fe28595ad2715227e09e812f12d52166a968f0b13c2104caed826915c1212ea7c94dc907715cc67c4835945615cc5144827892a0acc9a64767ace610da102c6f904091ca6073901a8ac31b942b0429b81aa0a6a2c0c0e50b011c9e1838ffe8e4b00b4650470d811a39621a3c6eb068d1a7608587288c7318e432a4621895259aa303c39103290d4606c83508173013c05c45e58de6209a2edc1d3107517360ba872480e7073403945ad81c659f22c0c4ab15dd14d60ba87668a675974a40451f842e577c08781be878b044c482412d9b7a2bc2091cbef0ae62f32012c5db0246009409686311f56442a091c12d0c6200945fc858117962ff433785712152227c5f040258bb604b4318802502463eac12dcccb295d048e01285db025a18ac31889fd04a2048c52c8a8e82471b9c37d887f04b615cc65f8ce516ba26144c1812284b71b9c37d887f1706271c4e58d571a16048e1a79433273a010c091825a84a322fc4e841fd99263552095c66f1c25020e81a8d54804b00941e280250bb61b9c0968631010627f40fe85411a2e2dac65f8d1b069e15c467f850b12da4aa40c7840d02420d843e687c710aa40bc482812b07460a9c49f41fd953228b454f8a6b069e15c454192a902420d843e3902f0a3e07f42d640838bb61b9c09686310df219fc4fe86fb10fe40bc04183930a3e2bc461b8d1b04a2345a041c6e70df621fc41287d1205e18c404187630aea14d42d68a990a66345a29aca9f0a66346a291c14926fd147e54c8a4b2a9e2a7a12dc7d1029242141bd822305fa09dc3cf87270b9a141441042518cde3cba096c0830a3e0ec412885350a3e04b404180250c0e3eac09b851d0f963b8420a85010da6125476282810c3619ac2f2825b0672148c29c85c919ba58ec69a45e5a8664a142f28ccb1ab1181e37c8c930c4114d601294e30259147e012812d078b084409b959927e10946844812d8106147c1d8812d0106147c1288ec51da20ce429a86e704a21be41c9943304860d3c37d88890fde21fc3e8808302920dec13786070ae630bc14e81f70789181e0a486e70df621fc3e8851f01063134adc8d6a825b020c28f82511d8a3b4419c8523025a14d6548857314dd148e6b1857319e504b637386fb10fe1f441a7814906f609bc9ce8121104a22043e485db010604b4850851b250a14d436986d70c0e172420e861f1ae10ce67618d0e825b020c096856f0ae64aa4668412d8bb6147c04180251ab2188419c812d161a0cdc1a78d63080210542068839048624a414093ef2a890946012813f13da146c20a840d1236094449443b187622fc228fc083004a147c5e7857117ce142c4b6880f279e1034aa3451f8106176c4fe95a50d3a2a9c54d8a7b146229bc2e48339069e287c28f8a4f0ae22a249548121155a148ca5a451f8e3e085c3b183370aea0f7455683a30a3e224234ec0250cfe020c37c89fd0d3a0e4c5788cc30ae23414285896d034a063c206892906b21b8e0d588bc8d3b020c01289fd0bb6569438f82170ec6420434e85411a4a19f468c8b6f1dc20ce457f833707ba07b4ae784d506220ffa34ec6fb10fe1f44412853319862dbc2b8939d29123412299c7630aea1c7c0a485330e161b343349085066e23ca34ac2fd04ed19fe0ae87010a1e146233ecd190c4e)) (q (ReplayFast.packedGroup 6 0x27f45a285d1022e186c56b8bb504de0d3c1d49075078a1f4c63e87c928a2090c123953d18ed0f1637683c506ed0dae84a940c850f2aec13481ef0bf61434287850b0db61b5c369886f26ee415c37f851d234a1c247db81c10346087c44680c1050e3ebc347866b091a196415e8e3712e600cc20a836b07f23fd43ab86bf0c261b1c3ff935f29611ffe5918247157d1b1e5dd8a0318351afe7bb8dd51ef22bd47b7468f8da61bfc384850b0dae501c8249242850f1a8412c8d67050e0baa134c50d0da61b5c0c394f50a1e1b6c37f851d0e120a1c9c9425784d2095c0184685820644d2305c5d324a111ce0338091096243da1b1c6c72aed015e0128d871ed2015c15e88fc80af04f40c792a90da6182a029c3632002013402d81ad1dce0d8c800805700a64a9c026805b035a09645f2868f0a36532c0e186d30db61a149bb860b2ace076c7d184728d1f197438e8f3503760e5c0d187ff1f461a3c35f4f358e3a081c1098f3486c70d8c0d6d52d03592b9e529921d15cd06b611989fd0359406e32e86c0a01b1c540d45001846627f41364fff9cea167a759d29b0db2051a74ac2472419390609b82110385376e0d286e285c343ec17090468c9b127c827864c9b4303647594d998f961b4c38248858952125c4424d9781ce463485a452f8fe2120225bc76f0ff614bc25b965f1b25099e8e782668d474ddc64f93a50d4526d66d08e951b2e26d40b98da29b2f3a546cb8d989a4b34946ed49cf9c82273a7fad0670dfe567438b8ff103853efe7df839a9fe34ddca094fef818248227e1c439086e030c8204fb7838607040ed8d269f53130c3514355ac3628820d6c26d06aa06b27d2cf87096e3e3a7cac5751db910c6865849508613e4e5ac92789eff197c82241858486061279acfa31e693db62e98006858f0b1c7d44f3fa18a227a570d5d115c13cee0db916095df3eac57748a189da1c6c4504f358cba15fc35f48a191424a7a754c5c90cde4c72751c0051d460b247544f318bbe069c03789e901460ba2643cc87163d3c5e0da82e69dbb563c3894ec9827a42bc28d4d8d827a3632762d0231ad12286450943a9d63063c1134dd9974e18945ce4d6d95ca091c5aa4cf9993e3272413c9e9104d2dbe2858c66940f420c6b643a7874e281a586c2b32c111a5e33094cb1f561f2c20a86d71bb2125212ed6190cb21a5cadf40818db6063a02ec0a304ba020420a813d00b92bbea658137082a3b22454c26d046647021c0c1a7073d0cf64fe8261804a09847948261004a592c2f1863504c2085c38f82050ec605e426084ef16c2079c4fd83b515dd09861308e510c6a18c42f18205067a38b4768433d84c20094318838117122ea45b78d0307460cf21c0c6312b4a1bec43f87d111021f2431a85e3040a00941c0857317e20cf401286610e160cdc1d183cb2a6209bc151829d009a090c1279421092a02e4a48438199ba33e46618d031dba0e02130c02513ba18c40ab8ed10c623b14318826128be0ec2130c8a904c104a60d3812903792bbe4af83dc885710b421548f99aca24b21efc38b07bd22a62b98b0c867b0cdc19e82b71f5e49a409a825d049e0e741ad8971036e27e2243cf131269105e19b876302f237fc1da8417076e459a20bc1ab2122121a1c1ceb1042e1c7c20b870b0b7e32140bc838309ce23e45b044179152105c38f8dff076e1c2c57780c3190a167c3b14c85a55206ac66392fd027a24546424aef9bfe0ed41db88a9125a2d840d3839702f2130c4ba8aef0cb6008409e86d70bb221947a9851a890f142c24349839306145a454cdfd068a37fc1db83b50ec622a40bc4f13857a24fa786c66b0f111a6615b87890d3214ca785d1cb06a93ab632e834523611c0e1ac87029b9b2dac6818b829a2f49a485393ea99970cac9f54c518492038c75641af835e4e2a2a3ca2d0a8e2e0a3e2c65d1d090ae615c824089a70d14a38943b23621f14269421b84360e2c6e68087199521d637c8c510c6a3fc2064c0c9101d1c0e2f0887480d3008403442fd86e60bf20c3c1870e051a76031869c80db0c0403646398cc218e2310c0e521d915a61f28620864b030c2b442fd85fa0c9205cc40d01710cf633093eb05d25004051833d125a3f6436c806f034e4a6a243c4871a2d3c260a38fd909193c1e1cb81be9ddf39d42ce433d856e04d41ce960309920cf276ec3a30cd6580a6fec71d03511f664b687d8831b04dc4cf8dfd23160634aef43d9862a0f7219ac335125a0f62764c2111d9127c649889f09db702fc10481a3245e06fa764c9e103853b0e06d905c9d4316442449278947728ec2e14e598ba6197c32c903311e90f7e10783de913f1b5c44f851a9c9313540bc441782f2105c3b14b61842e4c6a20bc0fd16c1103e20b840f1269391e76e8983029520ee41d8d6a9c7f54cca704e37857a24a270dc65f0e15384e0168928803b41140d58cc7215e00740d289aa9937326c26c8ce08fc33edc3f04e0b856e18e2704c1e701a137a69e880248053197434680289bbf02fcaaf4dd9856a18e2133c6852351095609f8267082a103412a80309b8727d42dd4dbf8dae194a6d6cd8b004936462b88d4099b3336414f49f593ea28526c6c4152555282e32a86570bbe123226bc4d7141535f67518ea09ae32fec3158bf69adf0c5ca644d6382da0f026abc5731849) (q (ReplayFast.packedGroup 6 0xf5c7a5407f82660e2c055807f041a37c203fc0ab04fa0244107838b066e0d0c1988345010e01fc147829509ba25cc50085fb0fba0f6c7e08fd51f0e3dc40e584a901ca37823eed3a30fb925ce03f838b066e0d0c19889ad09960f6c0f6895e87b7132c10783db01a2079c4b949ad9faa1aa47ed40ab826625841c5834306620d141eb80ab10071074401828f15fd200e2ff8dfa81570d1419883430716258413e83d7083a04cc0b183bb23aa20044018793217e02a44d685b11bee16c41478295015526b66fa8fe7051e0a547c593491ee50f5e4518a01099e083c1ed8bc90e1237e48fc81e707ae1a44974420d841e0e2c19b83430662132c106895e84fb04cc4b0838b066e37cc0c8d18b285904ce50c813300e247bca9c413380e2083c1c5833706860644099827d01ba035407080a51cc509f6107838b00e2064450c896102c60d0c03e873f0e821fec3a689ad04fa2bd40db895f11462b5c2658f4315ee4b447a24af794be397a57ac27d02c601f43a0874d0e7e25841078af5168a2ed45a88af6976b3c849688e5496a31e049024b45841e0e2c7a14af5841e0e2c038819102660cdc1a180a484fb058c03e87450f260e2c1dd81f904fa071c75f816300fa1d143c983bb04fa26b43a0874d0e7e1fec107838b00e2064450c8961068606dc4af88a309963bdc57a8e5314be393257ac035012e126477c49ad82c601f43a287930e821d3439f87fb071601c41078191143225841a183310776034426584cf135a3af40db8af504fa072c7258f0325a23c1257acad715ea07547668af79d9e4b447214af59e9e3d3452fc3e7043126b61c5833114320d0c10780d1099e132c253816300fa1d143c987410e9a1cfc3f887fb00e206440308961077607e452f81b715ae26b47a78f4d1ea2397492a83e723aa126433dc67b09052b5e7ae8e65006a4b3c7af49ad80c20c044d692551cc1297e1c58343041e0f6c038819102660cdc4b94a1980e2083c1c5833706860cc4066820d83da079c0f583db041a25ce05283d692c3083c1c583370686131c4af81ed03ce0f6c90a83d692bb15442ca45c182aa133c2e049458a6225d42dd488f99de33dca058cfa8427084c068405380a657ba446c13d092920de38e901a8fff090c447477783da22ea26ec199196a08141c7c02506d7197caf593d11b16016c1298928864305248428db30faa15d43f4883683330c84636956b03310c865e0838f062e0dac60f89fd16a20c8426e8707196e1c5c64b87198af6006a26eccb707520d3c19083772af209bc121829c871f2f0426e836b86d60e3c52f44dd93fa2d441a78cb70dda178c60f83a928fa4d841df87e90faa2bdc83a436b86d6137464b8cb717821ddc1d48c1f0e32184e309870a8eef0d3c65b8e3500350dde376837702264262363c34f0752425a26ed0690643006c1908cb7178227f45a8839114be05241c68c1f2b72377439d8243113a4f4426e941886432f0437a83210dfd11162e886f508890c864fe8b51196e1c2438c87172726307c64b82430b3655e4335857b06411afe0b7817706ea424c1e14613a526168e32f825886d727f45a8401b8c26168c60a801b18ee363c2d18c15003631dc1b586bf0d8e0964387c7191c351b1e2d18c15042e1c64630857118e606ac0df931b01de286235fc5a3182a0dac38c801b252631da1b5cc7d18fe0dac3158c788b47168c640468f84be37a22d1c01b18ee0dac63c85a30ce254b463e45a38d1e0dacaa6801b18ee090c2d186bf0e224d8444a885b0d8e31f4af793d10b8a190c63d46c7862e0dac63c831f2a462b5c63d8667250d168e1b5954d003631dc2d193610d7f0ea45da45a3854e090c18b82c315ae199c1724557871a251200dc5a318f60dac63c8c810cf2006c56b8247004a31fc5da859b13c6305200dc5a3003630540128c7f071a0dac63c8625128a31f200dc5a318f60dac63c8c810cf255342e3896112ba2ed41d4834f0b365064a268245049222543e48877211a155c08383eb0035168e1b58c790b46189c63f45a399021afc60a85a30cba1c545da83a90d8e2b5c123859b1ade4762363d0311d3e0dc22d1c36b0b4631e235fc36b18f227742d1c62518f90dae2d1836a8c2727f45a2436b86d61b1c190868d0d7e168e37a8c610ae621bc63a436b822e2b5c1b58c7d0b4631fc9ed8c15176a184c2e885f30b4631fc37a95508c270c7c4fe8b45048651f464045a3976a0c84335918713fa37a45a28243286651443e38025205e197c640859b0e1e30542d1904518e90dae2e896150cc60c8434695f886430c8463e836b00ae31fa190c36b18fe0c843188c76864327f45a2836b18fe2ed41a7832111021f241af83af848637a2190c61311ea0dac63f87ff13fa2d1456b9295176a320415e834f230e0a9c84d8de91b16574c1218289051625c4137835f02021f343e387b70fa20b341bb837b06421aac1d787771bf51ffe08b86a706d61b1e1028c7e86d7184c1b58c77190217644fe8b4527b6501c60a90592486361c5da866118fa337c56b46138c261afe0128c7e8c2731ec4fe8b450bf64f6c60a8c810c2631dc2e491a518fa19bc35f8249176a0d3c37683a92a9e0f149fe889521b61f2442d88770f3e4234a9583eb020e374235fcc8127b630544fe8b450d1f166c5da461399024f6c60a86f518f6) (ReplayFast.packedGroup 6 0x16ce79985b30e8a1e4c4bb8f8c8b673ccc01a87130bc902d62f58f8b095a1c4c2d98817102a1d0c40480b51efa03bc07c80f51cda3ccc6eb80350bcb20c47c640b58e2617ac7c582f305de3e0c7bd80b51cda17947c28d9d20f6375a2f2c4810ab603b61cb8f22816b1c4c07580ed1bae3ccc7028ed702c621a405a8ea48b671c4c2f58f8b01a6137c24c8e6d01de5adc7be40018bd63e2c7c784ad000239b407580ef01da3df403c8dd71e6617ac7c5871301a61794030881710261d0c039800300ed01e638985eb2d6e3e2a000c5eb1f163e3c256871301a6022c0008edf00c6075c42287611026210c26f84991f1241242a8858d0a4e3e32000c5eb1f163e3c256871301a6030c06080011e6603cc9d48dd71efa00d403c8749103a5ada006cdd7006a17ac7c584ad0e26587a000c08b0bd63e2c7c784ad0e2603042d987f100e60184000800d1bae03d47be871b1f121264761848305820b24162863d1eca499c7bd471b80c2375c04290588b671c4c2f58f8b01a61cfc40984df093e12647c28f8920b23e342348dd7006a16ca389c5eb1f161bc622f8f8c8ddf265c7bd46cb88ca3e322f5c0f701fa0a8a2f2c1771f1915369988f888a8f009c75244fda8fa35bc2cd443784864f421edc6f1075219c49b0438b83560adc1c543d78f8e42321e5c243078f0c7ca3e438ba15624aa196ce591b15001e65483d7065a001c62c8c030752360a196c38b06ba0cb495f871b260e35ccaca8d8319de0f1c4068896865b001c62c8d7f065a2c5c18f83bf0fca40bc6c18cef078f15c46a38f95101d0cb667780070ae2351c0d592a9101e4bf469081210aea42ac6c1847b0dde35ec4de8edd263a2254365935a831b1c2405096212cf1001e0c68e51078e0634003832d1bfe357c157839d035630ba003c3c71afe0634003869b07b602fc06681a30796357c67784fb09b606341e381a3073a0adc81383cb1abe0e6c36d8c031b0626dc7d08ff906e63c640f5928b204215e46a340078cc249a415b86d9000d0f6e1ed83c71abe15bc6a394d303561b6c63343db878e389c0c643c79afe063460183a3076a360c37683c71ae60f6c6bd8905112a216c21b82a72be21714b0a443793aa06321edc667056e3db21e3c3b5031a0f1c33082b7000e1b64798839e878f35fc6c18c030dda0e8c4fe8b9d069e35ec4de85c9120a225442d88772a561404677847b08fe4f3c6a3438b87b6351a0c6c3d719de300c1a78ca9031a2a8c1c5812106c21f1c3e88d2118060d3c84283a3078e0f2a1c5d2a907150f6e2b88cee87af27f45ce43cb842e37fc0df80ef0d22489a1e3c1ab071715c46a343638dd619bca7243138d360c4c813800686af50145aa427f939e253211cc525047108ee09b903e847311044e2880110461532106c0492436411a067c0cd09ee4afc8be402d887a3f0cac0843728c200b40ae8aa681032e243128b8280d3033c0349027043e089c04089cc83eb28b451786251461066627681a882cf15cc51540cf82ce27f40678b532a42519ca968ba6819f01a4146828913fa0e440fa80cf04760662067c289051a01a41c881f5052227f411c8285019e032c06093d109f20834437838717321b4c77685170b3e06cc4924239a04e087e13f82390a65083634d86b1050a219406080cb019e087c21c83571c5608343168b35144e07dc5a441f584de27f438a81f52bde4a342eb90771fde0a120fac71503ea2d5459a8b4d1646289c00d83a902920dd439d889d06c507d638a81f50c522e5c59d8a2d16522dac1d4853f083e05242f2889706c74b9c33586790d82197435841f596562e7c59e8a2f16da1bb41d4853f02920dd43eb873b105222745d0871303ea2de211dc23b169a18945a5423b8c6618b45c74199972608ec0cc435797522cbc5a08b9b033219e41d48ca4867f2ce45c4831f156d08ee31986291735083e6ec8b94841b2cf451781f7170906465b285731715059e4fe8167173e06443138b9683230a246f4416793fa1be4034828d051237a4ac983930bd6059c5958b8f0c6a2d345ab948d1709059e4fe8de90bd60094ac9865d0c4e18bc5948b4b075246c46e64069851201a419e8de9032101a6813838d07160a3414489fd00d2083455e8167041e27f4144828d071a01a411d902706ad059e1448291051a409c1c5838d13fa28cc1068abd028601a411d833f02ce0d5e0da839c82cf059c7518d7c867f27f45198143157a409c0dc83b284fb57240de420f841e1df211dcb9d07ba1c2438e8ba71bb218b45ca8efd16a5083eae4839c841b0e344fe902705120cfc4ea8dd9032101a61c689fd204e0a244328069157a576c106819080d30b041c588650056444401083cb06220e8c1c689fd1662409c146828904de01a43be83750e76227410780a521f2030c1b1420f973a2e9c9fc8baa80d32194015823b071a27f45ce8289041e01a4af78ba70c5a104c5a9420f93fa0e341c58a33032227f41308b3102922dc2106c33f1bb106461c689fd172a27f419e8b8f07160a3401295930c5e20dc32e871d16960c4c8d88b970a8e0f1c79a83dc82671be419e83928157023c905407f80fe0cdc0c8407f841a0e2c1a2807f087a0d5c26087ab075a13f203fc38b06860d1403f84c10f560eb427d407f80fe04cc4b0820f07160d0c19883451b823d1404384dd0d52)))) (q (q (ReplayFast.packedGroup 6 0x132c2cb426784ce587454e42678c4e32420ead0591f11057609b815d12da06ba0e8c46b1bad06be006859527be3e3a0aec0010c123e347c381d1087a11b4206815d207a454425e84fb03aa07fc0d781c51bae3e3408e8f2303c207ac7998edf01ba2fe20ffc6a70c7a3e1c00080d10afe0bb47c88aff097258b20eac5290a4a3b7c7c781eb2ba905760e8846d1bae10f400086091f0e3e3428a8f8902ba3e3c2ca8f992ba905761f3800d0a4a1d4c0ae8f33037239b20e8c0010c120164ab28fef09ea13dc4ba84c3059643bc30e8aff004a001a0aec44f02b906b6227852902bb45e46cf404d94f20db453e400d801a3ccc0268dd71f1a2c740ba817d1d4903d616082c505923dec0d68f64809b01347c58163207e05747529657009611ac7c3800d1e6606cc7918f8507c6019c7c680f51cda0104045804d1f16089c4b68221208605f47c78edf138a04244ec415d809a3e2c0b1903f1f7504ee2648f88809b013407ac00d1e6606e4752813b1dbe05a47c640b985be4882036cf331f0e12ac0338f7d036a3c8c04681b90d5e01b41e88f8303a20bcc6cb406d84ce0a72026c13b009a2c746eb404d801a3ccc03681e11f1e076c79180cd02763b7c0268f851cda058c000804f01123e3421e84690a4e3e1c9c5880b1f1212646e3406d82763b7c05c804d1f0a39b40068f331f1a2c740b48dd71d4a418c21e846900da3e0c18383cd077101b67c3852901ea018c06d808b03aa01b47c7893b1f222bfc34f90f320d901b67c380db0116169c03686891f121264b13406d9f222bfc354806c8277058c0068dbd1e6503fe1e692c881db0c2426486bc81733df40b18001054653ac14e80ed1dbe0034799804d1f0a3e340b48ea508d23e1c25580670d5e39b40d98f23039e0d447bd8233017103b60b1800d1e6601347c282a3000253ac0ee815b005602e204dc0db2cca025a04cc4611f19013622a8e6d009a375c19480ed0e8101367368099009a026a04cc0991cda0a5404dcf650bd2127c020809b0e9e477a07ac4af095a3e4449d8f8e81371fd420540999cda127c06d8f7d053a1abc04c8f230136138440a80ed8e9a477a04dc4ab095212b47c38f8926623e3a04cc6af093e036c0068f33000202643ba8b1109c23e247c884a7095a03fc7c78f830a620c3c0cf8f7a8133127c02080db102e20543fa874d01320b041628f7b2002178c205400d8136003205dc49f107d02d67c886891f11026e04d8ea502e63e3204dc10d02c60572039d5630a2d00d63a28793226100367c6816d1dbd000600080b51cd9000603980c30002030401a8f3311823df404d8dd71f1a1c4c2f58f8b0176367c42f874905820b24162881d1eca3dec89f92671f22193c00684a91f1102ee04d8dd71f1a02fc0b18b1d02ea151a039c5eb09423e2a01ac09b1bae00d47c680010e2617ac7c585b1106205dc3a087450e9a1e4c2be8f2301763e14076849900e502ee04d8dd71f1a00d438988310e821d342f591df1f15026e0758e6d0bd63e2c04d8f85093e3e340798f330b6203d47be871301a6477c3aa881d0d5e139204dc09b20f63e1a04dc0eb1cda022c0798f3301ea3df47c680010bd63e2c069809b1f0a04ec24c8f8907de4c4408e85511e46071c05d898703423a9408081091dbe05fcb6540bb8956019c2d8878b0f0e1e0440e80bb0f1a388c18d81fe827717ac7c584ab01e63ccc0758e6d1f1a1c4c05f8581102e2054879874d1b723a9409d8009084214a40e9cedf02fe009a09dc0eb1cda03b60698096813703cc79980eb1cda1c4c2f58f8b093e01042c088170fea04ea03ccf2300e74d947c440018bd63e2c7c780010b4e3e32006c7130bd63e2c0698d9d0d5e4b0a000cf8f00023e1c05a8e6d00f23ccc0798073001a3e22039c0f31bae00d403985eb1f1612b4389934501f23df40798dd70116019c2f58f8b095a1c4c06980c3017e127c2d98f851ef60fbc177848f0c7a026c3d690ff0f5e1d0c3ac93331b3e074c76f816327063c8a04dc2c505de019c15592b504423d944b8871b1b42074c0eb8f23022a3b7a03cc08b00ce17ac7c584ad0e26034c0e680790c4243dc13d8dd701ea1abc7be407980e617ac7c584ad0b1e375c07a8f7d05e60bbc7c18f7b00f22054404874d01363e241f384990d4a03b204dc5eb1f16034c060864f0b664f047b292670582026a2d9c49f132e0fbc7c2458f8bd63e2c256871301a609ec40b84a109bd09ee01a87130e861792039c0670bd63e2c256871301a63e442d98f7d01f203d47998dd700e63e241f3849909be09ec40b88150efa202433d40739f2216cc7be80f51bae03e479980670e2617ac7c580bf00e6163c43e88170e86367c0b186ef10d1163e2d98f7d01f23ccc0e680f51bae17ac7c584ad0e26034c06186730cee19347c2877d107a163c3ebc55110151df638980bf21e61d0c7128d9f1dbe058c377c1710a8d01ce6eb80351e66022c2f58f8b0e2601cc39f85e48b67022c03385eb1f1612b438980d305ea1ab43948621102e204c7998743108a3e7407981d71e46375c76f8d9f02c65722077c5251f1902d607780eb054500067c78001016a3e241fa85b31cda03bc37745b39f1e000405a8f8907ea16cc6eb80f50ddf3df417a82ef0dde3e422d9c5eb1f1612b43be8f7d01f216ca3bec71300f2205c38dc7431b39) (q (ReplayFast.packedGroup 6 0xa547be86af05961bc426e40b580263a9413d81031dbe041479181e3020202ec04d8f8b012600047b282a104960b0452c82c91efa0c0c1a583bb016a021c0ad40b580263a940068a0f03063e34799845f0b6213748f586a9093202d2125c2a11eca004c752827b020a3c8c0818edf002a02ec04d8f8b01b600f400680950e9e1e64416824b0596283c7c6845f09ba18c40c182df0a9d0b2e04395c88537375c00692c084f73e2c2508f8b01b6004c752803d001a4b1211cc447080e3e1a05dcf8b1f0a11547c58f85001a004c75291df0e9e1da406d92bd002e02ea04dcf8b01b6004c752803d001a3e3404d8f8508a6477c05d874f002e457204dcf8d0d4e3e2c0098ea5007a08e47c484990952117c04d42398472004c11dd2a9209108e67c686a71f16036c0098ea5007a3e1c22384ab013612647c483ef04723ccc11d855f0a3108ee7c58f8709563e3422386a7001a3e3c2d3966709c6375c40984b703a63b7a11cc4ab00263a9401e8447013612647c480db001a16c471188190f2607ec2be81cd047101e62d5807884733c8c08e8f8e83a707740c1815e83a31c5498441c7a0923e1a0bfc00d06120c547be8f830277038c8bd40d5938a556c95e40738ace10ec369861a80a33c8c0829336809b1aa4b334047801a07ac0f08edf0f863cca01dd5fd22962212013c44d1f19004e7c68027002639b40008051014a4afc006803b1f0a011c7c581b91e6606dc79181c70b4203940fd87910e8657f46eb8795103a43cc3c684530b7a03540398f87009a21aa039c0732092137c24b8f8881ab00ec4b64073895e12a47c88f8927462504a1c8f831ef618f4900404780763e140098e6d03723ccc0db8f23038e009c2d0800d008e375c06e81fb0f221d0c89c4047802639b402880270002011c25f846b014a4afc27c40479f0e00ec7c283e31f1a11040098e6d03723ccc0db8f23038e0144013800d00020294023921b208e1d4c7c74047858216840068f7d01c607ec3c890f30f3227147c782e1208e3d9416d80471ef608948e3403b802639b40dc8f33036e3c8c0e38051004e000401d813b00e608ec6eb40739f0e168400680dd03f61e443c9874300e63d949f68097889e3e32039d59d2cf60b641708f7d1ef63e94708403b802639b40dc8f33036e3c8c0e380270b4200347c580e503f61e443a1803b00e6375c4f6914280e73e2c01d8f870956004c73681b91e66009c2d0800d01ca3e342de844703923b7c0bf90f08077004c7368051000200ec0e88dd68077004c73681b91e6606dc79181c7004e16840068f8b01ca07ec3c88743228602647c54013804e168401d8f850026375c0398f33012e3e2c04c807981aa00346cf80790e8a3e3c3c988e8812f025c79180731e66004c6eb803b1f0a01640138f8d01aa1684006800102763e1c2278d9f0e821d143a6879303f625dc0e58f8f1f0613044d187ab1ef60a6c7be413b88ce12fc5c3952d09f1025e0398f330026375c01385a1001a15f43c887430d96367a039c01300763e1401381b31e4601cc0be8ede80e700340e780730b6a3e3c7c68f750ee21e0c9b385510ab640f47c4407396a23e2c6eb800d0e7e02646cf401380763e14013800d1f1a01cc04b8f8b03a63ccc0d990631e4610f42348f87095605f476f8529039e0424009906120de0bb47cb8aff027622b20e9c0971f16009c01d8f8500e600047c680930b4200340f785bd037e079c11c8f87088e12ac0e981c983921f0c294815d0f1908e602c81d188d20bba04bc03b04763e12039c0db01ae3e2c7998211207d00ee04980270b420034000803b01b6035406c80d71f16375c7be8f33042208242da90631f1a0a547c784e708d63d944618f870bd2296411c832b1bd2286a01dcf8d080200ec76f809703a2375c0bf807283a33c8c01385a1001a116c6cf87450f2615f40be8f32812f00ec76f81e323dd00ee02080270b42003401d85290a4e3e1c7c781d103663ccc3e1878f0e9a025c24d854c83a33c8c08481cf0082128c04b874b0f0206842a890490ab23e2201dc027133e010400682cb10021d4413d91df012e3e1c7c5849b1f1241242a8803b1e46073c197403ba87212fc0138001266206cc7c78f332c9600ec0e884f88597009c2d0800d20be1e4c21487c31e4606cc799427b87c6110402085a1001a27044e28425084226647c58f8f0bf602dc25c8f890b6a3e447999237058201ec7be82c52d623dea0d7cd9f01aa484a0aec7fb0ede108400b815080f303940068d9f0e821d143a6879325a215f403c4027801a05747c58f8d004e117c0d782ca83ab149c13d41af835e3e1c0ea83ed02ba3e2c7c680270b4e09ee8f08f8e83ab0ca46eb815d1f163e3401381af1f0e3e144b6827b001a57f43a4881d110a0752194c0270002012c177c13701110b2e09b8a56835f3e340ae8f8b088e009c00d813705dd013629482ef02fe3b7a013c1371f1a05747c5800d0596104c1948469035e009c217804d0b62169c799925b1f1d01365478a930c62015c76840279f1a003450a89f5009a03347c780270a4e3b7a0d7d053035e27d47c943299f1a05747c5800d1f0e0bbc5328a7509b629ec8778a7d009a383c01242ef8a4a14a47c790f11dbd0b7e2d88f3285973e347c5800d1f0a25b423790491f12125c534827b8b62169c7998f8f03c2) (ReplayFast.packedGroup 6 0x3b47c2400b807a3e440548f8303963e347c780491f1202440098ea50002002c6eb803701ba20c407a87410e8a0bcc17c874d0f263df447d807b008e079c73685b11e460b547c585cd2b3a3e12005c03d1f2202a47c18f8d1f1e07bc0248f8900263a9400080db001602d417982f91efa23ec14a81e703d63d947918195020a035481f8f850bd20f943de84090ff21db206ac0131d4a3e3c01e8f91000202a47c180db001602d417c88fb03ce3c8c08281eb1dbe072c7c6800d1f1616c439581c91f0a03647c3400b9f1e01247c4800b00ce3e1c0928f8b01b23e1424b80d4824b019c7c381018026263c235934123b5036e7c784cf01ca035c0718f8b1cda3df435c820d25e902d601e8f9101523e0c7c681cb00923e2404887590e9a21143c6807b1cda43dc3fa800d219a04ec77585a11efa3e2c4b4846d016a3e1203dc1cb00263a94006807927ca04ec0fc82c11efa0eec03d403d81523e0c0e58f8d1f1e01247c4809100263a94006866b060202ec7c280db1cda00f406b8079020203d44c78f8700ce0f9c81d925510061e3409d8f7c81eb018407a410181b639b403c80bb1f0a3e347c780ed931e11347c340db81763e147c7800101b610f40558f8b098203b4ace40db81523e0c18081cb1f1a01247c4809100263a9406d8dd700c200dc06e80f590e220c206dc0bb1f0a02a47c183011f1a3e3c00080d91f0e019c06d8f8b0982567423680ed860a411c27b40db839601247c48091001a03942d890cc81b311a491840d580923e241f280131d4a011400684050fee1dac09340bb8026561205ac0491f120f940098ea5081217a49018f64815302a4056c0130a3902a67c781ed000202a426088bb1ef63e340248f89131e3e1c1f3844d11461eac7c888511f022bfc7be92b30d562b3a054cf8d1f1e01247c480131d4a00340008f8b00f216c473688a31f2202a46eb80370076118441896671f0a1cfc35680550f523df405292e924060b047bd8f65044a0c8a054cf8d1f1600047c780791cda228c7c880ab01ca16c40548f8700923e241f386a9256643cc40b8e22815300044518f9103da01247c484cb0152034445d82ed060e3dec7be87290d5a206c2b488411f0a1a1c1f6846923d902ae7c6843d08a6111c7c292311f0d02a60248001274607b445d88508137000435786a91efa3c047c840759f3e1652024c013047601d47c78f8d1f0e14947d280131d4a01247918105001a03547c293851f16169c2ed85510c2e2bfc30e8a792502343203ac55f00e7004c28c404981523e2c7c680731f1e131c2b1880b1f0a004c752800d00923b7c08192bd0eca1fec4e081c6809301cc7c780751cda004c08a81b5246601d4736804900e63e3c2b18115098e079c8c584911a220dfa039c0a91f1601d47368f8d08f6004c752800d0b4e01cc0da8f33039a02ac07281fb0f221dcc41689c91dbe078c08a82390136000406880ad091d01ce6eb80e100e502a60548013255102b631e82ed0092462c01882c10562088478f8f7b055649bc0bf40ab8b5200341f083ef07ea3e147c384410a4a02b2054c00100ea39b40548f8f097a3e34006880b209212340da8f851f0e0f8479984410ea502a62b181e7023a1cc401185df014a198493590472225026600081dd0306022400f815a80eb004c03c93850a3901ce7c68f8900263a946eb8037001a01cc7c5846100ee1cfc3a287fb1046026c04c80748137169c7c4800d098a3e1c292854a8133004c954880a80e715d47c680131d4a375c01b800d000212f403984f709f610f403b873f0ff61dbc4e48edf013245443048f871f4a14940ff8427038a07a457f875b1f06193c17c40999f1a004c03acf85138a08ec7c34073897a15d47c680131d4a375c01b800d000201d439f87fb0ede272476f80991f0a27147c3943920920fd45ac85510bb24ab479180730ace3d8c6fc956304163cca04cc0132709024e04c8f6505923df40498a590026000404d80a920aa283a054c3030582577c1a5409b813601e204cc0131d4a00f400b8f651f2202547be80790132026e23682a081331aec27a409585920bd43558ba2802f01e40098ea5007a005c6eb846d052a3df404a8f9105ea1aac5d180f509b9025603c80171bae0254261846d0026475c00d8f8701de3e3c0f39396812b005c6eb82951efa03640098ea5007a0264160809b0129026603c80170132375a04dc0131d4a3c8c006874f0ed24f1a04cc9fd207e11b402d8f0b04a610c200bc07900263a9401e800d00e2367c439873f0e821d143ed87fb0ede43043c98ebb002e4f1c79140179efa0b0402d80131d4a003404c809b1f2202a45c38f870432005c09340a99f2223d48a88f8914be3e1c23383ed097e539c2cc409b801a000426186b90612327497a89f7077616840548f3281333df4160805b0486004c752800d054e40041698233072e0c0c2f785ed1f061adc7c7809b024a0b343da834928a21a148a98edf01323e4204dc0131d4a040408189311dbe194c04cc1e302a901e612582a30496375c7c5809904960a6c1608dd7017602d402d80131d4a09ec0828f2302063b7c005810101363e2c06d803d001a00040d78d9f09321d0c7c483ef126204741198f8f1ef612b403c8f3301da1c9c7c88f8303b202aa125c0b500263a9413d81031dbe0414791809b1f16))) (q (ReplayFast.packedGroup 6 0x28c40548a330132025c51640ada83e0962055c0ab145102a651481870152059a055c57314560e945168099146602a64f18a2511ae02a451a81f5253e50ec71c8a228153235c5178a2d0c52289a04dc717030e026c8d38a2e813718b451340998c62189c5188057145d025e31b90d7144d024e4fe8b5280f757342f94079977a37b203bc5d50bed01ce1db83dc80db06ac337875f2a560a9c23d8067818e0e7a028cdf90f1101360df869101e20142024c2af076a0e72023cb6321be011602284f116362bbc34b8024808b2ea462d8b7d008a37a4a428047208a17bc4b64047965e2d040128f2f0752197c2e9866b11221954ada8575046650fc018404598b62df42858b93165e09845a0902b10fe40bc5d493e30aea4a2a01dc02f004609b201bd593041d009e05182e6802f0ea49b04013ab9244bcab18566801b514c3e487e70dda0d3c3e388210fa21b3c2cd947d1bba55e483a931305fe0c740eb852b0976169439b400b9f42180c8094001801a004c75280491f12002c79980170002375c01b8027087a02ec7c284671f16038403b8741218200ec24c8e6d036a488c791403b801a00046eb8027087a004c7528037002e02ec7c284671f16038403b8749103a01247c484a91f1a002c79984df09c2169c7c781e10135009e00b802708660fdc0394027804e3e140008dd7002e01247c4800d097e132c7c58f8f08ae57f401d801b0e7e15dc297402780263a940008dd7006e005c00683ed23ae10cca798f8b094e132c7c88f8f1f1a169c0264001804e3e2c7c6845f1f1a005c056846907da002c7998001009e02240c18edf03aa006a013c01723ae02b200bc00b1e66004c00b8045004e060c8e440279bae011c0098ea5006e009c0248f891f0e0034b15404580923e240138f8700ce26644008823008a1684006854b1f19019e0058f33002e10f404c89ec808b002c79980791cda06d47c58017008a03840738dd71efa1e7405c8d9a808b01247c480271f0e2664402874900163ccc03c8e6d036a3e2c00b80131d4a003400095071bae1e746cd80a5066e01b2013c0271bae002c79980171f0e3e3422785251f1e019c00f96cb0422002c799801703ba3e1c04995d51cda3e2c02a80451f09019e7c38f8d0a4a3e3c0138dd700163ccc00b81dd00f63e1c7c6844f00e6005c08c80131d4a00dc0058f3303ba01247c48f8707ce019c048800d012639b40da95d51e463e2c08280e1008a01dc7c2873f07e21c8c11080308127002c799801703ba575403c407b8422057a013c00b1e66074c00bcf871dbe254c00b8edf00923e247c3807b004e266203dc0131d4a040c0248f8907ce12c400680010ffa2004404905f0906364c21496231f1e3c8c7c188a3072e2142023c0971f0d01160058f3303c201247c484b1001a57f4070873f0e9248fc3f8881d1ba612041b3866d0aa2444c7c840179dbe01247c48f87002e3e1424d8e6d00263a9408180491f1212c40058f33001a06d47918f8d039e110429492bd02ba1d9200bcedf002e3e2c7c3800b1e6600040228e6d008e375c23680931f1e075c03d40938b6a560a03dcf8d0a52004c75280491f120034ae38779100a11344cc404780923e2400681ad1f19011676f80171f1601247c48f870962002c79980131d4a00340da8f23039e01147be80471bae00dc06f8f8d089e14a403b815d0e7d011e5fa829c808b015490d92210d7616e427a956108da065a00bc0131d4a040c0248f891f0e0f9c033800b1e66024400680010932125c7368f85245e06d479181cf002e039c7be82d505ba3e347bd8f650a524184112872c802f073c0098ea502063e1c0058f3300923e2400b87710ee61e0c23981a105da156c7c781e1115e133c7c882f505f63df416a8f7a802f073c0098ea51f0e00344a995c68017003400581cd002e3e2c07285ab03f61e44023801700f239b403d8f8500020154052804507da106c08b9580808f005c7c58f87008e111c7c6404780923e241f390f3002e3e2c023838480f7005c0058f8b0b5601247c484b3039a003424b845501ca137c40c879303f5011600580171f1616ac07280491f1212cc0098ea5087a01ec7c2804507ca125c882407b80f63e1c21e801700163e2c2d581cd00263a942348f8d007a375a03dc43d002e002c7c581cd00923e2400683e71f1a14941c288010f263baa028c30521f1011e077800a802f02b40238f8d089a005a023d1d71f0d005e7c6800b039a07bc0098ea5001a00042d4803d1bae013c236903f032a005c0fd80d701c639b47be8bf52b3a0cec067804709ea045481b4017801607340248f8900263a943c7878300a21e3c3a680170002004c752800b039a16a401e8dd708da5674067804f17ea07bc81f8195022a011e024829d02aa0cac90d92e9097e2b7442894bd15fe329a00bc1ef00263a9400581cd0b5200f46eb903f032a39b40dd81e3002e004c75293e51eca024c8a381551ef900f601b8035806a20c2005c0491f123e3c00584b109523e1c7c5803d131e3e1201ecf8f00923e2400584b11f0e12d47c8803d1f1a004c75280471bae00dc41887450f261d043f980b7094e00041f2840508fa1d1c79181e702fe0342023cf8f00923e2400584b11f0e12a40808f8a807b3e3421e923108b23e12005cf8f001600f40558f8a807b3e340058f8f0176) (q (ReplayFast.packedGroup 6 0xedc1da821d09a61a4c082421d868a1b0c10e930b076e0ed438e94eb0496022419a80210d260a12125c3450d86087498583b70e3a0ccc3498334805b19fc0168f0e847703945a9423987da526210cc06f04320832119d063011203ac0df42239946356210cc3ef028d083e01786610bc20ad40ff420d80622454b0b420b80b255a20ffc6551c7a19620fecb0d04b107e653985611a5907d6496839a83d33b2c0bb8dae83c7419cac08a5283bb3c1c17141d982c6052420f853f005a3c3c3808eb483ab27f45d441d3829200320e8c9fd16d9073e312862909b905c6279854302e1072e0068541003505ee29e8d1a82e352742794071824200e4038851920d6142c6c84071800e189428c906b0a16564201cc0390396073c0b88071025b183c3188d7080e30744038867d0c563452038c1d113fa00dc1a781cb039e161c2a0812d0c561bec43f88870fa21ce41bd817b04de01c445281af042e07f2096c1d1039604b40d78217192635620e8c1cb13fa18c4099812d0cf9073e0e88631039e183a0e8c1d11ae2052468a41d18c4e18ac6b881cf829219f20b8c121039609f401c817100e2373a0b8c9fd1d8e04cc2c38da302e209440e7851c82e3072c0bd877f260900e60e58039024207bc0b9816502e207440ea827d1df64aa40e989fd02661f7c6aa41d38a321474ab181d283ab001c01c81d50a3a074e6d88efb0522074a0eac1ef04f907460e8851c83a736c47728469180d07464fe867f1b623bec0e7c7a51ec1072e1338aa1152e07263188006838f372c7608ed480cf06ac03341bba36213b483488d7053227d4a0e41af93fa0e4a0cbc349032b0ebca284183801a060c46b86291439060e332941e801b060c26e800d14ba065405584f2832b060c26e819514c21c5400692af14b906560c184dd0c4e015c52d418383061a9c58c800d06d629720c1c18327b6296c0068a5d0c4a1c3c2794183948a28dc53189fd012e060c27981950c4a296a0caca4513fa025c51b8a630752060c27994d51426065418b800d14ba1e2474f93ea832b003452e86ed07b6005c7868a5a8307003452e890714260f2c9e8400d801a298a05ac5d1016900364fe8097032a291400685e31156229c07283a9069e060c26e866f2a9e2d6c1e2859b112a0c7c11182430f92284cb09908d0b8a010c0834183832e00342f189fd012e03940ca8a4503061c5433181af0cd619e43608a5b052654f20d7c6630dda0d3c2cd9419002e090c44b83172a761f5443c8cd8832f00342f189fd012e03940ca8a450306065c26e81d1213e296c36886791d3257ba0cbc34f075219bc5ad83c50ffe166a006c18309e600340cb93db0aae296c0d6c62509b9065e27985c914c627f404b88ab114e29140cb8249048a06b426e8a37020f19bcaa7834f0dda22543e4885b10ee423432083eb020e470a0d6c1970486298c522800d09e6060c19d8371146e19ac1d486ed27fa0a9c4684197948a003453189fd012e060c0cb84dd06e2423c51b4197948a27f404b8a630cde166c51b400d89e6172453189fd012e22ac4538a13048e0654522800d146d06564f181838c7a0094530417f8cba22820b3c41f201d0576a318e9482ab133c03a414d8a164bf494581ab07de551c855955481771a3405d413b8dce54fa093c1cb02750496015891c8233011c5d3411580aa2782082c71f13f5040e3308e0a8203177c21540f58de60532078ce350d9a5192077c7b311ea0a9c81240ed875e51f2073c5af20e103965d984f301ce03b42b88bb70e4a0394a6282590daa21ba076c35d27a2241c6c5826504a6384c4ad40e7978636b40128bb30cbe15c42b98bb7003a2ee2072cf3f2c29036eaed80da81c30e446cc40df97de35841d48c4a81b7174c0a391e512e103562e58ea6802703645c580cf01aa004a06cc0cf01022e242ab80128103033c00980811716035619e868f1705020600980811706033c19b89d504be3a6a040c0cf067a2e2c2f186a7019e02049ed8b84819f2c9c5c694b9019e1ac40548b8901aa2e0c59c954f01af225442d806c819f004c0678b8501ae03645a480a90c662e2206cc0130cc2033c5c285d901b61bd406c8de30146089c01782b50cb20e2c24640db8026198438580a90e410366009866100ba089c15a94cc81af045c5c140a981522e2c0678057170903560678b85022e004a067cb271672004c05c8b8b019e58f404040cf81722e2c5c68013018e033c5c4885511324ef2067c0b91716004c48395db2c2a57fc35886d9018e2e24316952316920a9c1c088e2818f097c5ba40b9802618ac012862717120adc3df8b8281531c549cf8013971a02dc5c480a916720cfc0098b8507b62c9a054c0a913c62e2a05bc0a91716594c12c401384b217640548b8b0dea2e3405b8b39017202ec19f861b280e2da420e8b2720a60ea41378391051a0a449b1809716e658dc0a480130d7e36a205dc6f50e2a3a7432e944a817302dc12c868d067e19ac59c8b8d29d22c9a05bc0a927b62e2a05ac6f521ce17d2054c0a9170a02d43158b88816b02a40128b850156189c5c140ab8c1654b2054c0a9170618c402b8b88815309646c58413169254b431b8b88813727f404b4099882636b204bc835012e02ac0548a27146218cc5164097812e02ac04d8a30812f28cc04c8a2d0156025c51840a98156) (ReplayFast.packedGroup 6 0x9ca01ec003067a216c048808f252e27cc949871f007909ce001833d1102216c048808f04e64a5c4f980031bd2090c42d808f01224a5c47387b304f7022c04782d084e7000c19e827310c6234c2b9904511b109ce13d89fd04e509ee001833d11021ecc045808f05a2090c13d827d0f66023c04582d10486000c19e87c91bd2249c4c2908d035615cc09081bd042e272a13ec0031bd226ca13dc0030ae237a44c2427380060cf444087b30116023c480891b04db37a4001411b8236244c001808b011e09b446580c91296065c3da83af05a109b60018025127a0e2c2b88942833b27f446340c98116023ca7e408da342514202fccaf141500164fe89108007000c14d808d0f6e1fac3d887e3033a000c4aa805f11ca0014048808f142209b4504831f252e2814a2080c884db000c002808d0f621f8c1d289ef24ca592c502408d8006017c4728005033a2554045808f24e228241d289ef11be09ea02fc00500060674046808b011e09cc0d5838b1422281402f8e570e1a4afc50489410cde396a02fc003033a09cc1c58a0504da215444c8a1112aa028c02f857527c624ca139c003053509b600180050122023c93289ef074a0b2c504411d825e0832002c26d00070674001800480df0c7c1ed4005800a01ba053c34f1c650016002815904b10016b1e8004807b00f44ef400580de0014053827c823727f447640a78716029c2b9893c814f00f4048808f0ae6262c48c86ed07524ffa002c091011e251c4eb89df071600144e9406fa4da0a5201ec573132900d605080a30716068c0d382b727d60144107806f15c1001694b88551132553c4914003814e003c057808d0122023c2d08717000658f4a0f800505b6046c79281b7036a3aac79c80351f66170c21e8173007a07ec6f2879108da1da43de8fb082373cdc08d855f24ed046e38b8f37023606d4167411b8e2e16fa002cf37000a36140d58e730e2e0472002c2bb0e1a0244045941f05ae39ec38b82c11d1a001474785bf0b76517410489491d2209cc7438525072e046c7414273814e0044048808b097e26e48328e6e800b022c04882bb0e1a507c16b8e7b058216841cb8e83000a3a1c26585ad1cc2085415789f6800b1c3404580911d1a16840d382cd0e1a029c05980af0162024404581b30b6a335c0028e8b1c9e111c0b48272859b16b473042bb85760b340df42cf8b761cc4a1e85110acd0b3610a82090e2e0abc4a242bb9e6e1c5c0d5811da2d25112001c19d13fa000a01ac717036a3bb451d916280071c5c046808b011e507c0018eed0b760e1c0d981b91cae1c342af864b24ed000ea0f82cd09ce000c2da8387011a022c04781b30372395c386864b16661242001c4ef0e2e16842df931b023a06dc001846d27b1000e21e800326624d9423a4003800602bc048808b1d1a398401a8d94823b1c5c2df84ef2636079c26a84ed014e003c048808f0386462cace90fb21f23d640118669023a0aec7558de51f6614d47d842cd859a1294a0f42cda83e1c5c045808f059a0b3c1d2865f234e4c641a082d3127a26344c59271251e548a169c57112c618b44df42cf859e26142b8956b13650b3e04680910116023c2f188df0f6255ac41982cf12f225f42ae8994859f022c04788df0f6a0d242b89453123d0b3616688d32ad60aaa166c65f11a64c64155c57111a906764f1819c84cf3f64158419d8556099c0ce8f2914090ac633082b711f10676155819d0746099c048808f142224cc37693ff15b22822155c8e5055628140ce83a304ce024404789fd121e0ac44f783a5141224cc4d486f327fe2842165d29714210ac6045808f10c10aae47282670116023c7bf89ef13fa243ca7e8932833b09ec1338dff066e239450882671bfe0c5c048808b011e0d144998a09069e067416782470f6227bc3f18f7f252e281214dc9c30ae2264214ac9b10ae22602149c09101164774737427d8ae62632136c26d13b509ee4fe890e84cf099c4f1826d8ae62642133c9e313b5098e2f1821d067a00941318047043a099c31a8ada84cf15cc023802504ce087457585e30ade2ba42858cc70356145c764841a84cf0874012833d0bc6098e12a8517210e472c0f2c1350c7e25c41744135856e198409a8eb303ca195a12ac6d70a161434784421d867a087401282672961092e6ab8c34843b0094133884b004a099c023824b29c2098c10e92ad034e092c19e802504ce1be434b82b704aa06bc009826d199229a4281854102924a14a1985c50bce18e4779426d834600942b88a810a823cc4a198fd90486332a131c24b004a099c1be421d849600941338263043a011c872421d856e0872131c24b004a011c5758cbd0d2e0adc94d8a69073a0d342a08522849715cc0128267049615bc65d424b8ae6009413388070ade21fc81794c319a908761cf821d0db63ba210ec263073d011e0238627043a092c67842679b1a331c0d582619c6e24541cf424b843a011c02b824b100e015c3188d2a849727f402388810f9218c45d49453181d087631380471ac2015c3188d6a808f0cf44fe82c104b205643138631008e091c10e824b00ae027a125c3e917e255e4626421d848e027c02b83390a725412023c6310c4e004c023805721c105662858cc7035605647648914829b053495541059bfa4c2c1db83b51242058c1a286c32616))))) (q (q (q (ReplayFast.packedGroup 6 0x2be657814e8157235c5bc40918a7e151467e408f82a64092046c1fd126900b6a59808d1aa600b464781871a8627f45c08beb11ae352443783870da6048428b908d08021f3442786251d2a354479e8b0a811b00b4647808d0132350a046c08d1616011c0168c8f004a18c43138d5100523522046c02d191e1a3c6a1863104c63cf46a8402d811e354c01696551aa218b4046408f93fa2e040478637004a18bc31a8d5117d619746a48d432c8e50ca016c02d1aa602446a183530c6e3542048c02d0c6a354a016c09111ae34246a4841f151a023c5f5814900590246a5b8d38811f02440478d53072241a468485371a710246546853f1a11023e29e8d08811b2aec6a4408b858a0b247b3407381f2230a02fc6cd223d016e13185a103f5015e2608e08807b0edc0d18073037a06fc975839c801f2a2c0d58a8b0a16260c538800f190a2a2a00ec2b70bb20144133907c801f003c5288573208a2a4a007ca8b155e007454e800f155627f404b83bb007a2aa41c58a2106aa0f1c521403d80da215444c954f1485007600783bb003a1c84309401d801e06ac555801d063e2884483825f1c8d007600789fd012e00f432f8a43003a0614a3e403d95562aa45ad8a42801f29c42b98a932c964c62002c1c702da05dc6da40038006017c02d8091120e239a001c003007a003c02b805f1bd2090c02d8005112a02441d494190cd61aac74091d90339017e02d8005000600f400780570c560d0431888950122236c3c4945713e5016e0028003007a003c02b86310fce0c7c93189f3000600f4007800513fa022c04792710f6a18dc048819704e5003e00280570fce0244001803d001e249c32f890711920c7c1df83a31b5a18dca4a840f122d003e0028631000500160488003000a24bc32e800f124e00469508262801f001449780571102024400183a5124624dc415877b122d001602b889511021f9c3e98091000600f41dd86f9001e02cc057902b000a0ea4a0c93e30cd615d400885fb0c02016ca9883751b5a4a5447a8527204e00040d7816302a21de4421931303de16a42c6805f0aa240f42de405f800627f405c401180ae220401e800320561f9c3e980910c7a004400780b3015e02c434388670ee61e8413b83750a4e358c0a8405b8006015c3e986270c0254c40ca40058006016c1a0862713e6000c0488de91b5a036c00288e7000637a4121808c80b7283404885d904ea3da447380050192014c4f9405793fa024402d824300ae0ba49f580a3012200f41dd838b041e0adc02f83090a661b6447e814680b7024402b87c9000600f41dd805b11d6241c1af811b069a4afc34c812c80b71f24a28810300af27f405580570f66000c02d81b111c218c446d41b1807a022c04792711216091c4f5405b8f66016a055c7b3000637a412189fd00b709ec3e488c728a2232202bc0910cba02ac950805b0006015c4e588071335015e001862700ae0d02055c0ab0121046e00182630575016e4fe811b00b61ecc01e808b011e1294463927112164a8446384a50006011c11889008237016c43f902f012200f41dd89fd0236033c1c587b88237024415b8661007a000c37c92a111ee046448886e5052a0ea44754103812200f41dd838b1021016e3e487b30116023c081805b0236090c1b2812125560b440d8411b80b6040c00187b30116023c6f4811b04fa237c0d8c2ab11a5046e04892ab0356331c09e812f122a42cc018405b820600f400187b301220eec045808f00b637a408d88df11a615c446a81ab198e203c85789151cea1b8a08dc7b3012200f4045808f11b6261493889eb0cba4a842b989ca80b70d743e487b30122090c11a805b06ca04840d8811b0cbe10444b29555090e0e5c0ff41b18f9251443d9808b011e237c464411b84f6236a081c091007a0eec1c5803d11121fbc3e480910236090c68b86db069a1b641b081032921046e04887c90006241c330945104fa18c408d897d131a15bc9508980823715c448f405f812200f41dd8661056e580c1c5805e81230094001403d8236024401e829a812302440d889fd1216000c6f4892f0486097c04688e0836300f408d8003119a2b04347826d004a36b43e2903d0b3256741a08989052506564fe89008123000c08d833d007a024413e408d8116023c046409182361a9c001833d0c6e18ac1a089fd01220094045808f27a2090c08b81b101ca065446741b18132000a048c2cb120100f6001811b067a024401e81b113d6086c82289d7100e269210dc2cd000506c600181b10c560d020d8c00302360cf4048803d0362266c8168637100e22e4102821b139506c608d89fd000606c482282cd8cbe00920d8c0031bd2099412985d1022e168c2f895eb12b625bc0d883b716dd0b2e00186f90232009431b82738ef623c20cac1970f6a0b42048c11b1b1e000c08d833d012213cc012862f0cba3a141a04091807a046c001833d1b1e249c0128ead0f8a272c1b49039117100f608d8881007a0654139829b10b602440478e51059627744f286450c8e19ac2e5834125fa5314a1c95c485970cf400142bb924e5144480429b80060cf413ec9b30ae22612139c003067a27aa0cac9fd11021f246c7800312160654497403d82362204139803d00060cf413e89e51e52272c2b98984852b1c449fc866b2c320d0213ec0030d1e) (q (ReplayFast.packedGroup 6 0x89406440b7a77a555c60c408f80da073c072406780ce01b426e808f0c4a0392047c9fd00ce2c8a036c0031342024a033c06d00ce13cc0d685c713fa1ba40499655001a041459a9453069e1f343e38821109e14048818e9480db019c27989fd0582000c049862509ba5954006808f2832280c44a81f70f92514c036408f8126019c279862509ba595400687150752000c33586010d820c5c1df87e90faa0dd40a4801a80db4a8405b406785821ba4049897f09ba19c4033831f002d019e001949500ce072c00d834f0126000c056809312fe137400185d31b164f4403d824306be1f1c817940b0aea160c0ff8c1680cf024c4fe89e31669000e4fe808f012601b426e897f09e6197400181cb16aa2d0c3588b4d0cf21ba42b88b4706ae51349fe847b054e019a047c09300da469426e406d93fa072c0018b350e122c8c03686b10cc22ac45aa831f26c653042ba80c480db000c59181cb166a1c2403684f325262ac418f8b5b16a901b60018b230396000c59a8b552a9e225442d806d2981000e00184f30396023c609865f0ae24c6460b408f8126000c279897f09ba1c24949865f011e035c56f95a71f56039400d81130019035e047800309e6024c4bf84dd0cbe0c7c07283db16b6325446b8ca6811f000c2798c710cbe15c498c802c80070d7400180d71ada2b940e58c23178a0d3c09584dd29aa023c1d182a7073a06ac1398c708257000c06b8ae5178a0d3c1ae8d6d0cba32cc2e488390802006c79691b881af072c06b8c1301ae024c09584dd0cba31ac1028679234a31a2102c0d700062b54123859b176504ae06b800315aa091c1e38bb301af000c0e5809301ae137432e85732caa003400d812b15b630645dc824720fd04ae04985e30036072c1ae8003070e21bc09086d30a2e1004785884d048e524c60e8bbf069e081206bc0d70ae615c400185e30d4e19a40958abf15b6569c1a78fab00360814006412b863e091ca3e8c85176d035e00185e30d4e19a40e58571190a305a001c661000632540019651000608ac63280932c7a13742b78c630036035c095422b8456000c2b980932c7a13742b88c830a16006c3e5800d1772044e0a481128457072c6558003812658f426e8661039608ac5d98c7118d62564609834f0cde1724aa783a90b36044c44a889d049209143e487ef2cb2000a089d54f022656e2115c22b0bc623ca115c0932c7a08ac11d42738ae200b211dc09311ae073c656422b8bc615c4115956b176d08ae1a7801b001a072c102956b182d081638481fb87520c820e5c9e30127024c0128093039608140e580930cba09ca0e5d52d13fa197c04984dd045607ec11d8de9048654d412984310dce09ec0e586fa84f70eec44088890f921fbca28835729ed08ee04989fd045607ec26e8de90486097c5588ae50b361aaca3e41fb8bc607ea115c09313fa178c0fd822b11021f2411d8de9048651445c8423b8bc607ec6f4824328a23dfc59a422b812627f42f181fb0cbe1b9ca4a86fb04ca10c40e54093812631bc6d3823b197213cc1158c2104f613741498ae3048e0f1c5e14293847632e4279827b09ba08ac00d86eb0716203c97e8cb10aea11ec754423b98de08ec09085712552323211dcc6f0456308411d87c7205e15c4646880f0aea2f0c9f18cb88477178c1ae908d047509f642e8897159508ae5d289fd16a609ec26e8bc3069e09f41d18cb90dda22dc006822b1962241444b87d5052508ae4fe8b5304562b8c45b800d04fa0e8c5e1834f1efe13cca2987c70fa20a4e842801a84572f0c13e871f04f64a4c27981cf058232e4376827b074627f45a9834f09ba001c1498cb10cde0f149fe822b05ee44041544293856217647ec427d9bfe0d0c19b8b61035636aa13dcdab2a5a55aa139c01109e509961328de884db0d6485940c98f360322133c4c3233108d618483d880ff01fc1ef405380a60cb2118c27f03a2086e65089668017002c30085ff1f3507fea1f89f083f7039459141d183a234540bf825f02fe074468a90d90832199c03b95db125107466918bd9202e3304686826718720ea44fe8b6d03a2225444b889d0f921f543f79451211a56e41df8c51078107461338c3902fe4f8c2ba85711a02074400392bf0c62347a0e8c717173201ac5794147a8324f8c25d83a9069e1fbc3e7873b077e0f04a28907501c607340a3417f83a22f640bf8d1f03f6345457e82671872091c1e38d2282ff348c0fd8d1502fe27f45b68afd048e2f640ff8d1d0b92099c61c94530f921f9c3e3902f2af21b3c98985a5046107fe38a82671872197427e8d2282ff07ec68a8afd000e011c31a802502fe006a0fdc1fb04ce30e457e89fd16da08d45ec81ff0f8e1f2481787e70435099e4f1800703f60cf468a41fb800e27f40fd8b6c846b405c6864231933a348c9f183a92626506425d83bf01c6073417a819c84371c5c69193e31c5e4c4a0ffd0171a1a0d3c1af836128a6090c0908d151bd20e1c0034105871a04120fdcbd9075e50cc0fd8099074a064c00d86370fc107eea198dad08260e9a083c6db117901de20880768007000c08341b1800643320cec0030e6d0656001869c830b000c6bb41538006552a0a3c00326f904b600193328237000c3b041038006211206dc00321ed0326001872e8173000c85c40b38006222a058cda50d91) (ReplayFast.packedGroup 6 0x144123802d01b203b400891a5213a2f8c36985c70a32145c090840126020d92076c02d00a2004438b80d911ae031e2f1875c81770144123802d016e34d41e38bde816f40340084099869e0ea439a405180a202644d78cfd005a014c1dd8bdf1a960d3c0a490851b661f4c39d87d50cfe162c3e4889d0fd24234a0c83bf078204840c281ef02e614744da903f1e290266016805329b207dc2bd935f29f102462a2800280a300b40288ac307520d3c00887170122014a028c05100221c5c0168053013202ec5f080b719fd02ee0088f3d0e2e031c43786d511ae00b405d84e7147616ec0f7857526be18945f140c780221c5c016805317ce02dc68240bb80221c5c05d8fff0b7d02ee1dd8fbf03660e1a05bc34f03f5026604c80112c7a000c01680b7075202ea05bc003016e02ee3198be6816f004438b802d00a60d3c31983211a090266008871700d600b40298d3d17c202643328d3f022633fa04cd41f0021014600880510e2e4a4c0288053005a2b0c1a78ac30752004438b809186422be2028c0530bc600444bf802d10960d3c1d481870cfe000c27a80511c6a5362028c09100a233f409c8b2c80a700b40298a170022026431e80b70bc6091c0568669234a2a1433c859b147102de04c8053142e00445418a3912fe2c1454440998132014c50b8247016e2a241e38a38816f014c50b824714ce2a1c458801101762a1451c85c7069e0ea4a29859b28fa55e46ee87350ae61f1c17a868101c607340ce852b28d502660298a1700222a0c0828a3912fe090c1e38a8880a70b045338a17002258f400885731502014c4598a8280a72a242b98a810022235c3128a8480a3004469a8b01018e34ba008c02d00a202dc01280990582014c008865d254234bc02880b702f2009404c82c100a60044620948d17c1026600880b702f2014407692bf013231045f08d2f0752340c67f4099813203b600880b7004a01440298b028023014405b80250cba004206cc00d28a5026634780b680a302dc0128179016e27f404c8051188a34fc4dd8b7d01b22c1c02382470b422f9c016945f28fa166c6ee957906320c740eb85270976067206cc0b700a2026469f862700a205e409a82b70cc235142ec878904ba185c28b4051816e02644fe81790c6231045f08b77005a1b9c1a783a900a22c0ca7b87e90fca220c3ea902f0df60d1c67f4051816e02643188be113fa2ddc0bc8c41005a1b9c1d480c9211a04843158d3b01da01ac0c6805113fe0362076c09913fa05e405b82430c62310401680b70dc218c45f08b7707520324a28409982f202dc0768099188903b607681cf17cd03b601680b70d1e27f41d480ef13762df4583819701da1fa444b831d078250649f181cd0976054c3c983af1bba50cc0b685a90f8503be1d480b70dce1a3c4fe81c901da2ad4a7b80171bd21f9c335824301dd072605b868f13fa0c7c55a8197112e1aaca0c4179816e0cf40e4817904b5073e04c80b6839302dc0e4865f04ca0c9a0e4c025016f00b405b8d41039e353c0e481d38c66000a0e4c1d31612341c0e78d4f13fa2dfc5f481c9001e52fc0bc8c470226353409a820f00ba23f20e9c1cf1a9e2fa44fe94bf16fe02dc6a08247078e311c0bcc71f042e00f42df916702f1073e4fe8b7f17d20d3ca5f80b71a82334c95f964b1612353412388390397100420187d900050726a5f89fd16fe02dc6a090551c8208443e594cb1a9e045428086db04aa341c6a686eb0b9219bc13e936917d102de05b88591a9e02dc08b800721ae06b63168002816f06b46a781c9005a02dc6a68be90dda241444b87d504b2064c00789fd16fe0d3c8428d06839302dc12c83a3297643d40e486d906b21c7ca8b85f50832104449a41c9816e0e8ca5d82590e3e43d401e8dff07320c0c7248b7a816f06b46a7877b000602dc58481ad1a9e27f45bf865f005a4e4c1218be9078e311c82294be80a7174c02941ad874a52fa0a1c207282904b626c8002801b0ea43e387c9205e1f9c00693e28257050c0f7860682372f844bf8be6820b2a0c9e88a86813318dc04c800281eb33fc4bf8d0481cf27f459d40e593fa2e5a032c8491082046c096806506e9035e01280e504da035c1d1839b0db618dc758800281af2ebc563831f0dc2035c9b040e58356442a06cc025056e19841ce8035806a0ba206bc637000600943538d710bb22ebc33586ab24d60efc5eb87e91a06220c5f6902d15de28f2064c7c70f9240bc3f386510e2103162e9889f0baa175c20c80e6817b11a4ac040b78c5a18dc003409388a6000a047c1f30205019e31281c8801b38bc1e040038006024c03393db19560034b28401b87521f4c3f3889520ea421407a83bf27c6506417f80e30b1206c2006cd37012600341d489fd01b20d3c033801b1b6615d440787568037024c55d81d30035003669b808f001a07dc38c935e811f019c55d809280db07dc9af4067817a019cb2880038006507c049406780ce13cc03681ce80cf023c03389fd01262ac44598b90811f023c0338003012602dc4a7806d159a13741d486711c8a166c0f78243109a507c9ae83a0816f023c1a780670dd2000c049894f00da507c26e801b016e225444b87c90faa51441b08ab30486048402180c9018a3252064c90705d204d412a863f0a35031642d85cb10ee1894a9185070a0a))) (q (ReplayFast.packedGroup 6 0x142441e858c801312ec17f80b904ee1e7c3d187a721fe1d343cb882f10920ab42c6868723ce15c42a986310d52215c07485cf001202741269024802f12ec17f852703ae03ba00ac88321361b9c1d487d506f2149c0eb8ab320ea5234012863d02da019400b80e305e206c4b6c8585002a58a43cf87a320be1e4c0a8805b0216207c42b401582da149c0eb8015045e054442b87330ee10196441909b0dce0ea43ea837902da149c0eb9075291a009431e82ff0976019493187e501df03bc2c6883d0ee61e84b6a40ef89760bfc29381d70aa6215c11691f10c625b6413b85cf0f4d019625d82ff01c601948f340eda41e421206dc02b1b91036667485710022142c4b6818f03564bf447e83ef04da22fa06bd2a9018d033e0d582b707160e7484883251259031e2b88010817736dc2ad8e06816b0eac23880028157349405883b30b5a3d5c765816f1b8900a605a8c3b015630dc0148c250ae215cc0088c350a164aa428b8121027e4afc8d28401166e2b440e880b7848e057205acc25005215cc61a80ab186e235c31281d0815700a405580b5022e1bd44378258816b00a44bf8c3b01760742055c65f0052355ca0f8c34805300a40218c3c805330f40148a47015630dc01282630d2e2bba055cc3d0052538c523402980520e3c61b40298df200a412580ab07aa30ea055c631187900a62a4800321ae30dc01286310c4e087461d802903a102a6379887a80df06bc1524043808600940378411083224a4b26804280df010c86a806e813f15c44b6801080df37a40214045826e0112021c0030c6a010a029ccc114da05245e640458f963904a6588f31d2e1b5c31f80550cb20af413c404380de30ac4fe800300a6010c5cb817b273a04849548eb68087014c03789fd0752011404f834f015250a405a9121273a4bec43f888902ca010a054c06f13fa014c022809f02c605c405a887f1112010e81787d10085027e1d480cf1a062daa022c05313fa027c012964b0006011431b8b12808b16840018637008a279c054902b0a7a3462054c34f0752220443f88890f9240bc3e887ef028e50649f1813b24c60f043408683223a075c18e81b080a7027c5fe802501522fb40ac8052815301bc01280d72c962fea04fc06f004a000c05480b510fe40bc412809f17fa2f5c1c58011214a336c7868bf6813f02a403789fd004a000c31b862f0716027c43a82751af1027e1d4809e8153000c4e888f302e1027e05a889110fe2224306902f028e4afc0224043a73a50cc021834f0dce2acc3f791211e5e0ea4448912d028e498c83a84bb05ea0734302827101c6036c0ca928480df02a419e800313a20cf403780111c6202a4037833d2136027c008887f104a15c465f8ba114d5027e19e910a80df0cf4054806f015650a404f939d067a442204fc09f02424aac0d59554816b426c76c40aba08a321401240a982ae027e7288003013e0cf431b8222813f3ca4012406f93fa01b419e80030c6e2e4a036ce510402009432e904480a715bc00840518ae22d72016cc2d18950046037802d0152004438b805100de01b45248bad00a6000c2dd91a7188630cc94c809e815301bc02880ed1886004438b806d14922eb402980031866518404fccd129ad026633884fe810306a427a406f93c60042029c011030e00440409069002202044f188d70e2e014c04c84ed1fee01bca2381ba80df01bc4fa409980a2310c3128c44810300444f1802d805a16540288c33187e2eb42bd806d149214ec0a4867f1e3501b6070801080a7014400889e3188101464fe801100a2014c5bb897f16fa0264040871700da000c8d3862d16f10266028950a80db014402990d716ed014e4fe8051164a27f4028805316fa0044a8986250155014e008963d00a6058c03689fd00a200445b3871510de235c83483870da62de4090851703b2000c76d84ed1b8650ec037cd1127a901b602883bb13fa01b4054405380a2014c04d406d8b4200b402889fd012e2dcc0364053acaa0042028c01100a61b1402840538022014c016806f07521bb41a780510e2e02d404c809e816b0044016806f07520d3c02893632af20ddc18b824304de0e4414e409f80222aec18540998b8e17ec2f187170e2a1f2c2808a55047d01be029805100220e44b2a9053018d014e02881370022532c3e5805317a62f8408d897f030e064c1348003027213d45ef8be32b0214dc0b34053805a0144008806f00a6027c0f7809926be090c3068b7507d1027e0288011026e06f4956860680df1f2c36d871704224f9c51d8ffe80a70ea41a78051026e00440298cff0c1a34bc296812b26bd014e028813700221f2c0c3800304d218b404f405181b2014405b805300de07dc0168011069e1bb41d48099108e38d4121826f19fe061c05a40d9978e01ba028c05300de07dc028802d048e0264a7c40b780a2014c06c806f03ee00b42d08247013202dc06340d980a601bc0fb8051058200b400880d9069e0ea49898e350fca40bc0bf93f901e903660088be102362f8c05dc187035901be00880bb00de2f845ef81870e2e000c8d380d880df02ec028802d002203bc0378717001a4234090838680df00446978d3112fe01bc69a40ef805a014405d801101da34bc4bf8d35063e2d6c1e384371a6503b646b801081b3004408d862d17c502ee05d80110e2e) (q (ReplayFast.packedGroup 6 0x17f405440b1989e38ec6ba4053869e0e1c0908717016218940e88165211a1f1c0068b4f0fa2014c55241658c4a0d3c1c3812113c62d3c526908d0f8e1f44029d08500a624a2058c387024241a40c089e30162315c01485c7169e293c1eb815d82920d3c3e88e17015202ac30181e91e1d02c61c3812120d2060438b908d001a34ac6c085c7016e2c845a78121211a1f1c3e8902f069e385c05585bf0aea075c9f1832b155a02c40a4908501520ef49ab4071800e00244fe815d00ce0d3c0b2814d030619fc0078071035e05241b08efb1dea1f1c2909624830741ac2b880150f95059645b89fd001205740038071016e105c0b240798036104c2368415081a13b403c800900ce027a03cc4ed13fa13bc273871720d221bc1c38b4f03021b5436f8079046e2f2c0c18a3c846f0e1c83481810c4a2f3c5208717030724a402980d38ae202ac2df8d2503ae22ec0d5839e80f30e1c09089e3180230145d88b2b17ee2f34097892900a615c4064944f159206ac10640538746507cb048487056619a200dc263169e16641319069070e108c0c0960f02421c5c4f189fd0b42014c1d2949b2c7a567403c809701a6006c02e818303a208dc552800d289d006e04b834f153e29dc525908d0f92006a069ca3d00ba28fa03cc3a500f2034c102826507aa2fda132c05d040209945e540d383a201745eb4079845600a40e8805d16d638ec68d405384c6278c83489fd070e21bc0c084230dbe41dc2cc807903a208dc0298c0504562a92029c12100a6025c51f8aa1211a0ea4064405383a2166410280d3029230040e98bf708225854029959d025e434c9e891510d362ffc337901d093a3a4a11bca4d176208ae102814901a73c3c1158db080f3098c4f19069070e21bc36a907700f206cc8cc8caf073501e638b8a3b00ba06b40c0842309f2327cacb80d300f2088c2ff822b1c41034e54d8d7918a62fec1d48d2480f3585403c40ab8b6a022e0d9806480f356740d6818108461c5c2d08599147613e406080d301fa327cacb80790bde0a7c1428237011602ac50f4079835a226c1448a990436083c7ab87c100f1098e0038261035a0e940958263001e104420c826b074a001c2cc865f0cce4544ace814d040a0804132d00b093a3a22131c4190862576cace8e4084c3001c02e800884bf40fc12f8df70456475c7eb425fa07e083c11191d71be105f67ef8df302ee05bc7a1817d1ded097625e836e84b7005404e4251aa52004203ec43d00f9045621e8114800710fc001424d8892000a125c447000508ee2258002845f113c001422d88c6000a115c4510005089622f800284471134001421f88aa000a10ec45d000508462308002841f119400142058a7e000a100c41f000507fe29b800283f715442cf41f98aa212420fbc551092500462b5801083e7122400841e3891600420ecc5910021075e2c98010835706ac00841cf8a2200420e6c513002102663748098839303342e04195846e087a01ec2070079025601f809482e3105c5b040c782e2031c95f8118818f04e40638139032a002431980030a1615cc0098517031e103448a84171bb5065648381390ae2004412f86670e4a17e200dc3a90fce006c1e0408b832a022c73882c31cf1022e04582c6837727f409c41b18806000a0d2c46f0886000a0cec1e30005065e0858573026106567b38e67058a3daa0c8c139048e04c2067c1851ca232bc0678135295212320c6c35b070105462a88150830b4afc98c815082ff15cc09c40d9901e0042004c00901b105ee0048b14801f00240074179801207e20b8c009032105a60048ec4800f002400341678012223a0b2c009190d05760048dd882b3002450341578012333a0a9c009136d054600494be829b0024694414780122f6a0a2c00916e104fe0048c5c827700245e8413980122d9209bc009198904ce0048c308257002467b411b80122cc208ac0090c75044e0048b1e821700245874105801235a207ac00917e503be0048d8881d3002467d40e3801234b206bc0091755027e0048c0c80db002467a9319018d0176314800280a357cc068404380123024606866f182100e62b38010804b50fc00840198d76333200ac50b002100260218025002a002402e866104aa145c28c840d025e089c4f4809e802b00244ab801504b6002406780248013435c00a8009004a056412d4009804a00e400a90d70032430c86b8025002a27f400c801100a2435c0128019002215c486b80252c9600545768ce7063e2f2c675834f24c618ac0044039871e01b400a80d70f76105c0218e2d04a21bec44087c9066e27f437c80250cc20adc9f58d650486007401b8d710072508206bc38304b2056400a825a80134d8c00487e881732b9c001409f841e0ad475081a506560b9200ac33d004a005409a80cf04aa146428b818f041e04bc4984015867a005204ec565002101969c5801080b7048406b4047a552004200ac015008e016c0ac8e3e80b7096400ac0150bc60094b25863113fa04cc33f8019002215c45378bcf15e2330a00cc1ab2ad6331c6c68260802f100404f4015802a04dc0a68011008e15bca6f401584223eaca6581151c810026373888321361f541a483a9291a009431e907506f2075c293801507821f9c3f287ed0f6640bc88384bb002e05a40b78145211a002400c822d0aa6) (ReplayFast.packedGroup 6 0x44498814a80b3105c0a8401980323f7202ac1ab04b6009401c86d707f6199c1068257215e17da00bc8b7002d01160e78010802f005c3b14037827204ec07480a7026d005e20b89fd13c615d40078017074607b41da803701ae046c72481450292081402a4037806e005c1e483a313c615d40228059027603a4376873d2119016638f8571035639aa00bc0171bfd00de101801793c61d8c00b89fd02720d0c0b881e712be15c40ec401793c61d8c00b8343001e011401b834f211a1f1c81787d10aea0eb41d19099210a038a01bc171006e04ea02bc571026d005e00b828d07a6015c1a1871f0b7e079c0b8405786621c7c4af81c90c3a132c436401793c6005c003834513fa011486b81ad023203bc37490450cbe01b40a9812b0b96027c846834f0f9a1f1c41088550a02190406a847b013a07640eb895e806f15c40d5401793c60cdc1a289fd0012001c022817b006e019c05b80170255015602f8db2808b1d8c38f807f0242085c0de84172bbe57244f1800f231626d201dc57101d100b6095866f01d1007e73f8fb505923dca00dc571026100667f2855b1e4d0036006851504d100362e886f50dba104420c8914800b001400686f510de00644bf80688033006c00c8b868037006400f8005134e003400c801f000a1bd443786190c3e42c400d89290047103427a401f800a003437a849523ae551200cc00d082a001437a886f213a13d2006c005005a01840068021003e008c20a804f00b201548eb80192bbe00ea00cd17d1eb61774369964904ce1862006c00d000a045cace84130822018400c80fd01ee011401890cb0a3e00ea022c25319d900ee0d7825e803300b40068413000a045c20884f9097e130c30e8281006224d4030959d0a3e32ba006c019001200340e98467081a0184277846d000a24a457782810c3a00ec10b871f02e21d8c11a8056807706bc48640198012003400c81d2801b0034016800501de119c4fe81f1023214640908019022617ec08a885321a2002475887cb029a0884a27800f0dd6027c3e3834f02921f441bd869521090066002846703e211b40308eb10f96105c140824f035e0a82006c02d22fa421c5c3800d005a027c03088f3029a0584007903f0455003601689fd023200148438993013e0d3c20d917d00120184200803b02ae20e40368045005a055c81f8061001e0464200809f02b60d3ca28883900da03bc00c8709001a085c45a400d805a027c030800d027d0066822801900dd018601684f508ce105400281f1005a018497a846d000a054403c915100e901e697b809d00ca240c2ec828107fe0a8c324894100f21f2c0d74079a39a582203ac0750139018600284bf0986187401684f5082a0a04113402d805a008c09e843500c209740d5955480c300b421a8055027a00146c391d700c20a0c12c80830385018630e86b91ea500b60308005005a0a0c140807d0daa01e41f78d87030a567415f85331bfa050c490408389d622b203ec00500c2475c03c801b07e6186203cc353083500b61a98b87005a0012030c005082a119c1138281005b187400dc6b50d661c2a002c02d000a006c0ac402d800a001c00d8401005a018420a84130012019c0828079024a089a03cc9fd0026042ca2d80f480c300b40028007003606b4130952d020900b6002801b00c200b4002801b0826002403381690ae637f40994071849e0a7c81382e2805b0014016857302750186130952d00d100b601689fd000a1f2c28c800f02421b1c0bf40538a7615ec1d480f0800b014c00d84f500360184002859908da278c6ef90c707720384aea815f2ac201c403c8c4d18be00a4527853b0af63b4a03cc3a9107501c613f8d2514f501a620984f480c30014029801b0761014e00d900c800b006c00280530c4a048a029c0050036014c209910880a71a9c00d84f4800b1a9c00d800509e900b62b78014800b006c2cc846d082a104c20680050c4a40a431286a713c6377c86383b900a619d43558677005a0ea403493e3112e22743ea87ef00e201e41e1806128fa02ccadc406180c203740bb809b00fa0e2439f808f002501e67dc86111ff501c670086111bcd01a62ba81d117aa09fa029c6250d4e278c6ef90c707723ea402980a907523ff4701806901360e24871406982ee280a029c6ed0c4a0d3c02983a90b3653a40648b3f1ffa3fcc701824504920c6c8468175232d014e4f1802c800b1a9c4f18ddf218e0ee47d4805300d23154627867113c624a401580e11bbe5584525815b000a071c78e816b1c4101a604186a7218e3ea46ef89e307720d3ca4386710752237459f40538d4e3ea426880e713fa03945c783a900a6026403483172ced014e10d83a901c9006e2cc84d10802006c23684ed082a104c206807900e2278c02980970156039c4fe886f0dbe41a45c78b970ce20ea427f8069062e0c7c14f84e9157102ae43786d5070e1c5c834818113c613bc2738625015227f45cf8b5f07522d3c069809a815327f459e409793c613b404b89fd1681025e27681d509da1c5c834838710de1b540c084ef09ce0ea44fe8b4f16c6034c04b405389da139c03883870242278c38b80530152314c71d8d7881530e1c09089e30e2e02c41eb838713c61c5c81780a9277a502c01485750b0602ac2df40a98fa20d3c1c390690302346c5a78a9f02ba)))) (q (q (ReplayFast.packedGroup 6 0x96200bd4cb00d2005c64d9004801b35ac0d6800d1ac101aeac0876680d301a453f81ff152901a610280911a2500360068006804b019c034806b043a00946dd406ba006156c7954069845a087c05d406780ce08b410f8e0c80cf387410e900680c306ac008405f93c6001a029c1ab073500f66c08c5703a2014c600403b9dfe3fb42938fea806b3fac2d48fec8037006c9e48a948037160c00d402d8d360404acd401b8af229d200bc007030e25fc27a400fa022407c1178e1c801321bc003c007002e00240998571001d0026004800f801e00b401e40098012006c1d28150803700ec00d8035063e017c2b894e90275017e337800f00d9016e0f681fa802f005c01e405792ba3f9202ac0cb214501460e885831c51012600895470071009670c855b1c39003e004865f001200941218077000e01442fb8419001e01548d4812f009209648228edb135501560038009004a090c03b80510bee106400781a7009209648228193035e07dc018891506a6433c34d8153032a09047f082a70aaa017a028c6d9018900964fe8025208a00f2012c00906a6003c0128571026604e4074805502550026004803c808b00ac01785e1009100f6003825902a200a2004c00713fa005c028803d2c96011401280090ae204ac0998139032201561e3813a806f00dc2df405193fa035c0048025048e03a402880ef2c9601b40e5805b2925014602880e9000e1a9c33485710089014602880e90ae2003a028c03d008a15c401e800713fa4114b258025025604cc18f8133001204e40c8947d0275012601882bd15ba1964264836e808b001c014403d805a15c40dd8025001200f42b8813300da1724367813a807b1c7c10b8763007a00de51d81fa804b001c0988571000e00a4012802d8356005403280110a2e07644bd40298356005476481ab005209b464c91a8804b001c0cb400f83561c2c0079045004a00b41368029006e1b6c0e6839b073e00c418689c6806f00a41368007007216dc0df8691014a565c49a402d805a0054008402d801e41143858007005a00e42db81bf0d2223fc8938058805b003c01281cf091d00960ec80d8801f1c2c0038259004a003c0f9825b0022133c6df402597ca0e7c1ce86d92c69003e0038259005209b401681bf037a1a4449a891500620e7c012810d02521ddc0f6800f01d60504114402d805a1c8401b925b04b500de016803701f203ec05f800704b20ee41ce864f0d8500de068853103be1bdc01c402d840e084a014c1cf03c60042013c1ab002a00441368ec903c624a200ec2db037d001e0038417003a068c0d38029072e00b40368661258e44dc013402d803a001c20b81ab257e015400485710b9200b409d8137112e140c6138060806b15c40954029803a06ac014850300ad00a60038417003a069c0d581a3257e015400480370732582436d834d0db23ac40bc803500da3f6401481e5290627e41958f3a806b172442b8897006900de003801d03564afc02a8009054e0adc03685c900a2215444c8571026e03a41b1812a806b15c4016c0e9005a04cca0c813a8053198401a401d800e105c95f80550012007401b839d07360a9c15b834d00da1724028885d10aa22640bc88570a06038c0a680292a9e051a01bc007082e00dc0f6801d195e07ea01bc007082e015402280491d92019c034803700d901a689b837e806f001c02287cb082e3b2402a8067041a00bc75889fd001e0e8c00e863d00d208cc1c98caf006e07e423f817c80d3011428c4067805604bc75880da80a3190c97f802c8093011400380bf019a08244ff8691023a00bc00392bf1d62322a022c6db073e0acc02280a30929011644681c0803b01940038417008a06fc0248209042a0074083801080930e741cd82af0db622b40ec8038808b001c05180a10086076402281d700a1011600384170146010c05081ed003a01144d54043804a00e40e7820c803b001c20b8055257e002485581d92a8e573c0f694390eee0ff406888bd00d20c4436a80ef0c46019a003c049030a0154004804900da17240a881ab02b229cc00383a3003a096c00885750a021b6c0e781cd047e0e7c10682a7023e4ff4063834f008500760038151035601ac848892d098e0192003c06b009201b40a881ab02b20e6c36d80110072007423d857528ea001a035c15103561c84385806b073a0e6c16d86db037e004401c84c724b501ae02481510356056403482db072a3efc0df4069874601b40d5839f0db61b5436c8011007211eca1c805927c251341888623000d01260a881ab056e3acc035839d03e6033c1588720803b0124848801d002200e4a1c940f098e5714777406193fa031a013c02706fd015608b806100aa2164483806d000e054c34d85cb0ae204ac074806f00d20a9c0c689571e7e56047aa406f81d2255c09b82010b064062034c64310aa22641b1813680c3015442c890700da27f40638575022e001c2e58571026e059c2818897184e04ea02fc06d000e054c2e585710c8642ec0b34059a6e60e7202ac85900b206ac02a92930e42075c0ec85b70d2206fc05080d1055e06341cf896b0db60d6400889311ea9016602c81ab00aa4a4c02f84c700221b6c0e781cd0736095c10683d1079e028c0ee405f80aa105c0d58049212203440fa892d24b6050c36d86d906b60d641ce869105b2) (q (ReplayFast.packedGroup 6 0x1da009c08d012a024404e802d0026038405d80910152496c01985710ade01ec09e80211252089c4a88023003e3374043831f003100ce0458046805f023404a8091005a02a492d8013036601942b7948a805b0174000401f81224d0c83180cc80330064112820f1bd500666f6822d1f79004e28e85192aaa06d406d400d819201f41cb831506de196a000c0790da6000400c80050a2d000e04885be800300e40628099005a000400180830c4a01d2001c003006601444fe80c50072026403c802d0da600040068013003e2fb46858d59069e1abc076401f818a18946b58bf113fa004c0628039001a0d3c3128d0f029238cc33f8ef10356007a006ca8f0c4a2a42000c0c509a20144016800d00b200fc77180c9236e00bc0008601006a3d2a017c0d710c900362688003006644bc062803f01320034057805100b23f1c7a088931de23f240b686a9152100b60288003018a0264019803f005e19fc01680af001a1aa47e4402d818a00fc0018099006600bc0e88051012e1c24354803b005a09fc06491b6805f00bc6ae40518132016401f805312ba016c06e80511fd216c47a4405b80b60e8c00180790daa00fc0628399204e01fc23491bf05465024031407f807e409c04b870909a200e406289fd286e11dc042809315fe1a6c18780df115201fc14e4093a04e250457f405380f20e8c36a805280b739a403c40558192016a006c05524f5000e112803f000656041268fd68007134402c803f01263f3c7a380031fae10e494c84cd01923fa42de95af0b560032049c4d100b200fc049824b1f9610e494c80c90b7a092c7e584cd09963f4473e85a70019032e287850d104e096203dc0ab008101ce27a819c80b3026404b870900f21b5402c80730da600fc1cd839903b6409ca04807b016502b62b780dc80e702ac06488c501fe3c5c067405980f21b4404b8709013202b402c80ab0192231449c405980b201e436a8039007e03141cc839b204e4ab40ed80cb053a018c03940cb8ada4002056c05900f21b4436980970e1200fc06280cb06260a8c03dc1890a31016604c80a9007e038406280bb00f21b5434580f3008227dc1cd4039807200fc062836b0d3500e601c80970e1201e4368807b0be25854a4a8099007b096449a83ef0ca500e604b870900f21b4401f8099018a17c4b0a80c9236e02bc36a94950da600f401c90710fae194a01ec39711ea0962017c03d15410086017802100b100de05680f701d202c4017802b006e434c05593d103f900de8e580c3015a03dc01784330349009e01b81aa800f00bc01080270cd2001a05cc02f00423c4a056c0e7018202e41a9802f0042245407480bf033a13d4048945d006e02b402940b981ce00bc8e580b881cf030c017843301cd003e00780ef1c2a092c70f40ef842208ec80a40eb8aee160c00640e981f603cc061802f08660674073c08d2a89039605a851709961b6c1fc405f844e06fc381839705c6096201ec05f007902b602f9372800f02b400340e39ace001a057c05f015d038602f95d881bf017c09a40dd80be037a06dc00700be0a1a06bc05f0329035602f956081a7017c7f840d1888a001a067c05f1f7d033602f8fb68197017c67c40c980be32ba063c05f19e5031687780068177017c82840b79732001a059c05f1a4d02c677680068157017cacb40a980be4dda053d3d7000d029602f88bc8143017c9f0409fa0ee001a04ed1a5000d026e84e8006813341a400340978e0e001a04ac6ff000d024638b8006811f1bf4003408d8dea001a044c715000d021e02f8c288107017c624407f80be0d2a03ec05f077101e6382800680ef017c569407580be3132037c4851a5501b668d85791a1501a61c3800680c7017c644405d8722001a02cc48703f9015e243808c8083017c9164033810e066a00fc0390022131c0a74019800e017c0209069003200cc02b8085003e4ddcaec89f724b6019200fc007003e41a400c80330355007e003801f20d200640198064803f001c7a2805900ae41a400c8033003e053c2ce8fc5038a079c0f58f271df204240d087850f020bf43c68001051e049c7da4059800e41a400c80330356005406c84c70021015e003804120d20064019800720a61c1423b89f50da62d6404e4019800e0104abf808720a6422c3698a1513ea2d64066809d276600640d98fd280833f8c02082231fa90106035803fa0a6001a019c01f0036015a00fc01f1bea058c0198dbd1df205bc7f1401f803e00ce7a281631fc605b40b98ef90e023aba00fc00720d2017c6cd8ef9003e06e475c8eae803f017c00381631a4e07847f28d9b1df203cc73f801f0066010401f80891f9a3dcc234828b1fc6414c7ea80010a4e180c0e8401f80be39fc6cd8ef900c6058c69381df1f8a07847f2937701e657644fb8f27038a0164000828b051e3dcc7da8e77003e465404a82f3033e2e8c3a58fe71f5a1a9c08186a30c2a2504804405980be001c0b18d2703be3f140f08fe51b363be41b990ef1fc6414c29386a3295a2f72013c91505660e6200ec02704b1005e02f801503560364008805500b2131c92d801c801b001c006897f1ab601748d28d60801b00346708571002a009c0d5825101b100366b5800d1ab6532c03484f5193633840d89004801b003420095ff001a1004036400d9ad6003400b406d9b16) (ReplayFast.packedGroup 5 0x3e0538001802600ec0198001001e105400a8703044d0056000800f002600ec01a8033081a105404880150036032c28c401b812200e43848515006208f41728258802b000400784150056089a009c0130002003c2068415007211dc00d80c92cea005428c8915025e23ba00ac013000211dc00d80c92cea003c206841501121c2436b850f002a00c402280d726de038a00dc001001e103420a809100ad004e000800f081a105404880891bbe431c03e8056801f147409e85170a1a143c00080910062003c23c803300761c0c065400f8a2e14342878091006202246ef90c700fa0082000c0910112000427a8012800300b4007803b00d60004672804b047257dc01b89508027003c0198709006a00b49a182eb007600e404481a519c6013c06080c3015600dc8f180132bd64f4415f893e802700b40078ce3006e013c05580330e1200d49a182eb0122106c1f9803c801f00b433f8013012200e400f8001004a010405a801b136a526c28a820b2b8a05540488089001e0364011802e8037010405a80910112135c024800f0086006ca4d80468093010405a809112ba0054023949b00c1010633f80910072022482c804109ae010c91880e48087024412d801b203e083c70e40418026024401c8089136a08e428b80e5002a019c075802f80da074c03740258122022427a401f81220224039401381220224009802d01a6007c0ce40018e12435c9c995eb000100460168011082a1034012802f0082077c02b40418a321b4c04d80d5016611da00cc0192b1500be0088068804b1034009843b00d202a2008c40d002600bc008843b0b32486405b80a8802310340178515082a00942368033007603cc0d98011025e010c05b803100820082021c0551211004603280490022131c92d8531013e002447e86d5057100060688000807f0604000403b8522000201cc08f000100d614c800080670a5c000402f83160002012c001000a103486b818b265a009404781990002062c01286d501aa06cc10480a4804b026c00480d4800b418c00980050339008e05b80eb001d00662bc8c0a8027000402e808d012a024405480e10026027477080190a32036c28680a31252095414092608033023404a80130e1206e409e812f0046006401889e927350066011808d012a0244097813d036602a492d801304320062011c08d012a024409e81b3037202a492d8ee101c2004c384809d0d42547c01183ed0031008e000808d0222186c4f4828d05d5006600c808d012a004c0d2842d07ea007c01280428033023404a8091013a0352009c08d012a024401680a924b600cc0f7802f002615bc57d8ac51bde))) (q (ReplayFast.packedGroup 3 0x4a7c86b80b1001e145c016903f00021c2c75880710cd1001e003800500021c2c009804f0016089c04a835900421b4401a803300761c0c120805f05b60962005c007002602f400787cb207e004400081a9000a4d0c67181c3007602fc061803f1e22327c0558231015a3e9c00580eb003204b40374013801e145a003c007000202040ce4007801e145c0c7840d000e004c50a4007801e145c206818f000e004e0648056800f000400381a90002025436a8ddf0149001e0078517081a14640c790d7021e00c400a84fb002602ac0034015800206a2009c4fb015602e2008c0010e16005c00e4005801e145c28c80110009) (q (ReplayFast.packedGroup 2 0x28ec36a800b0e16013473a80268017001c007818f0a2e0014001840d0022004c006800b0142121a009c007000a4a7c00486d5000228ec00180b11cea0cac0634011801e145c206818f00d2001405881b7023a43e2006c007013e002c935800f0a2e10340c7809f000a06fc2438edb001a00a2005c007000a) (ReplayFast.packedGroup 0 0x8003011a0252001c0050002001c00480b10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38633 : (runProg 6 (evenMask 217) (s38633,get4 s38633 0) p38633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h69 h78 h84 h91 h93 h102 h106 h107 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38633 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R Z7799 u108 108),(R u1 Z3 1)⟩,⟨Z783,(R Z4707 u127 127),Z783,Z783⟩,⟨Z1712,(R Z5500 u91 91),Z1712,Z1712⟩,⟨(R u52 Z2620 52),Z6853,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u84 Z183 84),Z3859,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z947 84),Z4876,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1893,(R (R Z5679 u107 107) u127 127),Z1893,Z1893⟩,⟨Z2842,(R (R Z6997 u28 28) u108 108),Z2842,Z2842⟩⟩,⟨⟨Z387,Z4291,Z387,Z387⟩,⟨(R u7 Z1149 7),Z5285,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z5791 u107 107),Z2083,Z2083⟩,⟨(R (R Z3119 u116 116) u122 122),Z7258,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z575,(R Z4527 u102 102),Z575,Z575⟩,⟨Z1432,(R Z5396 u127 127),Z1432,Z1432⟩,⟨Z2412,(R Z5867 u127 127),Z2412,Z2412⟩,⟨Z3441,Z7587,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3701,Z7847,(R u65 Z22 65)⟩,⟨Z811,Z4782,Z811,Z811⟩,⟨Z1787,Z5596,Z1787,Z1787⟩,⟨(R Z2664 u116 116),(R Z6880 u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u78 Z287 78),Z3947,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4895,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u46 Z1939 46),Z5695,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z2875 u127 127),Z7083,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z440,(R Z4342 u91 91),Z440,Z440⟩,⟨Z1198,(R Z5311 u127 127),Z1198,Z1198⟩,⟨Z2191,(R Z5809 u107 107),Z2191,Z2191⟩,⟨(R Z3315 u127 127),Z7302,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4603 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5412,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2454,(R Z6744 u108 108),Z2454,Z2454⟩,⟨Z3501,Z7626,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z859,(R Z4810 u91 91),Z859,Z859⟩,⟨Z1820,Z5626,Z1820,Z1820⟩,⟨(R (R Z2740 u54 54) u61 61),Z6900,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4038,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,(R (R Z5211 u91 91) u102 102),Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R (R Z5720 u102 102) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2926 u116 116),Z7179,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u106 Z486 106),Z4438,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1224,Z5349,Z1224,Z1224⟩,⟨Z2252,Z5826,Z2252,Z2252⟩,⟨Z3352,(R Z7444 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4642,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5451 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u110 110),(R Z6783 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3548,(R Z7734 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3808,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),Z4847,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1836,(R (R Z5654 u102 102) u107 107),Z1836,Z1836⟩,⟨(R u126 Z2807 126),Z6940,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4243,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1121,Z5255,Z1121,Z1121⟩,⟨Z2053,(R (R Z5737 u102 102) u127 127),Z2053,Z2053⟩,⟨(R u57 Z3019 57),Z7218,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4479 u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5369 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2334,(R Z5846 u127 127),Z2334,Z2334⟩,⟨Z3390,(R Z7483 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z740 71),Z4674,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R Z5482 u91 91),Z1659,Z1659⟩,⟨(R u121 Z2551 121),Z6818,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3611,(R Z7758 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3663,Z7818,(R u1 Z7 1)⟩,⟨(R u78 Z788 78),Z4723,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1736 u42 42),(R Z5504 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2632,Z6858,Z2632,Z2632⟩⟩,⟨⟨Z189,Z3864,Z189,Z189⟩,⟨(R u84 Z998 84),Z4880,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1911,Z5683,Z1911,Z1911⟩,⟨Z2849,(R Z7018 u108 108),Z2849,Z2849⟩⟩,⟨⟨(R u1 Z398 1),Z4302,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),Z5290,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2105 u42 42),(R (R Z5795 u107 107) u127 127),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3201 126),Z7262,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z583,(R Z4535 u102 102),Z583,Z583⟩,⟨Z1436,Z5400,Z1436,Z1436⟩,⟨Z2418,(R Z5872 u127 127),Z2418,Z2418⟩,⟨Z3447,(R Z7591 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z821 1),(R Z4788 u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1791,(R Z5601 u102 102),Z1791,Z1791⟩,⟨(R u52 Z2669 52),Z6887,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 Z304 7),Z4002,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1044 u29 29),Z4899,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1981 7),Z5699,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u52 Z2884 52),Z7107,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4350 u91 91),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1208 u20 20),(R Z5321 u91 91),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2198,(R Z5814 u107 107),Z2198,Z2198⟩,⟨Z3321,(R (R Z7358 u28 28) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z632 78),(R Z4615 u107 107),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1560,(R Z5416 u127 127),Z1560,Z1560⟩,⟨Z2461,Z6753,Z2461,Z2461⟩,⟨Z3517,Z7636,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z884,Z4830,Z884,Z884⟩,⟨(R u52 Z1824 52),Z5632,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2748,Z6906,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z329 71),(R Z4195 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,(R Z5217 u91 91),Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z5725 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z7193,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z503,Z4446,Z503,Z503⟩,⟨Z1228,Z5356,Z1228,Z1228⟩,⟨Z2262,(R Z5831 u127 127),Z2262,Z2262⟩,⟨Z3359,(R Z7450 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),Z4650,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,(R (R Z5457 u91 91) u102 102),Z1638,Z1638⟩,⟨(R u57 Z2512 57),Z6790,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,(R Z7740 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,(R Z4852 u102 102),Z909,Z909⟩,⟨Z1848,(R Z5658 u102 102),Z1848,Z1848⟩,⟨(R Z2821 u102 102),Z6953,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z360,(R Z4254 u91 91),Z360,Z360⟩,⟨(R Z1127 u94 94),(R Z5260 u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2062,(R Z5741 u102 102),Z2062,Z2062⟩,⟨(R u57 Z3029 57),Z7227,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z550,Z4491,Z550,Z550⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5383 u107 107),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5850,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3415,(R Z7508 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z748 71),Z4682,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1675 1),(R Z5486 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u52 Z2576 52),Z6832,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3616,(R (R Z7763 u28 28) u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,Z7824,(R u1 Z13 1)⟩,⟨(R u78 Z797 78),(R Z4731 u127 127),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u106 Z1746 106),(R (R Z5508 u91 91) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2656,Z6864,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1004 84),Z4886,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1921 u69 69) u102 102),Z5687,(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,⟨Z2855,Z7026,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z421 65),(R Z4311 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R Z5297 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z5800 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7275,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z593,(R Z4547 u102 102),Z593,Z593⟩,⟨(R u84 Z1440 84),Z5404,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2429,Z6720,Z2429,Z2429⟩,⟨Z3471,(R Z7596 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3732,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z840 65),Z4796,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,(R Z5606 u102 102),Z1803,Z1803⟩,⟨(R u52 Z2677 52),(R Z6891 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z309 7),Z4017,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1053,Z5196,Z1053,Z1053⟩,⟨(R u7 Z1990 7),Z5703,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7133 u28 28) u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4362 u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1213 84),(R Z5325 u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2210,Z5818,Z2210,Z2210⟩,⟨Z3326,(R Z7407 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u93 Z644 93),Z4623,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1574 u29 29),(R Z5438 u91 91),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2472,(R Z6760 u108 108),Z2472,Z2472⟩,⟨Z3527,Z7661,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3783,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z892 84),Z4836,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u52 Z1828 52),Z5639,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2764,(R Z6913 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4210 u102 102),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5238 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2030,(R Z5729 u102 102),Z2030,Z2030⟩,⟨(R u121 Z2955 121),(R Z7198 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z515,Z4458,Z515,Z515⟩,⟨(R u57 Z1250 57),Z5360,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2295,(R Z5836 u127 127),Z2295,Z2295⟩,⟨Z3376,Z7456,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),Z4658,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1642,(R (R Z5462 u91 91) u102 102),Z1642,Z1642⟩,⟨(R u121 Z2535 121),Z6799,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,(R Z7745 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨Z932,(R Z4857 u102 102),Z932,Z932⟩,⟨(R Z1866 u108 108),(R (R Z5662 u102 102) u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2830,Z6975,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z364 71),Z4267,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R Z5264 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2075,(R (R Z5746 u102 102) u127 127),Z2075,Z2075⟩,⟨(R u57 Z3033 57),(R Z7248 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z557,Z4502,Z557,Z557⟩,⟨Z1355,(R Z5388 u107 107),Z1355,Z1355⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5854,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3424,(R Z7524 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z764,(R Z4690 u127 127),Z764,Z764⟩,⟨(R u65 Z1694 65),(R Z5491 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6841 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3620,Z7779,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,Z7831,(R u1 Z17 1)⟩,⟨Z802,Z4777,Z802,Z802⟩,⟨(R u106 Z1758 106),Z5591,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2660 u116 116),Z6869,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z270,Z3884,Z270,Z270⟩,⟨(R u84 Z1013 84),Z4890,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1928,Z5691,Z1928,Z1928⟩,⟨Z2864,Z7046,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4327 u91 91) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1184,(R Z5306 u127 127),Z1184,Z1184⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5804 u107 107),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 Z3303 126),Z7286,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4594 u107 107),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5408,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6733,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3491,Z7604,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R Z4805 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1816 u107 107),(R Z5620 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6895,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u7 Z316 7),Z4027,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1062,Z5202,Z1062,Z1062⟩,⟨(R u7 Z1996 7),(R Z5707 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2914,Z7158,Z2914,Z2914⟩⟩,⟨⟨(R u106 Z481 106),Z4422,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u84 Z1220 84),Z5345,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2248,(R Z5822 u127 127),Z2248,Z2248⟩,⟨Z3337,Z7428,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z689 78),Z4634,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5447 u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2500,Z6772,Z2500,Z2500⟩,⟨Z3534,(R Z7701 u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3801,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z899,Z4843,Z899,Z899⟩,⟨(R u52 Z1832 52),Z5645,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2770 u125 125),Z6926,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4227,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1108,Z5250,Z1108,Z1108⟩,⟨Z2042,(R Z5733 u102 102),Z2042,Z2042⟩,⟨(R u121 Z2962 121),Z7204,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4469 u102 102),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5365 u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u46 Z2304 46),Z5840,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3384,Z7471,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),Z4666,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1654 u94 94),(R (R Z5476 u91 91) u107 107),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2544 121),Z6811,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3579,(R Z7751 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3837,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z941 u20 20),(R Z4871 u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5675 u107 107),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2836,Z6985,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z368 71),Z4282,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R Z5277 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u102 102),(R (R Z5751 u102 102) u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3071,(R Z7252 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4519 u102 102) u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1364 u28 28),Z5392,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2404,(R Z5861 u127 127),Z2404,Z2404⟩,⟨Z3430,Z7554,Z3430,Z3430⟩⟩,⟨⟨(R Z779 u14 14),Z4699,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1701 65),(R Z5495 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6845 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3641,Z7790,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,Z7803,(R u1 Z4 1)⟩,⟨(R Z784 u14 14),Z4714,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1724,(R Z5501 u91 91),Z1724,Z1724⟩,⟨(R u52 Z2623 52),Z6855,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u84 Z184 84),Z3860,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z950 84),Z4877,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1894,Z5680,Z1894,Z1894⟩,⟨Z2843,Z7003,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z389 1),Z4294,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),Z5286,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R Z5792 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7259,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z577,(R Z4529 u102 102),Z577,Z577⟩,⟨Z1433,Z5397,Z1433,Z1433⟩,⟨Z2413,(R Z5868 u127 127),Z2413,Z2413⟩,⟨Z3443,(R Z7588 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3706,(R Z7850 u108 108),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z4784 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R Z5597 u127 127),Z1788,Z1788⟩,⟨Z2665,Z6884,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z290 78),(R Z3990 u91 91),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4896,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u46 Z1942 46),Z5696,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R Z2876 u127 127),Z7084,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z443,(R Z4343 u91 91),Z443,Z443⟩,⟨(R Z1203 u20 20),(R Z5315 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2193,(R (R Z5810 u107 107) u127 127),Z2193,Z2193⟩,⟨Z3317,(R Z7322 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R Z4610 u107 107),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1553,Z5413,Z1553,Z1553⟩,⟨(R u46 Z2455 46),Z6749,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3503,(R Z7627 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z864,(R Z4811 u91 91),Z864,Z864⟩,⟨(R u52 Z1821 52),Z5627,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6902,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4042,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,(R Z5214 u91 91),Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R (R Z5722 u102 102) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2927 u116 116),Z7188,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z493,Z4439,Z493,Z493⟩,⟨(R u84 Z1225 84),(R Z5352 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2259,(R Z5827 u127 127),Z2259,Z2259⟩,⟨Z3353,(R Z7447 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4643,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5452 u91 91),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6784,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3550,(R Z7735 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3809,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),(R Z4848 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u52 Z1837 52),(R Z5655 u102 102),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u126 Z2809 126),Z6941,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4246,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1123 u94 94),Z5256,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2055,(R Z5738 u102 102),Z2055,Z2055⟩,⟨(R u57 Z3020 57),Z7220,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z546,Z4483,Z546,Z546⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5370 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2336,Z5847,Z2336,Z2336⟩,⟨Z3397,(R Z7485 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u71 Z742 71),Z4675,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R Z5483 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6822,Z2560,Z2560⟩,⟨Z3613,(R (R Z7759 u28 28) u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R Z7819 u108 108),(R u1 Z9 1)⟩,⟨Z791,(R Z4726 u127 127),Z791,Z791⟩,⟨(R Z1738 u42 42),(R (R Z5505 u91 91) u127 127),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2651,(R Z6859 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z999 84),Z4881,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1914,Z5684,Z1914,Z1914⟩,⟨Z2850,Z7022,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z402 1),Z4303,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1167 71),(R Z5291 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5796 u107 107),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),Z7264,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z584,(R Z4539 u102 102),Z584,Z584⟩,⟨(R u84 Z1437 84),Z5401,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2420,Z6713,Z2420,Z2420⟩,⟨Z3449,(R Z7592 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),Z4792,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1792,(R Z5602 u102 102),Z1792,Z1792⟩,⟨(R u52 Z2671 52),Z6888,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z305 7),Z4003,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1046,Z4901,Z1046,Z1046⟩,⟨(R u7 Z1984 7),Z5700,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u52 Z2885 52),Z7112,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4351 u91 91),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u84 Z1209 84),(R Z5322 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2202,(R (R Z5815 u107 107) u127 127),Z2202,Z2202⟩,⟨Z3322,Z7372,Z3322,Z3322⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R (R Z4618 u107 107) u127 127),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1563,(R Z5417 u127 127),Z1563,Z1563⟩,⟨Z2463,(R Z6754 u28 28),Z2463,Z2463⟩,⟨Z3519,(R Z7639 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z887 u20 20),Z4832,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1825,Z5633,Z1825,Z1825⟩,⟨Z2755,Z6908,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z330 71),Z4203,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1097 u30 30),(R Z5219 u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2021 71),(R Z5726 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),Z7195,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z509,Z4447,Z509,Z509⟩,⟨Z1232,Z5357,Z1232,Z1232⟩,⟨(R Z2264 u42 42),Z5832,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3372,(R Z7452 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),Z4651,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1639,(R (R Z5458 u91 91) u102 102),Z1639,Z1639⟩,⟨(R u57 Z2518 57),Z6792,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,(R Z7741 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z910,(R Z4853 u102 102),Z910,Z910⟩,⟨Z1851,(R Z5659 u102 102),Z1851,Z1851⟩,⟨Z2825,(R Z6955 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R Z4255 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u94 94),(R Z5261 u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2064,(R (R Z5742 u102 102) u127 127),Z2064,Z2064⟩,⟨(R u57 Z3030 57),(R Z7228 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z551,Z4494,Z551,Z551⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5384 u107 107),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5851 u127 127),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3417,Z7515,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z749 71),Z4683,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1677 1),(R (R Z5487 u91 91) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6834,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3617,(R (R Z7765 u28 28) u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,Z7826,(R u1 Z14 1)⟩,⟨(R u78 Z798 78),Z4772,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u106 Z1752 106),(R Z5587 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2657,(R Z6865 u108 108),Z2657,Z2657⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R u84 Z1007 84),Z4887,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1922 u69 69) u102 102),Z5688,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨Z2857,(R Z7033 u108 108),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z422 65),(R Z4319 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),Z5300,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R (R Z5801 u107 107) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7277,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4550 u102 102) u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1443 u91 91),Z5405,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨Z2431,Z6724,Z2431,Z2431⟩,⟨Z3472,Z7598,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨(R u65 Z843 65),Z4797,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1813 u107 107),(R Z5617 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u52 Z2678 52),Z6892,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z310 7),Z4018,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u93 Z1054 93),(R Z5197 u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1992 7),(R Z5704 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2907,(R Z7141 u108 108),Z2907,Z2907⟩⟩,⟨⟨(R u78 Z477 78),(R Z4363 u91 91),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u84 Z1215 84),(R (R Z5326 u91 91) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2212,Z5819,Z2212,Z2212⟩,⟨Z3327,(R Z7413 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z679 78),Z4627,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1579 u29 29),(R (R Z5443 u91 91) u102 102),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2488,Z6761,Z2488,Z2488⟩,⟨Z3528,(R Z7674 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z894 84),(R Z4838 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1829,Z5640,Z1829,Z1829⟩,⟨(R Z2766 u125 125),Z6916,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z334,(R Z4211 u102 102),Z334,Z334⟩,⟨Z1103,Z5240,Z1103,Z1103⟩,⟨Z2035,(R Z5730 u102 102),Z2035,Z2035⟩,⟨(R u121 Z2956 121),Z7199,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z518,Z4462,Z518,Z518⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5361,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u46 Z2296 46),(R Z5837 u127 127),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3378,(R Z7457 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),Z4659,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1649,(R (R Z5473 u91 91) u107 107),Z1649,Z1649⟩,⟨(R u121 Z2538 121),(R Z6802 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3574,(R Z7747 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z156,Z3830,Z156,Z156⟩,⟨Z935,(R Z4868 u107 107),Z935,Z935⟩,⟨(R Z1867 u116 116),(R Z5672 u107 107),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2832,Z6976,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z365 71),(R Z4271 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R Z5265 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,(R Z5747 u102 102),Z2076,Z2076⟩,⟨(R u57 Z3034 57),(R Z7249 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z559,Z4506,Z559,Z559⟩,⟨Z1358,(R (R Z5389 u107 107) u127 127),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5855,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3425,(R Z7526 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z768,(R Z4691 u127 127),Z768,Z768⟩,⟨(R u65 Z1695 65),(R Z5492 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6842 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3633,Z7781,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,Z7834,(R u1 Z18 1)⟩,⟨Z803,Z4778,Z803,Z803⟩,⟨(R Z1761 u102 102),Z5592,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2661 u116 116),(R Z6874 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z271 u14 14),Z3885,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u84 Z1017 84),Z4891,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1931,(R Z5692 u127 127),Z1931,Z1931⟩,⟨(R Z2872 u127 127),(R Z7049 u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4334 u91 91) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1191,Z5307,Z1191,Z1191⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5806 u107 107) u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u126 Z3304 126),(R Z7287 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4599 u107 107),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5409,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2451 u127 127),(R Z6738 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3495,Z7613,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3752,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R Z4806 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u107 107),(R Z5622 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6896,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4030,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1064 93),Z5204,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1997 7),(R (R Z5717 u102 102) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2920,(R Z7167 u108 108),Z2920,Z2920⟩⟩,⟨⟨(R u106 Z482 106),(R Z4426 u102 102),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u84 Z1221 84),Z5346,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2249,Z5823,Z2249,Z2249⟩,⟨Z3339,Z7439,Z3339,Z3339⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4637,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1606,(R Z5448 u91 91),Z1606,Z1606⟩,⟨(R (R Z2501 u108 108) u110 110),Z6774,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3545,(R Z7714 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3803,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),Z4844,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1833,Z5648,Z1833,Z1833⟩,⟨(R Z2771 u125 125),Z6931,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4231,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1112,Z5251,Z1112,Z1112⟩,⟨Z2044,(R Z5734 u102 102),Z2044,Z2044⟩,⟨(R u121 Z2963 121),Z7208,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4470 u102 102),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5366 u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2310,(R Z5842 u127 127),Z2310,Z2310⟩,⟨Z3385,(R Z7475 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z733 71),Z4667,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1655 u94 94),(R (R Z5479 u91 91) u107 107),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2547 121),(R Z6814 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3606,(R Z7753 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3841,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z942 u20 20),(R Z4873 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1871,(R Z5676 u107 107),Z1871,Z1871⟩,⟨Z2838,Z6986,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z369 71),Z4283,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),(R Z5278 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u102 102),(R (R Z5752 u102 102) u127 127),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7253 u28 28) u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4522 u102 102),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1365 u28 28),Z5393,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2407,Z5864,Z2407,Z2407⟩,⟨Z3433,(R Z7568 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z780 u14 14),Z4702,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1703 65),(R Z5496 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z6847 u28 28),Z2613,Z2613⟩,⟨Z3642,(R Z7791 u108 108),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R Z7808 u108 108),(R u1 Z5 1)⟩,⟨(R u78 Z785 78),Z4715,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1734 u42 42),(R (R Z5502 u91 91) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2626,Z6856,Z2626,Z2626⟩⟩,⟨⟨(R u84 Z186 84),Z3861,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z969 u91 91),Z4878,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1897,Z5681,Z1897,Z1897⟩,⟨Z2847,(R Z7005 u108 108),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z392 1),Z4295,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),Z5288,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),(R Z5793 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z7260,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z578,(R Z4531 u102 102),Z578,Z578⟩,⟨(R u84 Z1434 84),Z5398,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2415,Z5869,Z2415,Z2415⟩,⟨Z3445,(R Z7589 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z4786,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,(R (R Z5599 u102 102) u107 107),Z1789,Z1789⟩,⟨(R u52 Z2667 52),Z6885,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3998,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4897 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1947 u54 54),(R Z5697 u127 127),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R Z2877 u127 127),(R Z7097 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4346 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1205 u20 20),(R Z5319 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2194,(R Z5811 u107 107),Z2194,Z2194⟩,⟨Z3318,Z7337,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z629 78),(R Z4611 u107 107),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1558,(R Z5414 u127 127),Z1558,Z1558⟩,⟨(R u46 Z2458 46),Z6750,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3505,(R Z7629 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z873,Z4826,Z873,Z873⟩,⟨Z1822,Z5629,Z1822,Z1822⟩,⟨(R (R Z2743 u54 54) u61 61),Z6903,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4046 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,(R Z5215 u91 91),Z1079,Z1079⟩,⟨(R u71 Z2016 71),(R (R Z5723 u102 102) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2929 u116 116),Z7191,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z496,Z4442,Z496,Z496⟩,⟨(R u84 Z1226 84),(R Z5354 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2260,Z5829,Z2260,Z2260⟩,⟨Z3355,(R Z7448 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z705,(R Z4646 u127 127),Z705,Z705⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5453 u91 91) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6786,Z2507,Z2507⟩,⟨Z3551,(R Z7736 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3818,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),(R (R Z4850 u102 102) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u52 Z1838 52),(R Z5656 u102 102),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 Z2813 126),Z6945,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4247,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1124 u94 94),(R Z5257 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2056,(R Z5739 u102 102),Z2056,Z2056⟩,⟨(R u57 Z3021 57),(R Z7223 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z547,Z4486,Z547,Z547⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5371 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5848,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3412,(R Z7491 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z745 71),Z4679,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R Z5484 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2564 52),Z6823,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3614,(R Z7760 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3670,Z7820,(R u1 Z11 1)⟩,⟨(R u78 Z795 78),(R Z4727 u127 127),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u106 Z1740 106),(R Z5506 u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2652,Z6860,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),(R Z4882 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1919 u69 69) u102 102),Z5685,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨Z2852,(R Z7023 u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z415 65),Z4306,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),Z5295,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5797 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3231,(R Z7268 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z586,(R Z4543 u102 102),Z586,Z586⟩,⟨(R u84 Z1438 84),(R Z5402 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2423,Z6717,Z2423,Z2423⟩,⟨Z3469,(R (R Z7593 u28 28) u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),Z4793,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1794,(R Z5603 u102 102),Z1794,Z1794⟩,⟨(R u52 Z2672 52),Z6889,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4006 u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1049 u29 29),(R Z4902 u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1986 7),(R Z5701 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,(R Z7128 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u78 Z472 78),(R Z4358 u91 91),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1210,(R Z5323 u91 91),Z1210,Z1210⟩,⟨Z2204,(R (R Z5816 u107 107) u127 127),Z2204,Z2204⟩,⟨Z3323,Z7387,Z3323,Z3323⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4619 u107 107) u127 127),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1571,(R Z5435 u91 91),Z1571,Z1571⟩,⟨(R u46 Z2465 46),Z6755,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3521,(R Z7647 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z888 u20 20),Z4833,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u52 Z1826 52),Z5635,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2757,Z6910,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z331 71),Z4206,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5235,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z5727 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z7196,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z512,Z4450,Z512,Z512⟩,⟨Z1235,Z5358,Z1235,Z1235⟩,⟨Z2267,Z5833,Z2267,Z2267⟩,⟨Z3373,Z7454,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),Z4654,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,(R (R Z5459 u91 91) u102 102),Z1640,Z1640⟩,⟨(R u57 Z2524 57),Z6794,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3568,(R Z7743 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z915,(R Z4854 u102 102),Z915,Z915⟩,⟨Z1857,(R Z5660 u102 102),Z1857,Z1857⟩,⟨Z2826,(R Z6961 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z362 71),Z4263,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R Z5262 u102 102),Z1129,Z1129⟩,⟨Z2073,(R Z5744 u102 102),Z2073,Z2073⟩,⟨(R u57 Z3031 57),Z7241,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z553,Z4495,Z553,Z553⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5385 u107 107),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R Z2347 u125 125),(R Z5852 u127 127),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3420,(R Z7518 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z751 71),Z4686,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R Z5488 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,(R Z6835 u108 108),Z2596,Z2596⟩,⟨Z3618,(R Z7767 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R Z7827 u108 108),(R u1 Z15 1)⟩,⟨(R u78 Z799 78),(R Z4773 u102 102),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u106 Z1753 106),(R Z5589 u107 107),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2658,Z6866,Z2658,Z2658⟩⟩,⟨⟨(R Z268 u14 14),Z3882,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1008 84),(R Z4888 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1923 u69 69),Z5689,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2858,Z7038,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z424 65),(R Z4322 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),Z5301,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u106 Z2171 106),(R Z5802 u107 107),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3301 126),(R Z7283 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4551 u102 102) u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u93 Z1484 93),Z5406,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6725,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3475,(R Z7601 u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z4798 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,(R Z5618 u107 107),Z1814,Z1814⟩,⟨(R u52 Z2680 52),Z6893,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z314 7),Z4022,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1056,Z5200,Z1056,Z1056⟩,⟨(R u7 Z1993 7),Z5705,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2912,(R Z7154 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4366 u91 91) u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1217,Z5340,Z1217,Z1217⟩,⟨Z2213,Z5820,Z2213,Z2213⟩,⟨Z3333,(R Z7419 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z680 78),Z4630,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u93 Z1581 93),(R (R Z5445 u91 91) u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2489,Z6763,Z2489,Z2489⟩,⟨Z3530,(R Z7692 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z895,(R Z4840 u107 107),Z895,Z895⟩,⟨(R u52 Z1830 52),(R Z5642 u127 127),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2767 u125 125),Z6917,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4223,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,(R Z5247 u102 102),Z1105,Z1105⟩,⟨Z2038,(R (R Z5731 u102 102) u127 127),Z2038,Z2038⟩,⟨(R u121 Z2957 121),Z7201,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,Z4463,Z519,Z519⟩,⟨(R u121 Z1270 121),(R Z5362 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2297 46),Z5838,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3380,Z7458,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),Z4662,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1650,(R (R Z5474 u91 91) u107 107),Z1650,Z1650⟩,⟨(R u121 Z2541 121),Z6803,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R Z7749 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3833,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z938 u20 20),(R Z4869 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5673 u107 107),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2833,(R Z6978 u108 108),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z366 71),(R Z4278 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R Z5266 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u102 102),(R Z5748 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z3046 121),(R Z7250 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z561,(R Z4510 u127 127),Z561,Z561⟩,⟨(R Z1362 u28 28),Z5390,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2401,(R Z5856 u127 127),Z2401,Z2401⟩,⟨Z3427,(R (R Z7527 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z775,Z4695,Z775,Z775⟩,⟨(R u65 Z1698 65),(R (R Z5493 u91 91) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6843 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3635,(R Z7787 u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R Z7839 u108 108),(R u65 Z19 65)⟩,⟨Z804,Z4779,Z804,Z804⟩,⟨Z1765,Z5594,Z1765,Z1765⟩,⟨(R Z2662 u116 116),Z6875,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z272 u14 14),Z3886,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4892,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u46 Z1933 46),Z5693,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R Z2873 u127 127),Z7050,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4338 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1196,Z5308,Z1196,Z1196⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z5807 u107 107),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 Z3305 126),(R Z7289 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z599,(R Z4601 u107 107),Z599,Z599⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5410,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6739,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3498,(R Z7614 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3753,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R Z4807 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R Z5623 u107 107),Z1818,Z1818⟩,⟨Z2719,(R Z6897 u108 108),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z319 71),Z4031,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1067 93),Z5206,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2007 71),(R (R Z5718 u102 102) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2924,Z7173,Z2924,Z2924⟩⟩,⟨⟨(R u106 (R u78 Z484 78) 106),(R Z4427 u102 102),(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,⟨Z1222,Z5347,Z1222,Z1222⟩,⟨Z2250,Z5824,Z2250,Z2250⟩,⟨Z3341,(R Z7440 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4638,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1614,(R Z5449 u91 91),Z1614,Z1614⟩,⟨(R (R Z2502 u108 108) u110 110),Z6779,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3546,(R Z7723 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z87,Z3805,Z87,Z87⟩,⟨(R u84 Z902 84),Z4845,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u52 Z1834 52),Z5650,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 Z2800 126),Z6937,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4235,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,Z5253,Z1114,Z1114⟩,⟨Z2047,(R Z5735 u102 102),Z2047,Z2047⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7211 u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4477 u107 107),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1288,(R Z5367 u102 102),Z1288,Z1288⟩,⟨(R Z2321 u61 61),Z5844,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3386,Z7478,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),(R Z4670 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1656 u94 94),(R (R (R Z5480 u91 91) u107 107) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2548 121),Z6815,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,(R Z7754 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3854,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z943,(R Z4874 u107 107),Z943,Z943⟩,⟨Z1873,(R Z5677 u107 107),Z1873,Z1873⟩,⟨Z2839,(R Z6988 u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z370 71),Z4286,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R Z5280 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2081,(R Z5789 u107 107),Z2081,Z2081⟩,⟨Z3104,(R Z7254 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z573,(R Z4523 u102 102),Z573,Z573⟩,⟨(R Z1366 u28 28),Z5394,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2408,(R Z5865 u127 127),Z2408,Z2408⟩,⟨Z3437,(R Z7578 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R Z781 u14 14),Z4703,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R u65 Z1704 65),(R (R Z5498 u91 91) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2617 52),Z6849,(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3644,(R Z7793 u108 108),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,Z7809,(R u1 Z6 1)⟩,⟨(R u78 Z787 78),Z4722,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1735,(R Z5503 u91 91),Z1735,Z1735⟩,⟨Z2629,Z6857,Z2629,Z2629⟩⟩,⟨⟨(R u84 Z187 84),Z3863,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z997 84),Z4879,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1908,Z5682,Z1908,Z1908⟩,⟨Z2848,Z7016,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z396 1),Z4299,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1163 71),Z5289,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),(R Z5794 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z7261 u108 108),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z580,(R Z4534 u102 102),Z580,Z580⟩,⟨(R u84 Z1435 84),Z5399,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2417,(R Z5871 u127 127),Z2417,Z2417⟩,⟨Z3446,(R Z7590 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z819 1),Z4787,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1790,(R Z5600 u102 102),Z1790,Z1790⟩,⟨(R u52 Z2668 52),Z6886,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z302 7),Z4001,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1023,Z4898,Z1023,Z1023⟩,⟨Z1977,Z5698,Z1977,Z1977⟩,⟨Z2878,(R Z7103 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4347 u91 91),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1207 u20 20),(R Z5320 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2196,(R Z5812 u107 107),Z2196,Z2196⟩,⟨Z3319,(R Z7357 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z4614 u107 107),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z1559,Z5415,Z1559,Z1559⟩,⟨Z2459,Z6751,Z2459,Z2459⟩,⟨Z3506,Z7631,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z882,(R Z4829 u107 107),Z882,Z882⟩,⟨Z1823,Z5630,Z1823,Z1823⟩,⟨(R (R Z2744 u54 54) u61 61),Z6905,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4191,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,(R Z5216 u91 91),Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R (R (R Z5724 u102 102) u107 107) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2930 u116 116),(R Z7192 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z499,Z4443,Z499,Z499⟩,⟨(R u84 Z1227 84),Z5355,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2261,Z5830,Z2261,Z2261⟩,⟨Z3357,(R (R Z7449 u28 28) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),Z4649,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R (R Z5456 u91 91) u102 102),Z1637,Z1637⟩,⟨(R u57 Z2509 57),(R Z6789 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,(R (R Z7737 u28 28) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3821,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,(R Z4851 u102 102),Z907,Z907⟩,⟨Z1845,(R Z5657 u102 102),Z1845,Z1845⟩,⟨(R u126 Z2816 126),Z6952,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4251 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1126 u94 94),(R (R Z5259 u102 102) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2061,(R Z5740 u102 102),Z2061,Z2061⟩,⟨(R u57 Z3022 57),Z7224,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z548,Z4490,Z548,Z548⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5382 u107 107),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5849 u127 127),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3413,Z7505,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z746 71),Z4681,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R Z5485 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2570,Z6830,Z2570,Z2570⟩,⟨Z3615,(R Z7762 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R Z7823 u108 108),(R u1 Z12 1)⟩,⟨(R u78 Z796 78),(R Z4730 u127 127),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1741,(R (R Z5507 u91 91) u127 127),Z1741,Z1741⟩,⟨Z2655,Z6863,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),Z4883,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1920 u69 69) u102 102),(R Z5686 u127 127),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,⟨Z2854,Z7024,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z418 65),Z4307,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),Z5296,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5799 u107 107),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7274 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z589,(R Z4546 u102 102),Z589,Z589⟩,⟨Z1439,Z5403,Z1439,Z1439⟩,⟨Z2425,Z6719,Z2425,Z2425⟩,⟨Z3470,(R Z7594 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z827 1),Z4794,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1797,(R Z5605 u102 102),Z1797,Z1797⟩,⟨(R u52 Z2674 52),Z6890,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4014 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u93 Z1051 93),(R Z4903 u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1987 7),Z5702,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u52 Z2897 52),(R Z7132 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4359 u91 91),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1212,(R Z5324 u91 91),Z1212,Z1212⟩,⟨Z2207,Z5817,Z2207,Z2207⟩,⟨Z3325,(R Z7392 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u93 Z641 93),Z4621,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1572,(R Z5437 u91 91),Z1572,Z1572⟩,⟨(R u46 Z2467 46),Z6757,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3524,(R (R Z7648 u28 28) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z891 84),Z4835,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1827,Z5638,Z1827,Z1827⟩,⟨Z2761,Z6911,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z332 71),Z4207,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5236 u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R Z5728 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7197,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z514,Z4451,Z514,Z514⟩,⟨(R u57 Z1239 57),Z5359,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2268 u42 42),Z5835,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3375,Z7455,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z4655,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1641,(R (R Z5461 u91 91) u102 102),Z1641,Z1641⟩,⟨Z2530,Z6795,Z2530,Z2530⟩,⟨Z3570,(R (R Z7744 u28 28) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3826,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R Z4856 u102 102),Z917,Z917⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5661 u102 102),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2827,Z6965,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z363 71),Z4266,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z5263 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2074,(R Z5745 u102 102),Z2074,Z2074⟩,⟨(R u57 Z3032 57),(R Z7244 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z555,Z4498,Z555,Z555⟩,⟨Z1352,(R Z5387 u107 107),Z1352,Z1352⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5853,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3422,Z7519,Z3422,Z3422⟩⟩,⟨⟨Z758,Z4687,Z758,Z758⟩,⟨(R u65 Z1692 65),(R Z5489 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,(R Z6839 u28 28),Z2605,Z2605⟩,⟨Z3619,(R Z7778 u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R Z7829 u108 108),(R u1 Z16 1)⟩,⟨(R u78 Z800 78),Z4776,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1754,Z5590,Z1754,Z1754⟩,⟨Z2659,Z6868,Z2659,Z2659⟩⟩,⟨⟨(R Z269 u14 14),Z3883,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1010 84),Z4889,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1925,Z5690,Z1925,Z1925⟩,⟨Z2863,(R Z7043 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z427 65),(R Z4323 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,Z5305,Z1182,Z1182⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z5803 u107 107),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 Z3302 126),Z7284,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4590 u107 107),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u93 Z1487 93),(R Z5407 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2449 u107 107),Z6731,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3489,Z7602,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R Z4801 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1815 u107 107),(R Z5619 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u52 Z2683 52),Z6894,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z315 7),Z4026,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u93 Z1058 93),Z5201,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1995 7),(R Z5706 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2913,Z7155,Z2913,Z2913⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z4367 u91 91) u127 127),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u84 Z1219 84),(R Z5343 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2247,Z5821,Z2247,Z2247⟩,⟨Z3335,Z7420,Z3335,Z3335⟩⟩,⟨⟨(R u78 Z683 78),Z4631,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u93 Z1582 93),(R Z5446 u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2490,Z6771,Z2490,Z2490⟩,⟨Z3531,(R (R Z7693 u28 28) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,Z4842,Z897,Z897⟩,⟨Z1831,Z5644,Z1831,Z1831⟩,⟨(R Z2769 u125 125),Z6920,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4226,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1106,(R Z5249 u107 107),Z1106,Z1106⟩,⟨Z2041,(R Z5732 u102 102),Z2041,Z2041⟩,⟨(R u121 Z2961 121),Z7203,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z520,(R Z4466 u127 127),Z520,Z520⟩,⟨(R u121 Z1271 121),(R (R Z5364 u102 102) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2300 46),Z5839,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3382,(R Z7470 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),Z4663,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1652,(R (R Z5475 u91 91) u107 107),Z1652,Z1652⟩,⟨(R u121 Z2542 121),(R Z6808 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3578,(R (R Z7750 u28 28) u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z163,Z3835,Z163,Z163⟩,⟨(R Z940 u20 20),(R Z4870 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5674 u107 107),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2834,(R Z6982 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z367 71),(R Z4279 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R (R Z5267 u102 102) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2078 u102 102),(R Z5750 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7251 u28 28),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z564,(R (R Z4518 u102 102) u107 107),Z564,Z564⟩,⟨(R Z1363 u28 28),Z5391,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2402,Z5860,Z2402,Z2402⟩,⟨Z3428,Z7549,Z3428,Z3428⟩⟩,⟨⟨Z777,Z4698,Z777,Z777⟩,⟨(R u65 Z1700 65),(R Z5494 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u122 122),(R (R Z6844 u28 28) u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3637,Z7788,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3699,(R Z7843 u108 108),(R u65 Z21 65)⟩,⟨Z809,Z4781,Z809,Z809⟩,⟨Z1773,Z5595,Z1773,Z1773⟩,⟨(R Z2663 u116 116),(R Z6878 u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z285,Z3911,Z285,Z285⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4893 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1937,Z5694,Z1937,Z1937⟩,⟨Z2874,(R Z7078 u108 108),Z2874,Z2874⟩⟩,⟨⟨Z436,(R Z4339 u91 91),Z436,Z436⟩,⟨Z1197,Z5310,Z1197,Z1197⟩,⟨Z2190,(R Z5808 u107 107),Z2190,Z2190⟩,⟨(R u126 Z3306 126),Z7298,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4602 u107 107),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5411 u127 127),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6743,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3500,Z7615,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R Z4808 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,Z5625,Z1819,Z1819⟩,⟨Z2735,Z6898,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z320 71),Z4034,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1072 u69 69),(R Z5210 u91 91),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2010 71),(R (R Z5719 u102 102) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2925 u116 116),(R Z7178 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4434 u107 107),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1223,Z5348,Z1223,Z1223⟩,⟨Z2251,Z5825,Z2251,Z2251⟩,⟨Z3351,Z7443,Z3351,Z3351⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4639,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5450 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6782,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3547,(R Z7733 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3806,Z88,Z88⟩,⟨(R u84 Z903 84),Z4846,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u52 Z1835 52),(R Z5651 u127 127),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u126 Z2803 126),Z6939,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4239,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1118,Z5254,Z1118,Z1118⟩,⟨Z2052,(R Z5736 u102 102),Z2052,Z2052⟩,⟨Z3018,(R Z7217 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4478 u107 107),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5368 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2332,Z5845,Z2332,Z2332⟩,⟨Z3388,Z7482,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z739 71),(R Z4671 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1658 u94 94),(R Z5481 u91 91),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2550 121),Z6817,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,(R (R Z7755 u28 28) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3858,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z944 84),(R (R Z4875 u107 107) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1879,(R Z5678 u107 107),Z1879,Z1879⟩,⟨Z2840,(R Z6996 u28 28),Z2840,Z2840⟩⟩,⟨⟨Z386,Z4287,Z386,Z386⟩,⟨(R u7 Z1148 7),(R Z5282 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u102 102),(R Z5790 u107 107),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z7256 u28 28),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z574,(R Z4526 u102 102),Z574,Z574⟩,⟨(R u84 Z1431 84),Z5395,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2411,Z5866,Z2411,Z2411⟩,⟨Z3439,(R Z7584 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R Z782 u14 14),(R Z4706 u127 127),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1706,(R Z5499 u91 91),Z1706,Z1706⟩,⟨(R u52 Z2619 52),(R Z6852 u108 108),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3645,Z7798,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38633 ok38633)
