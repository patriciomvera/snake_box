import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s38806 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211577) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 9371999917527620468764) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 7969786148149640167432) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 7453367402570055188518) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 918820095555379338) (lf 3457387) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 96768365985928) (lf 1053941275965554740) (lf 96768365985928) (lf 96768365985928)) (node (lf 120410282221763) (lf 7969714092754625363980) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355992207350703931434) (lf 8191327257303536304202) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 46732801187861) (lf 1144013270727770164) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 126458065109076) (lf 16040583343) (lf 16040583343)) (node (lf 1080987069898670284) (lf 7969885233938512265236) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1007715)) (node (node (lf 120409073868947) (lf 100065759117336) (lf 120409073868947) (lf 120409073868947)) (node (lf 135252212596902) (lf 972886379418288198) (lf 135252212596902) (lf 135252212596902)) (node (lf 48934106603545) (lf 7010555466210603302938) (lf 48934106603545) (lf 48934106603545)) (lf 3260681))) (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 94569275629730) (lf 117659019165736) (lf 94569275629730) (lf 94569275629730)) (node (lf 116561924366530) (lf 7969885227341442498568) (lf 116561924366530) (lf 116561924366530)) (node (lf 123709555343520) (lf 7674701312056231444522) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1187975) (lf 3219847) (lf 1187975) (lf 1187975)) (node (lf 129205167038635) (lf 116560447045686) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 7231979437793722482700) (lf 44535388872717) (lf 44535388872717)) (lf 69826438324327)) (node (node (lf 30238650343447) (lf 14228217940) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030849705) (lf 126458467762266) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698602707) (lf 972865486348091414) (lf 14698602707) (lf 14698602707)) (lf 958517)) (node (node (lf 10805813403) (lf 8634058094784834912280) (lf 10805813403) (lf 10805813403)) (node (lf 11585104749883086422042) (lf 6124985639985762959368) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123159866671256) (lf 6272631663363885400096) (lf 123159866671256) (lf 123159866671256)) (lf 3162391))) (node (node (node (lf 1122439) (lf 3375445) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 112161729380396) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489704943750) (lf 6493920523659648335884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 7969885249331675054128) (lf 1892455) (lf 1892455))) (node (node (lf 5435957257) (lf 702645114081869848) (lf 5435957257) (lf 5435957257)) (node (lf 1351106279510458380) (lf 117660227125306) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6376005711) (lf 909808493555531796) (lf 6376005711) (lf 6376005711)) (lf 140203773485287)) (node (node (lf 5972893719) (lf 819207) (lf 5972893719) (lf 5972893719)) (node (lf 12148170915) (lf 1144042956669141092) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 882809985133166614) (lf 119311307415701) (lf 119311307415701)) (lf 1007723)) (node (node (lf 6375596055) (lf 7527046286976412385308) (lf 6375596055) (lf 6375596055)) (node (lf 4228341807) (lf 6493947543058389352456) (lf 4228341807) (lf 4228341807)) (node (lf 1826911) (lf 8191210140623480274976) (lf 1826911) (lf 1826911)) (lf 3178785))) (node (node (node (lf 1155211) (lf 3277151) (lf 1155211) (lf 1155211)) (node (lf 2751782921) (lf 102266661453876) (lf 2751782921) (lf 2751782921)) (node (lf 565257) (lf 936825693675896844) (lf 565257) (lf 565257)) (node (lf 1108012517094375590) (lf 7969930293024530235454) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1543675923) (lf 10470121500) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 117661435084876) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 7969714097152671875092) (lf 16040714439) (lf 16040714439)) (lf 62129856716849)) (node (node (lf 118757994471560) (lf 6862891440528599253016) (lf 118757994471560) (lf 118757994471560)) (node (lf 99517749035156) (lf 93466340442134) (lf 99517749035156) (lf 99517749035156)) (node (lf 103367511432038939215151126) (lf 999917870841004054) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204243140798)) (node (node (lf 88521156264080) (lf 9371783744745506291740) (lf 88521156264080) (lf 88521156264080)) (node (lf 1144019321196298414) (lf 7231862342004387381256) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123710025195735) (lf 7231889378995314442276) (lf 123710025195735) (lf 123710025195735)) (lf 3260715)))) (node (node (node (node (lf 286731) (lf 3391803) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 94569274638376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 7453340364479616499720) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315920) (lf 8191246172719034187814) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 139275) (lf 3309935) (lf 139275) (lf 139275)) (node (lf 58827831877675) (lf 126455917625396) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509461699) (lf 7305649320498383061004) (lf 129206509461699) (lf 129206509461699)) (lf 129207851638955)) (node (node (lf 117108257235091) (lf 12214255627) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288703017) (lf 139652204838996) (lf 3288703017) (lf 3288703017)) (node (lf 1080987069898670224) (lf 7969930269934786052116) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 811059)) (node (node (lf 8043618171440365453450) (lf 102264782405656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3691421737) (lf 6051162634893771505672) (lf 3691421737) (lf 3691421737)) (node (lf 6510288981) (lf 7453340374375221149722) (lf 6510288981) (lf 6510288981)) (lf 3244301))) (node (node (node (lf 1409359877) (lf 3260743) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 126455112319016) (lf 1368103) (lf 1368103)) (node (lf 6912925767) (lf 7969903241739952013320) (lf 6912925767) (lf 6912925767)) (node (lf 7181492323) (lf 7969876238833885413418) (lf 7181492323) (lf 7181492323))) (node (node (lf 1695883) (lf 3441021) (lf 1695883) (lf 1695883)) (node (lf 129205167022243) (lf 1053942375477182518) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495239061920055308) (lf 7305793435686459179020) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 110621361578709332567638062)) (node (node (lf 84023517546404981246148614) (lf 14362402902) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 132503030800529) (lf 9372026973210245202010) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698569875) (lf 882795691481792534) (lf 14698569875) (lf 14698569875)) (lf 8523800631)) (node (node (lf 10805813397) (lf 8486511163792654336024) (lf 10805813397) (lf 10805813397)) (node (lf 105015911276699) (lf 7969660047360073564168) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844703002650) (lf 7453232291282698944544) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3293463))) (node (node (node (lf 2751668233) (lf 3490133) (lf 2751668233) (lf 2751668233)) (node (lf 8486322024707362447494) (lf 117659287601196) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 4765294601) (lf 7453151215494289850380) (lf 4765294601) (lf 4765294601)) (node (lf 6912794663) (lf 7305793463174249873470) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731940489) (lf 954846692946640920) (lf 9731940489) (lf 9731940489)) (node (lf 11879686315) (lf 123157785346106) (lf 11879686315) (lf 11879686315)) (node (lf 7449731147) (lf 6125012668180596998164) (lf 7449731147) (lf 7449731147)) (lf 140203773485231)) (node (node (lf 5972893717) (lf 15436144742) (lf 5972893717) (lf 5972893717)) (node (lf 12282388627) (lf 131956831289446) (lf 12282388627) (lf 12282388627)) (node (lf 117112082825364) (lf 972881979022753814) (lf 117112082825364) (lf 117112082825364)) (lf 2089087)) (node (node (lf 2214830105) (lf 7527082315773431414812) (lf 2214830105) (lf 2214830105)) (node (lf 8523341871) (lf 7969687068957837836296) (lf 8523341871) (lf 8523341871)) (node (lf 53332690034719) (lf 7969876233336327274528) (lf 53332690034719) (lf 53332690034719)) (lf 3195173))) (node (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 3288670217) (lf 112162266251316) (lf 3288670217) (lf 3288670217)) (node (lf 729097) (lf 6493947545257412608012) (lf 729097) (lf 729097)) (node (lf 843877) (lf 7674737355146901635140) (lf 843877) (lf 843877))) (node (node (lf 10403094675) (lf 11274616843) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 123158993305676) (lf 4228243495) (lf 4228243495)) (node (lf 6510223437) (lf 8191093040436098662420) (lf 6510223437) (lf 6510223437)) (lf 16175186128)) (node (node (lf 50029859676187) (lf 9371648634557661675544) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309031) (lf 972862189759823898) (lf 4228309031) (lf 4228309031)) (node (lf 135804250415303) (lf 6493974574551758274586) (lf 135804250415303) (lf 135804250415303)) (lf 3187075)) (node (node (lf 123156108083344) (lf 116558702215196) (lf 123156108083344) (lf 123156108083344)) (node (lf 401441) (lf 7453232278088559411208) (lf 401441) (lf 401441)) (node (lf 140202833862871) (lf 7305703376888051138596) (lf 140202833862871) (lf 140202833862871)) (lf 3457325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 8633895973994342301736) (lf 55528894308389) (lf 55528894308389)) (node (lf 6778626117) (lf 7305793433487435923464) (lf 6778626117) (lf 6778626117)) (node (lf 123710025179345) (lf 8781559997477323096102) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 253963) (lf 3482023) (lf 253963) (lf 253963)) (node (lf 90068884478223274941366282) (lf 139650057355316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634004080183119200394) (lf 7453232280287582666764) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 129207784521898)) (node (node (lf 117110136316053) (lf 1008908580441292858) (lf 117110136316053) (lf 117110136316053)) (node (lf 7583703085) (lf 1144031961552814166) (lf 7583703085) (lf 7583703085)) (node (lf 6107603027) (lf 792718200033984534) (lf 6107603027) (lf 6107603027)) (lf 2023635)) (node (node (lf 18143888236557) (lf 954846690597830680) (lf 18143888236557) (lf 18143888236557)) (node (lf 434201) (lf 7231754255613330292744) (lf 434201) (lf 434201)) (node (lf 123709622509781) (lf 7969885237237047148570) (lf 123709622509781) (lf 123709622509781)) (lf 3244303))) (node (node (node (lf 2483134469) (lf 3244363) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 810742497637990444) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118211393151171) (lf 8191327221019652587528) (lf 118211393151171) (lf 118211393151171)) (node (lf 15504007331) (lf 8781559999676346351658) (lf 15504007331) (lf 15504007331))) (node (node (lf 927837190414745734) (lf 3359103) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 8633913990596238000266) (lf 9371981917422762115126) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724033677) (lf 7969903243938975268876) (lf 114912724033677) (lf 114912724033677)) (lf 140203907735787)) (node (node (lf 18143619768341) (lf 1144031961552699403) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 126458870415456) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 909818389160312854) (lf 46734814781461) (lf 46734814781461)) (lf 17114783975)) (node (node (lf 2214846491) (lf 126454038577176) (lf 2214846491) (lf 2214846491)) (node (lf 1532077) (lf 882780298318888968) (lf 1532077) (lf 1532077)) (node (lf 122610245066955) (lf 7231916398394055458848) (lf 122610245066955) (lf 122610245066955)) (lf 3244315))) (node (node (node (lf 83572548509830) (lf 3424599) (lf 83572548509830) (lf 83572548509830)) (node (lf 2751782949) (lf 11543543852) (lf 2751782949) (lf 2751782949)) (node (lf 729159) (lf 8781316788803793485836) (lf 729159) (lf 729159)) (node (lf 127008828350631) (lf 8191237178713918963774) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10805715081) (lf 10201653272) (lf 10805715081) (lf 10805715081)) (node (lf 97318390243469) (lf 126456320278586) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 7305604288900155785236) (lf 14027448523) (lf 14027448523)) (lf 9372026984762366017710)) (node (node (lf 88520954912905) (lf 15704580202) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 139654083887216) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 936856480001851414) (lf 48934106587159) (lf 48934106587159)) (lf 14093884496544902398014)) (node (node (lf 2214797329) (lf 8633886960198017777692) (lf 2214797329) (lf 2214797329)) (node (lf 105015911309487) (lf 7305631303900850290696) (lf 105015911309487) (lf 105015911309487)) (node (lf 52232909938767) (lf 8191246169420499304480) (lf 52232909938767) (lf 52232909938767)) (lf 3211559))) (node (node (node (lf 42333143932933) (lf 3539297) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318121824421) (lf 9371900851529957670964) (lf 97318121824421) (lf 97318121824421)) (node (lf 58829979639883) (lf 7969687071156861091852) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584129065) (lf 7969930296323065118788) (lf 7584129065) (lf 7584129065))) (node (node (lf 14161240211) (lf 954862086109429812) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 131955086458956) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298487312) (lf 7969759133148945661972) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16174940336)) (node (node (lf 50031738707987) (lf 6862999526919656341528) (lf 50031738707987) (lf 50031738707987)) (node (lf 7986405415) (lf 909818392448942118) (lf 7986405415) (lf 7986405415)) (node (lf 999917878962176198) (lf 7969714100451206758426) (lf 999917878962176198) (lf 999917878962176198)) (lf 3293443)) (node (node (lf 2886000675) (lf 1008892085149630492) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 7305676339897124077576) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612367) (lf 7674755351953225105444) (lf 140202699612367) (lf 140202699612367)) (lf 3244337)))) (node (node (node (node (lf 1204363) (lf 3309887) (lf 1204363) (lf 1204363)) (node (lf 95119098552483) (lf 9371783751342576058408) (lf 95119098552483) (lf 95119098552483)) (node (lf 117111747289283) (lf 8191237149027105013768) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709958062288) (lf 7453277332776530870314) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 647199) (lf 3539315) (lf 647199) (lf 647199)) (node (lf 96218878664867) (lf 918834386253217846) (lf 96218878664867) (lf 96218878664867)) (node (lf 1679437) (lf 7453250294686092181516) (lf 1679437) (lf 1679437)) (lf 69826572574827)) (node (node (lf 954862087250813074) (lf 1144016569262653498) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7583703057) (lf 9372026971011221946454) (lf 7583703057) (lf 7583703057)) (node (lf 14430150867) (lf 999883785980035094) (lf 14430150867) (lf 14430150867)) (lf 1728691)) (node (node (lf 1279039888305635340) (lf 8265105198911463276568) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 34638576050203) (lf 8781280757807751200776) (lf 34638576050203) (lf 34638576050203)) (node (lf 123159866687700) (lf 8781559990880253329434) (lf 123159866687700) (lf 123159866687700)) (lf 3178773))) (node (node (node (lf 73735) (lf 3490125) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 8633895976193365557292) (lf 100617059377319) (lf 100617059377319)) (node (lf 963883583311200390) (lf 5903624713299868942348) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 6778806341) (lf 7969849220534656024624) (lf 6778806341) (lf 6778806341))) (node (node (lf 3288473613) (lf 3473791) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 112162668904506) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362968211596) (lf 693635708220522516) (lf 114362968211596) (lf 114362968211596)) (lf 132507192058063)) (node (node (lf 2214797335) (lf 15033491552) (lf 2214797335) (lf 2214797335)) (node (lf 3557187603) (lf 9372026976508780085344) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486509076) (lf 972870983906312214) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 16577781943)) (node (node (lf 2080595991) (lf 139648178307096) (lf 2080595991) (lf 2080595991)) (node (lf 1417373) (lf 972852292208476168) (lf 1417373) (lf 1417373)) (node (lf 122060489244826) (lf 7305766425083811184672) (lf 122060489244826) (lf 122060489244826)) (lf 3375389))) (node (node (node (lf 106507) (lf 3440987) (lf 106507) (lf 106507)) (node (lf 26940786663433) (lf 131952938975276) (lf 26940786663433) (lf 26940786663433)) (node (lf 663621) (lf 765688905285681164) (lf 663621) (lf 663621)) (node (lf 135805189808295) (lf 8191246185913173721150) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14027071633) (lf 954848891969896476) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 131953878499386) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 6493974571253223391252) (lf 13893198023) (lf 13893198023)) (lf 9372022478413690945710)) (node (node (lf 87971199090824) (lf 16107266160) (lf 87971199090824) (lf 87971199090824)) (node (lf 11363716796102272647188) (lf 720652914447876108) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48934106488855) (lf 999907975236206614) (lf 48934106488855) (lf 48934106488855)) (lf 140204310257855)) (node (node (lf 88521223381137) (lf 8633895967397272535068) (lf 88521223381137) (lf 88521223381137)) (node (lf 105015844192430) (lf 8191075019440519381000) (lf 105015844192430) (lf 105015844192430)) (node (lf 69825364418591) (lf 8191327234213792120864) (lf 69825364418591) (lf 69825364418591)) (lf 3326247))) (node (node (node (lf 81000834017446539126980612) (lf 3506533) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792726454291169416) (lf 119858847760436) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99740291233317385788735498) (lf 7231844329804901122060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 8781650085962545086532) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 29139004497941) (lf 12080021515) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226795) (lf 123159530176596) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353741) (lf 7969849205141493235732) (lf 132506252353741) (lf 132506252353741)) (lf 958515)) (node (node (lf 85232590957989897410068490) (lf 98966247473176) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802505322663) (lf 972881980969123902) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951430) (lf 7453232287984164061210) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3383707)) (node (node (lf 11476967587) (lf 10469802012) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 7231916385199915925512) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621479630) (lf 7453250308979743342630) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3424565))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 131951865233436) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 8781442887394336833544) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 8191237165519779430438) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 918828891648401546) (lf 3162479) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1400875) (lf 12080414772) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 8191075021639542636556) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 8781623067663315697738) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 83417800140907063963435012) (lf 954863185621057590) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715651750) (lf 128657088397396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229322190992) (lf 8191246162823429537812) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1007699)) (node (node (lf 837755303000948874) (lf 9371765728147973521432) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 135252682399910) (lf 5460866824533992112136) (lf 135252682399910) (lf 135252682399910)) (node (lf 6510288983) (lf 7453277323980437848090) (lf 6510288983) (lf 6510288983)) (lf 3293449))) (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 98967322140834) (lf 119858042454056) (lf 98967322140834) (lf 98967322140834)) (node (lf 14228750533) (lf 8191246156226359771144) (lf 14228750533) (lf 14228750533)) (node (lf 1859683) (lf 7969849217236121141290) (lf 1859683) (lf 1859683))) (node (node (lf 1433745) (lf 3375485) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 117659958689846) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495239061920104516) (lf 7453340366678639755276) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 69826438324303)) (node (node (lf 47832447000599) (lf 981902375571374166) (lf 47832447000599) (lf 47832447000599)) (node (lf 97318390276241) (lf 128657491050586) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430134467) (lf 999887084514967574) (lf 14430134467) (lf 14430134467)) (lf 2023543)) (node (node (lf 10537361557) (lf 119856968712216) (lf 10537361557) (lf 10537361557)) (node (lf 12819325107) (lf 7010429355525432049672) (lf 12819325107) (lf 12819325107)) (node (lf 1794139) (lf 7453223284083444187168) (lf 1794139) (lf 1794139)) (lf 3211543))) (node (node (node (lf 1368199) (lf 3391829) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 954857685714108460) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436399685) (lf 7010429357724455305228) (lf 5436399685) (lf 5436399685)) (node (lf 7449927751) (lf 7969903263730184568880) (lf 7449927751) (lf 7449927751))) (node (node (lf 3288604689) (lf 810731504870522904) (lf 3288604689) (lf 3288604689)) (node (lf 1351104630041640972) (lf 8634058113476532584506) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449747535) (lf 936830091722407956) (lf 7449747535) (lf 7449747535)) (lf 131407411994831)) (node (node (lf 2214797333) (lf 1106020) (lf 2214797333) (lf 2214797333)) (node (lf 12148170899) (lf 16107044964) (lf 12148170899) (lf 12148170899)) (node (lf 118761551708356) (lf 891817184522125334) (lf 118761551708356) (lf 118761551708356)) (lf 1007707)) (node (node (lf 6375858207) (lf 7822194192156302082076) (lf 6375858207) (lf 6375858207)) (node (lf 4228341791) (lf 7010456377123196321800) (lf 4228341791) (lf 4228341791)) (node (lf 53332690034775) (lf 7305793446681575456800) (lf 53332690034775) (lf 53332690034775)) (lf 3211553))) (node (node (node (lf 1269899) (lf 3318163) (lf 1269899) (lf 1269899)) (node (lf 26940786647049) (lf 9371783757939645825076) (lf 26940786647049) (lf 26940786647049)) (node (lf 729169) (lf 972854491231731724) (lf 729169) (lf 729169)) (node (lf 1108016365720617126) (lf 8191291221909447508030) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1812111379) (lf 963862688562855976) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 119860458373196) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 8191075026037589147668) (lf 16040845519) (lf 16040845519)) (lf 7583965233)) (node (node (lf 972865490711117960) (lf 702645111464624152) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1499191) (lf 720660610626617370) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 6051252716781923729434) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 140203706269886)) (node (node (lf 1008894837687255184) (lf 112160655638556) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 516145) (lf 7453223270889304653832) (lf 516145) (lf 516145)) (node (lf 123710025195727) (lf 7305676355290286866468) (lf 123710025195727) (lf 123710025195727)) (lf 3309867)))) (node (node (node (node (lf 548875) (lf 3440955) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 98967321215016) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 7674701293364533772296) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315872) (lf 7674755353052736733222) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 253969) (lf 3342703) (lf 253969) (lf 253969)) (node (lf 58827831894059) (lf 128654940913716) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314800843) (lf 7453223273088327909388) (lf 129207314800843) (lf 129207314800843)) (lf 130857656139978)) (node (node (lf 117108525670547) (lf 12214951990) (lf 117108525670547) (lf 117108525670547)) (node (lf 26941055115281) (lf 119861129461846) (lf 26941055115281) (lf 26941055115281)) (node (lf 1080987069898653840) (lf 8191327227616722354196) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 679987)) (node (node (lf 981886983751221386) (lf 9371783742546483036184) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 450601) (lf 6272523563778688778248) (lf 450601) (lf 450601)) (node (lf 53332287332377) (lf 7969849208440028119066) (lf 53332287332377) (lf 53332287332377)) (lf 3293453))) (node (node (node (lf 2483101701) (lf 3293511) (lf 2483101701) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 128654135607336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630151012419) (lf 8191264170624869285896) (lf 56630151012419) (lf 56630151012419)) (node (lf 6913024067) (lf 7453376411968333201450) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433735) (lf 3473789) (lf 1433735) (lf 1433735)) (node (lf 6862972516324592599178) (lf 12214632502) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 7969876222341210996748) (lf 114912724082885) (lf 114912724082885)) (lf 110621361578709332299202606)) (node (node (lf 84023517546408279848181766) (lf 14362001419) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 797232803100295312) (lf 139652607492186) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8043744303020015894674) (lf 909817289648668694) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7986798679)) (node (node (lf 10805813389) (lf 123155503644696) (lf 10805813389) (lf 10805813389)) (node (lf 105015911211163) (lf 693629111150755848) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696389844702937114) (lf 7969741125347505913888) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3326231))) (node (node (node (lf 79790579942186610048679940) (lf 3539285) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 119858310889516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973352519) (lf 7674512144379207122956) (lf 5973352519) (lf 5973352519)) (node (lf 61029808136231) (lf 7453367415764194721854) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10805715085) (lf 981868290979348504) (lf 10805715085) (lf 10805715085)) (node (lf 11611234469) (lf 1053944574500438074) (lf 11611234469) (lf 11611234469)) (node (lf 6375989319) (lf 6272586620770541846548) (lf 6375989319) (lf 6375989319)) (lf 140203773452495)) (node (node (lf 2214797321) (lf 15435874315) (lf 2214797321) (lf 2214797321)) (node (lf 12550824099) (lf 139653412798566) (lf 12550824099) (lf 12550824099)) (node (lf 118761551593620) (lf 999903577189629974) (lf 118761551593620) (lf 118761551593620)) (lf 69826438225983)) (node (node (lf 53328528777241) (lf 8043591149838238384156) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341855) (lf 8781343808202534502408) (lf 8523341855) (lf 8523341855)) (node (lf 69825498701911) (lf 7453376406470775062560) (lf 69825498701911) (lf 69825498701911)) (lf 3227941))) (node (node (node (lf 24740957921293) (lf 3440993) (lf 24740957921293) (lf 24740957921293)) (node (lf 401449) (lf 8043735278220454035508) (lf 401449) (lf 401449)) (node (lf 1663051) (lf 7010456379322219577356) (lf 1663051) (lf 1663051)) (node (lf 925799) (lf 7969885260326791331908) (lf 925799) (lf 925799))) (node (node (lf 12013707411) (lf 11275427880) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 13691027532) (lf 7449468967) (lf 7449468967)) (node (lf 7583965261) (lf 7453232284685629177876) (lf 7583965261) (lf 7583965261)) (lf 16175186096)) (node (node (lf 32437539397651) (lf 8264898033328603856920) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228309015) (lf 855771897982861344) (lf 4228309015) (lf 4228309015)) (node (lf 122609976631495) (lf 7010483408616565243930) (lf 122609976631495) (lf 122609976631495)) (lf 3195139)) (node (node (lf 1335331) (lf 9371900838335818137628) (lf 1335331) (lf 1335331)) (node (lf 175926021586976) (lf 6494019600652427411464) (lf 175926021586976) (lf 175926021586976)) (node (lf 140202833862863) (lf 7231979450987862016036) (lf 140202833862863) (lf 140202833862863)) (lf 3522861)))) (node (node (node (node (lf 1204359) (lf 3211583) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 100066832859176) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778691653) (lf 7453367386077380771848) (lf 6778691653) (lf 6778691653)) (node (lf 123710025179297) (lf 8191327237512327004198) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 385035) (lf 3359091) (lf 385035) (lf 385035)) (node (lf 90068884532267570048622602) (lf 837769592960401462) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634058124478226456714) (lf 7969741114352389636108) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1071985919098699946)) (node (node (lf 117110136348821) (lf 1053944576715079738) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695672337) (lf 126458199326806) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107619411) (lf 855768595756695574) (lf 6107619411) (lf 6107619411)) (lf 2023603)) (node (node (lf 15944730714125) (lf 116558433779736) (lf 15944730714125) (lf 15944730714125)) (node (lf 335897) (lf 7453115184498247565320) (lf 335897) (lf 335897)) (node (lf 119311441764505) (lf 7674755346455666966554) (lf 119311441764505) (lf 119311441764505)) (lf 3260687))) (node (node (node (lf 4630618117) (lf 3260747) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 8633886968994110799916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486173379) (lf 8781650052977196253192) (lf 127007486173379) (lf 127007486173379)) (node (lf 15772442819) (lf 8191327239711350259754) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 8633913991695749628042) (lf 128655075131446) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114362968260804) (lf 7969930265536739541004) (lf 114362968260804) (lf 114362968260804)) (lf 132507192090831)) (node (node (lf 13745439023113) (lf 14630838362) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421747) (lf 128657893703776) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486623812) (lf 999890383049900054) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 17114783959)) (node (node (lf 2214846487) (lf 128653061865496) (lf 2214846487) (lf 2214846487)) (node (lf 1532061) (lf 891787497707847688) (lf 1532061) (lf 1532061)) (node (lf 122610245066907) (lf 7453277327278972731424) (lf 122610245066907) (lf 122610245066907)) (lf 3277083))) (node (node (node (lf 92368641532038) (lf 3490135) (lf 92368641532038) (lf 92368641532038)) (node (lf 22542605918217) (lf 126455380754476) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973270537) (lf 693631310174011404) (lf 5973270537) (lf 5973270537)) (node (lf 135805726941383) (lf 7453376422963449479230) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879456905) (lf 10201686040) (lf 11879456905) (lf 11879456905)) (node (lf 11879686285) (lf 9371981919621785370682) (lf 11879686285) (lf 11879686285)) (node (lf 14027448519) (lf 7453178241490100633620) (lf 14027448519) (lf 14027448519)) (lf 8855513644349823500462)) (node (node (lf 119307817394325) (lf 15704612970) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187621) (lf 909801899371872264) (lf 3557187621) (lf 3557187621)) (node (lf 52232775721031) (lf 909835981346619414) (lf 52232775721031) (lf 52232775721031)) (lf 14093884496544365527102)) (node (node (lf 6509830169) (lf 98966515908636) (lf 6509830169) (lf 6509830169)) (node (lf 140200551866551) (lf 7453205256490795139080) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451415) (lf 7674755349754201849888) (lf 69825364451415) (lf 69825364451415)) (lf 3227943))) (node (node (node (lf 42334217805837) (lf 3375461) (lf 42334217805837) (lf 42334217805837)) (node (lf 92919941079177) (lf 963869283015376948) (lf 92919941079177) (lf 92919941079177)) (node (lf 99739700883462732043010058) (lf 6272613637970259607564) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 827433) (lf 8191291225207982391364) (lf 827433) (lf 827433))) (node (node (lf 945853788618653843) (lf 981883684142137396) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12819243183) (lf 139651667968076) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573325) (lf 7969786154746709934100) (lf 123709085573325) (lf 123709085573325)) (lf 974965)) (node (node (lf 85231410240267290920763402) (lf 7822230218754297856024) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7986405399) (lf 909820591069544490) (lf 7986405399) (lf 7986405399)) (node (lf 1108007568621101266) (lf 8191075029336124031002) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3318163)) (node (node (lf 6644097059) (lf 8486511165991677591580) (lf 6644097059) (lf 6644097059)) (node (lf 5570601027) (lf 7453250292487068925960) (lf 5570601027) (lf 5570601027)) (node (lf 140202699579599) (lf 7969903257133114802212) (lf 140202699579599) (lf 140202699579599)) (lf 3309873)))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 99517145063587) (lf 112161460944936) (lf 99517145063587) (lf 99517145063587)) (node (lf 116561924366530) (lf 8781532959386884407304) (lf 116561924366530) (lf 116561924366530)) (node (lf 123709958062240) (lf 7231979454286396899370) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 647215) (lf 3252619) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 8633995060882726027318) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921925) (lf 7010555458514021908492) (lf 44535388921925) (lf 44535388921925)) (lf 69826572574823)) (node (node (lf 954862087519248530) (lf 13691347020) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 91882494582086001678942224) (lf 139652339056726) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698586323) (lf 855771894291628054) (lf 14698586323) (lf 14698586323)) (lf 135255098540210)) (node (node (lf 1279038238836817932) (lf 117657945423896) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104751532957909034) (lf 666607513118081032) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1008925627905638552) (lf 7969930273233320935450) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3195157))) (node (node (node (lf 188423) (lf 3539277) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 100067101294636) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035941177349128326) (lf 6051198665889813790732) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6778806309) (lf 7305793455477668479024) (lf 6778806309) (lf 6778806309))) (node (node (lf 5435957261) (lf 3506559) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 9371864826031473524794) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 720657306387398676) (lf 1695823) (lf 1695823)) (lf 132507192058031)) (node (node (lf 48930482233367) (lf 15033524320) (lf 48930482233367) (lf 48930482233367)) (node (lf 3959873587) (lf 139653010145376) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 855780690384781334) (lf 119311307530437) (lf 119311307530437)) (lf 16577650871)) (node (node (lf 4228112411) (lf 6715371533333206204444) (lf 4228112411) (lf 4228112411)) (node (lf 102266662387868) (lf 999873890375352328) (lf 102266662387868) (lf 102266662387868)) (node (lf 122060489179290) (lf 7453340377673756033056) (lf 122060489179290) (lf 122060489179290)) (lf 3440925))) (node (node (node (lf 221195) (lf 3473755) (lf 221195) (lf 221195)) (node (lf 3288670247) (lf 139649520484396) (lf 3288670247) (lf 3288670247)) (node (lf 5436383241) (lf 792710503452557324) (lf 5436383241) (lf 5436383241)) (node (lf 1108016365720846534) (lf 8781541996272953114686) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14027202705) (lf 1053928084040663068) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 9372026955618059157562) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 7010483405318030360596) (lf 14966972619) (lf 14966972619)) (lf 1974385)) (node (node (lf 972865490711117960) (lf 17046757502) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12148170917) (lf 738667312957390860) (lf 12148170917) (lf 12148170917)) (node (lf 52232641372183) (lf 936859778536783894) (lf 52232641372183) (lf 52232641372183)) (lf 140203773386943)) (node (node (lf 123705863938201) (lf 100066027552796) (lf 123705863938201) (lf 123705863938201)) (node (lf 139650796044470) (lf 6272631650169745866760) (lf 139650796044470) (lf 139650796044470)) (node (lf 105784551419033653416149022) (lf 8781623044573571514400) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162411))) (node (node (node (lf 112710479126669) (lf 3539301) (lf 112710479126669) (lf 112710479126669)) (node (lf 96768366002340) (lf 9371927873127721943092) (lf 96768366002340) (lf 96768366002340)) (node (lf 113813212455107) (lf 7305631306099873546252) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355992209000575549514) (lf 7969930297422576746566) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 46731190542357) (lf 12080734260) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452267) (lf 9371954912317672259668) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556881) (lf 8191210134026410508308) (lf 123709085556881) (lf 123709085556881)) (lf 974947)) (node (node (lf 102814874558611) (lf 9371756720948718764056) (lf 102814874558611) (lf 102814874558611)) (node (lf 104465887019174) (lf 999903578733396030) (lf 104465887019174) (lf 104465887019174)) (node (lf 1777753) (lf 7969741122048971030554) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 12013838499) (lf 1144000075715608604) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 7305703361494888349704) (lf 14161584323) (lf 14161584323)) (node (lf 1144037465621446862) (lf 7453277330577507614758) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3473717))))) (node (node (node (node (node (lf 286725) (lf 3309881) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 9372026939125384740892) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 7231979435594699227144) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 7453376409769309945894) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7527046286980976582794) (lf 3244399) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 32438747504683) (lf 1144013269855141940) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314784459) (lf 7010501415318493364236) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962027) (lf 8781623070961850581072) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 83418980732527781374738436) (lf 12214255623) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 9371999948313946046548) (lf 1450033) (lf 1450033)) (node (lf 1080978823360118928) (lf 7674755343157132083220) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1007667)) (node (node (lf 981870491076804746) (lf 7822257240352062128152) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1107989974220161190) (lf 630578716099051528) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287348761) (lf 7969786158045244817434) (lf 53332287348761) (lf 53332287348761)) (lf 3178765))) (node (node (node (lf 873787397950750854) (lf 3211591) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 98967590576290) (lf 123156577386536) (lf 98967590576290) (lf 98967590576290)) (node (lf 1630279) (lf 8781541966586139164680) (lf 1630279) (lf 1630279)) (node (lf 6913040483) (lf 8781505956480817807402) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695889) (lf 3391869) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 119858981978166) (lf 129204361715875) (lf 129204361715875)) (node (lf 1495239061920104460) (lf 7969849200743446724620) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 110621361578709332567834670)) (node (node (lf 84022336846697872777953286) (lf 117657073123414) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030833321) (lf 9371999951612480929882) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134419) (lf 765702099425329174) (lf 14430134419) (lf 14430134419)) (lf 8523800679)) (node (node (lf 10537361549) (lf 9371927857734559154200) (lf 10537361549) (lf 10537361549)) (node (lf 12819325099) (lf 7453151213295266594824) (lf 12819325099) (lf 12819325099)) (node (lf 52232909840411) (lf 7969732118148251156512) (lf 52232909840411) (lf 52232909840411)) (lf 3227927))) (node (node (node (lf 1630343) (lf 3424597) (lf 1630343) (lf 1630343)) (node (lf 6715398561535624495238) (lf 116559775957036) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973270597) (lf 7231790286609372577804) (lf 5973270597) (lf 5973270597)) (node (lf 7449927719) (lf 7969930285327948841008) (lf 7449927719) (lf 7449927719))) (node (node (lf 5436088337) (lf 819738704393715736) (lf 5436088337) (lf 5436088337)) (node (lf 1351106279510409228) (lf 119859250413626) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5302214727) (lf 972858889278242836) (lf 5302214727) (lf 5302214727)) (lf 131407411994799)) (node (node (lf 1677893641) (lf 819211) (lf 1677893641) (lf 1677893641)) (node (lf 12550856883) (lf 17046683748) (lf 12550856883) (lf 12550856883)) (node (lf 118761551708308) (lf 909831583300042774) (lf 118761551708308) (lf 118761551708308)) (lf 1007675)) (node (node (lf 1318945) (lf 774704904525938716) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 7305604282303086018568) (lf 8523341883) (lf 8523341883)) (node (lf 53332690034767) (lf 7453367399271520305184) (lf 53332690034767) (lf 53332690034767)) (lf 3244321))) (node (node (node (lf 1400971) (lf 3342687) (lf 1400971) (lf 1400971)) (node (lf 2751766537) (lf 918833286741590068) (lf 2751766537) (lf 2751766537)) (node (lf 5973352457) (lf 6125012663782550487052) (lf 5973352457) (lf 5973352457)) (node (lf 9076870067985174806694) (lf 8781587032269226901566) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812127763) (lf 1053934681110429736) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 1008918473428697164) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 7453223277486374420500) (lf 1712209) (lf 1712209)) (lf 1657386792661942320)) (node (node (lf 1269787) (lf 8486204919017992585240) (lf 1269787) (lf 1269787)) (node (lf 4228309043) (lf 909811794976522266) (lf 4228309043) (lf 4228309043)) (node (lf 119311441748167) (lf 6125039693076896153626) (lf 119311441748167) (lf 119311441748167)) (lf 1148553160883421374)) (node (node (lf 123156108116120) (lf 8043735265026314502172) (lf 123156108116120) (lf 123156108116120)) (node (lf 516129) (lf 8191093033839028895752) (lf 516129) (lf 516129)) (node (lf 140202833862875) (lf 7453250307880231714852) (lf 140202833862875) (lf 140202833862875)) (lf 3326251)))) (node (node (node (node (lf 286739) (lf 3473723) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 6863008542915004121128) (lf 29140078370853) (lf 29140078370853)) (node (lf 5704818755) (lf 7969849198544423469064) (lf 5704818755) (lf 5704818755)) (node (lf 1585320401457250336) (lf 7969903258232626429990) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 385041) (lf 3408241) (lf 385041) (lf 385041)) (node (lf 58827831861283) (lf 9371999930721760002100) (lf 58827831861283) (lf 58827831861283)) (node (lf 129207314768067) (lf 7969732107153134878732) (lf 129207314768067) (lf 129207314768067)) (lf 130857656139946)) (node (node (lf 117110136283283) (lf 1144014370239397942) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695672361) (lf 123159664394326) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 8781623037976501747732) (lf 1728595) (lf 1728595)) (lf 111830139851395718072385586)) (node (node (lf 1286173) (lf 112160387203096) (lf 1286173) (lf 1286173)) (node (lf 450585) (lf 6493884492663606050824) (lf 450585) (lf 450585)) (node (lf 5973385241) (lf 8191210137324945391642) (lf 5973385241) (lf 5973385241)) (lf 3162383))) (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 131952670539816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 8781559980984648679432) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772475619) (lf 7674755355251759988778) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695879) (lf 3506557) (lf 1695879) (lf 1695879)) (node (lf 8633859947400709554314) (lf 1144014369366769718) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082829) (lf 8781532961585907662860) (lf 114912724082829) (lf 114912724082829)) (lf 110621361574202983892762670)) (node (node (lf 84023517546408279781031942) (lf 14362435670) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1080961229026328720) (lf 15033204832) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1744981) (lf 972867685371379734) (lf 1744981) (lf 1744981)) (lf 7986798647)) (node (node (lf 10537312397) (lf 9371954879332323426328) (lf 10537312397) (lf 10537312397)) (node (lf 855786745484361882) (lf 720650709317632008) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12765696388194831515674) (lf 7453250305681208459296) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162395))) (node (node (node (lf 92919001391241) (lf 3359063) (lf 92919001391241) (lf 92919001391241)) (node (lf 1384489) (lf 8634085127377715462188) (lf 1384489) (lf 1384489)) (node (lf 663623) (lf 7969660049559096819724) (lf 663623) (lf 663623)) (node (lf 131407143526599) (lf 7674728344649111994430) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456909) (lf 1008889888743620632) (lf 11879456909) (lf 11879456909)) (node (lf 11611234445) (lf 12483067962) (lf 11611234445) (lf 11611234445)) (node (lf 7449731143) (lf 7010456383720266088468) (lf 7449731143) (lf 7449731143)) (lf 140203773452463)) (node (node (lf 5972959257) (lf 15436177510) (lf 5972959257) (lf 5972959257)) (node (lf 12550824083) (lf 131957099724906) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 891820483057057814) (lf 1761367) (lf 1761367)) (lf 14093884496544902529118)) (node (node (lf 2214830097) (lf 8264952078723155656732) (lf 2214830097) (lf 2214830097)) (node (lf 69823216705591) (lf 7010483398720960593928) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701903) (lf 7674737335355692335136) (lf 69825498701903) (lf 69825498701903)) (lf 3309861))) (node (node (node (lf 42333143965709) (lf 3490145) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288670217) (lf 954862083760619572) (lf 3288670217) (lf 3288670217)) (node (lf 50033081294923) (lf 7305604284502109274124) (lf 50033081294923) (lf 50033081294923)) (node (lf 843817) (lf 8191246189211708604484) (lf 843817) (lf 843817))) (node (node (lf 14161191059) (lf 11543830572) (lf 14161191059) (lf 14161191059)) (node (lf 7449600047) (lf 126457528238156) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 7969741118750436147220) (lf 62128917192781) (lf 62128917192781)) (lf 132507124760752)) (node (node (lf 50031738724379) (lf 92369177608216) (lf 50031738724379) (lf 50031738724379)) (node (lf 7986470967) (lf 972865488294707232) (lf 7986470967) (lf 7986470967)) (node (lf 135804653068487) (lf 7305631313796454940698) (lf 135804653068487) (lf 135804653068487)) (lf 3227907)) (node (node (lf 2617548835) (lf 117658213859356) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 7010528434717234380808) (lf 1597507) (lf 1597507)) (node (lf 122610245099727) (lf 7453340379872779288612) (lf 122610245099727) (lf 122610245099727)) (lf 3178801)))) (node (node (node (node (lf 1335431) (lf 3244351) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 9371765736944066543656) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5704818693) (lf 7674728314962298044424) (lf 5704818693) (lf 5704818693)) (node (lf 123710025113761) (lf 7010555475006696325162) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 385031) (lf 3424627) (lf 385031) (lf 385031)) (node (lf 90068884532266470469812234) (lf 8486340043499488362550) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058123378647646346) (lf 7010528436916257636364) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1957999)) (node (node (lf 810733705035423890) (lf 12483354682) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7583703081) (lf 128657222615126) (lf 7583703081) (lf 7583703081)) (node (lf 6107586627) (lf 909811792090447894) (lf 6107586627) (lf 6107586627)) (lf 1859795)) (node (node (lf 18143888187405) (lf 9371900836136794882072) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405152774043533336) (lf 7674476113383164837896) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 123709622509721) (lf 7969903251635556663322) (lf 123709622509721) (lf 123709622509721)) (lf 3293455))) (node (node (node (lf 2483200005) (lf 3342667) (lf 2483200005) (lf 2483200005)) (node (lf 100616656707747) (lf 98967589650476) (lf 100616656707747) (lf 100616656707747)) (node (lf 127008023044291) (lf 666609712141336588) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772442787) (lf 7305766433879904206896) (lf 15772442787) (lf 15772442787))) (node (node (lf 1140957193) (lf 3408255) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 131953610063926) (lf 1417261) (lf 1417261)) (node (lf 114362968260748) (lf 8191327223218675843084) (lf 114362968260748) (lf 114362968260748)) (lf 132507192090799)) (node (node (lf 1677910037) (lf 14630871130) (lf 1677910037) (lf 1677910037)) (node (lf 3959857203) (lf 9371999954911015813216) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623764) (lf 792726996127137814) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17114783927)) (node (node (lf 4228128799) (lf 9371999915328597213208) (lf 4228128799) (lf 4228128799)) (node (lf 1482925) (lf 909801896485765128) (lf 1482925) (lf 1482925)) (node (lf 122610245001371) (lf 7969786161343779700768) (lf 122610245001371) (lf 122610245001371)) (lf 3293467))) (node (node (node (lf 92369178402950) (lf 3359067) (lf 92369178402950) (lf 92369178402950)) (node (lf 2751782949) (lf 128654404042796) (lf 2751782949) (lf 2751782949)) (node (lf 581641) (lf 720652908340887564) (lf 581641) (lf 581641)) (node (lf 135805726941351) (lf 7674737351848366751806) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14026940553) (lf 1143997877564981272) (lf 14026940553) (lf 14026940553)) (node (lf 11611185293) (lf 128655343566906) (lf 11611185293) (lf 11611185293)) (node (lf 14966989007) (lf 7969687075554907602964) (lf 14966989007) (lf 14966989007)) (lf 9372026984762365821102)) (node (node (lf 119307280490633) (lf 16107044871) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557187605) (lf 909801899774525448) (lf 3557187605) (lf 3557187605)) (node (lf 65427317923927) (lf 936857579513495574) (lf 65427317923927) (lf 65427317923927)) (lf 140204310388959)) (node (node (lf 6509830161) (lf 9371756723147742019612) (lf 6509830161) (lf 6509830161)) (node (lf 140200551866543) (lf 7674566185375712411656) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451407) (lf 7969903254934091546656) (lf 69825364451407) (lf 69825364451407)) (lf 3260711))) (node (node (node (lf 80999653353768227677749252) (lf 3424613) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121824393) (lf 117659824472116) (lf 97318121824393) (lf 97318121824393)) (node (lf 99740291179273090748661770) (lf 6493974566855176880140) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 925737) (lf 8191327254005001420868) (lf 925737) (lf 925737))) (node (node (lf 1220629) (lf 12080021511) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 117661971955796) (lf 16040468655) (lf 16040468655)) (node (lf 132505178595533) (lf 7231979442191768993812) (lf 132505178595533) (lf 132505178595533)) (lf 958563)) (node (node (lf 85232590831888008332066826) (lf 8043591147639215128600) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307581975) (lf 909820591472197674) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068102) (lf 7453223280784909303834) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3350935)) (node (node (lf 6644129827) (lf 8634085118581622439964) (lf 6644129827) (lf 6644129827)) (node (lf 5033746499) (lf 8191120055436793167880) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708973774) (lf 8191291207615796346916) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3375413)))) (node (node (node (node (lf 1597579) (lf 3375425) (lf 1597579) (lf 1597579)) (node (lf 99517413531813) (lf 116559507521576) (lf 99517413531813) (lf 99517413531813)) (node (lf 13691822274) (lf 7453376393276635529224) (lf 13691822274) (lf 13691822274)) (node (lf 123709957996704) (lf 7305766430581369323562) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 81605370723245044590002182) (lf 3449251) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 112162400469046) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 7305703363693911605260) (lf 44535388921869) (lf 44535388921869)) (lf 69826572574799)) (node (node (lf 954862087519273109) (lf 981901276328181844) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 97318524526761) (lf 123159932829786) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916739) (lf 882793492458504214) (lf 14295916739) (lf 14295916739)) (lf 958565)) (node (node (lf 1279039888305586188) (lf 9371909843336049639448) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11585104751532957909018) (lf 5682263782215928414216) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 119311374647448) (lf 8191327230915257237530) (lf 119311374647448) (lf 119311374647448)) (lf 3227925))) (node (node (node (lf 319495) (lf 3342673) (lf 319495) (lf 319495)) (node (lf 127005875314855) (lf 102266124582956) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575395639430) (lf 6124985642184786214924) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 7674728336952530599984) (lf 6778560549) (lf 6778560549))) (node (node (lf 2214731785) (lf 3539327) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 954865382295502906) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 855765297221779476) (lf 5436465227) (lf 5436465227)) (lf 140203907735759)) (node (node (lf 1677910025) (lf 1144037459715145824) (lf 1677910025) (lf 1677910025)) (node (lf 12282405043) (lf 15435874404) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 909823886718533654) (lf 119311307530389) (lf 119311307530389)) (lf 1144050110474928310)) (node (node (lf 6375596059) (lf 8264898035527627112476) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 6051225685288554807304) (lf 1564735) (lf 1564735)) (node (lf 120410617757850) (lf 7674701306558673305632) (lf 120410617757850) (lf 120410617757850)) (lf 3490077))) (node (node (node (lf 352267) (lf 3490139) (lf 352267) (lf 352267)) (node (lf 2751782921) (lf 100067638165556) (lf 2751782921) (lf 2751782921)) (node (lf 729157) (lf 882782497342144524) (lf 729157) (lf 729157)) (node (lf 1108016365720846502) (lf 7674755366246876266558) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7674638256168252833928) (lf 10469212167) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 139650460008506) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 7305631310497920057364) (lf 16040714443) (lf 16040714443)) (lf 7584211025)) (node (node (lf 118757994471572) (lf 17046790270) (lf 118757994471572) (lf 118757994471572)) (node (lf 12148170901) (lf 792710508485935116) (lf 12148170901) (lf 12148170901)) (node (lf 65426780905495) (lf 972888576092618774) (lf 65426780905495) (lf 65426780905495)) (lf 140204243271902)) (node (node (lf 123705863938193) (lf 7822257242551085383708) (lf 123705863938193) (lf 123705863938193)) (node (lf 139650796044462) (lf 6493992579054663139336) (lf 139650796044462) (lf 139650796044462)) (node (lf 105785658228184424664121374) (lf 7453232293481722200100) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195179))) (node (node (node (lf 112711552868493) (lf 3359083) (lf 112711552868493) (lf 112711552868493)) (node (lf 92919873962120) (lf 1008905279289163828) (lf 92919873962120) (lf 92919873962120)) (node (lf 120410416455883) (lf 7453205258689818394636) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355992209000575549482) (lf 8191327255104513048646) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 46732801155093) (lf 1144013270459334708) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 14227898452) (lf 12819226791) (lf 12819226791)) (node (lf 132505178579089) (lf 7453367392674450538516) (lf 132505178579089) (lf 132505178579089)) (lf 974931)) (node (node (lf 120407060603027) (lf 6863008534118911098904) (lf 120407060603027) (lf 120407060603027)) (node (lf 1107989974220161190) (lf 1071961172771455038) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287348821) (lf 7453250302382673575962) (lf 53332287348821) (lf 53332287348821)) (lf 3211529)) (node (node (lf 15235063971) (lf 126454307012636) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 7453277314084833198088) (lf 15235326147) (lf 15235326147)) (node (lf 1144036915530088654) (lf 7305766428382346068006) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3506485))))) (node (node (node (node (node (lf 155659) (lf 3359035) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 139648446742556) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 7305766411889671651336) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 7969885243834116915238) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918828892453707914) (lf 3285391) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 32438613270563) (lf 8634112153373526245428) (lf 32438613270563) (lf 32438613270563)) (node (lf 120410416439491) (lf 7231862344203410636812) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411765419) (lf 8781650096957661364312) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 99516071190675) (lf 12214919222) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583703087) (lf 131955623329876) (lf 7583703087) (lf 7583703087)) (node (lf 8855446076609906966672) (lf 7969903248337021779988) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 811091)) (node (node (lf 981886983818403978) (lf 8633913979596758794264) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 450613) (lf 5903588682303826657288) (lf 450613) (lf 450613)) (node (lf 5973401625) (lf 7231979445490303877146) (lf 5973401625) (lf 5973401625)) (lf 3195149))) (node (node (node (lf 872488965) (lf 3227975) (lf 872488965) (lf 872488965)) (node (lf 98967590600869) (lf 11275108392) (lf 98967590600869) (lf 98967590600869)) (node (lf 6912794691) (lf 7674755336560062316552) (lf 6912794691) (lf 6912794691)) (node (lf 7181475939) (lf 7305793452179133595690) (lf 7181475939) (lf 7181475939))) (node (node (lf 1433739) (lf 3416479) (lf 1433739) (lf 1433739)) (node (lf 129205167055019) (lf 123157516910646) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495237412451287052) (lf 8191210129628363997196) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 110620845065368920025317422)) (node (node (lf 84023517438318590189256710) (lf 1080981567642140758) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030833297) (lf 131956025983066) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 792723697592205334) (lf 14698569923) (lf 14698569923)) (lf 8523800663)) (node (node (lf 88521223348365) (lf 1008889886126374936) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325083) (lf 7674512142180183867400) (lf 12819325083) (lf 12819325083)) (node (lf 12765696389844703002698) (lf 8191093047033168429088) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3277079))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 9371900847131911159852) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581701) (lf 7305577262904345001996) (lf 581701) (lf 581701)) (node (lf 7986798631) (lf 8191327243009885143088) (lf 7986798631) (lf 7986798631))) (node (node (lf 5436219409) (lf 837753102903230488) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292645) (lf 9371927876426256826426) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 5903651739295679725588) (lf 6375989323) (lf 6375989323)) (lf 140203773485263)) (node (node (lf 48929945329673) (lf 1138788) (lf 48929945329673) (lf 48929945329673)) (node (lf 12282388643) (lf 128658296356966) (lf 12282388643) (lf 12282388643)) (node (lf 972894631594852500) (lf 936853181466918934) (lf 972894631594852500) (lf 972894631594852500)) (lf 25502367860)) (node (node (lf 6509830175) (lf 94568469331996) (lf 6509830175) (lf 6509830175)) (node (lf 8523341879) (lf 7453178234893030866952) (lf 8523341879) (lf 8523341879)) (node (lf 69825498701915) (lf 7674728328156437577760) (lf 69825498701915) (lf 69825498701915)) (lf 3277089))) (node (node (node (lf 1663115) (lf 3375457) (lf 1663115) (lf 1663115)) (node (lf 335909) (lf 8633995059783214399540) (lf 335909) (lf 335909)) (node (lf 663561) (lf 6272586616372495335436) (lf 663561) (lf 663561)) (node (lf 7584145509) (lf 8191327250706466537534) (lf 7584145509) (lf 7584145509))) (node (node (lf 5570256915) (lf 11275395112) (lf 5570256915) (lf 5570256915)) (node (lf 7449468971) (lf 8634085144969901506636) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412365) (lf 7969732111551181389844) (lf 53331750412365) (lf 53331750412365)) (lf 132507191877809)) (node (node (lf 32437673631771) (lf 85772107743256) (lf 32437673631771) (lf 32437673631771)) (node (lf 3691405335) (lf 909811795379175450) (lf 3691405335) (lf 3691405335)) (node (lf 122610110881991) (lf 6272613645666841002010) (lf 122610110881991) (lf 122610110881991)) (lf 3162371)) (node (node (lf 123156108116112) (lf 954848889621086236) (lf 123156108116112) (lf 123156108116112)) (node (lf 4228259873) (lf 7010510420318724866056) (lf 4228259873) (lf 4228259873)) (node (lf 123710025162959) (lf 7010555471708161441828) (lf 123710025162959) (lf 123710025162959)) (lf 3375405)))) (node (node (node (node (lf 548899) (lf 3506491) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 7822239234749645635624) (lf 55528357437477) (lf 55528357437477)) (node (lf 5704884293) (lf 8781505937789120135176) (lf 5704884293) (lf 5704884293)) (node (lf 1585320401054597152) (lf 8191264187117543702566) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 647185) (lf 3457393) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 131953475846196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 7231871351402665394188) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 130857655943338)) (node (node (lf 117108525703317) (lf 981886982677020730) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288702993) (lf 14362116182) (lf 3288702993) (lf 3288702993)) (node (lf 5839167571) (lf 720660604922314774) (lf 5839167571) (lf 5839167571)) (lf 2023651)) (node (node (lf 18143888236565) (lf 8265096191712208519192) (lf 18143888236565) (lf 18143888236565)) (node (lf 434217) (lf 7010393326728413020168) (lf 434217) (lf 434217)) (node (lf 6510288921) (lf 7453376403172240179226) (lf 6510288921) (lf 6510288921)) (lf 3211535))) (node (node (node (lf 1409392645) (lf 3195211) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 139649252048936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 7969930263337716285448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007363) (lf 7969903260431649685546) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695919) (lf 3539325) (lf 1695919) (lf 1695919)) (node (lf 8633913991695816810634) (lf 126456051843126) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112713566560397) (lf 7674755338759085572108) (lf 112713566560397) (lf 112713566560397)) (lf 132507192090855)) (node (node (lf 1253401) (lf 1144031962157006934) (lf 1253401) (lf 1253401)) (node (lf 1080961229026295952) (lf 1144037459110953056) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48933972369477) (lf 891803990382395414) (lf 48933972369477) (lf 48933972369477)) (lf 7986667575)) (node (node (lf 720662262378037388) (lf 10201366552) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1532085) (lf 855758700152012808) (lf 1532085) (lf 1532085)) (node (lf 104576584825607806998102042) (lf 7969759139746015428640) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195163))) (node (node (node (lf 756688309946753158) (lf 3408215) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 26940786663461) (lf 123156845821996) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436399625) (lf 8191020978444014092300) (lf 5436399625) (lf 5436399625)) (node (lf 131407143526567) (lf 7969876249829001691198) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14026940557) (lf 10200743943) (lf 14026940557) (lf 14026940557)) (node (lf 11879686309) (lf 1144016568390025274) (lf 11879686309) (lf 11879686309)) (node (lf 7449862223) (lf 7231817312605183361044) (lf 7449862223) (lf 7449862223)) (lf 9372026984762366017742)) (node (node (lf 5972893705) (lf 1080992562758418538) (lf 5972893705) (lf 5972893705)) (node (lf 6863008549520194945170) (lf 139653681234026) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775721043) (lf 909834881834975254) (lf 52232775721043) (lf 52232775721043)) (lf 14093884496544902529086)) (node (node (lf 6509830173) (lf 810733701544968220) (lf 6509830173) (lf 6509830173)) (node (lf 96114251522628260181950494) (lf 7231844327605877866504) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701855) (lf 7969885240535582031904) (lf 69825498701855) (lf 69825498701855)) (lf 3162407))) (node (node (node (lf 42334217707533) (lf 3514795) (lf 42334217707533) (lf 42334217707533)) (node (lf 335881) (lf 116560312827956) (lf 335881) (lf 335881)) (node (lf 58829979623499) (lf 7453178237092054122508) (lf 58829979623499) (lf 58829979623499)) (node (lf 925797) (lf 7969903274725300846660) (lf 925797) (lf 925797))) (node (node (lf 12013756563) (lf 11543863340) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 128656551526476) (lf 11879702699) (lf 11879702699)) (node (lf 7584096337) (lf 7453250299084138692628) (lf 7584096337) (lf 7584096337)) (lf 132507124760752)) (node (node (lf 50031738740763) (lf 94568200896536) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691307031) (lf 909818392046288934) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061571270) (lf 7453205266386399789082) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3252619)) (node (node (lf 2885984291) (lf 119857237147676) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 7231889363602151653384) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612375) (lf 8191246171619522560036) (lf 140202699612375) (lf 140202699612375)) (lf 3211569)))) (node (node (node (node (lf 1597575) (lf 3277119) (lf 1597575) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 102265856147496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042086981) (lf 7969876220142187741192) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709622460577) (lf 7305703380186586021930) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 385055) (lf 3506547) (lf 385055) (lf 385055)) (node (lf 90068884532267569981440010) (lf 102266795671606) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 7305676342096147333132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 62129856929895)) (node (node (lf 954848893111279762) (lf 12483387450) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 62125695639569) (lf 131955757547606) (lf 62125695639569) (lf 62125695639569)) (node (lf 102157552558725185994768402) (lf 972862187813158934) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1859763)) (node (node (lf 1279039888305635348) (lf 8043744270026546003992) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1531963) (lf 7969624018563054534664) (lf 1531963) (lf 1531963)) (node (lf 123709622493337) (lf 8191264180520473935898) (lf 123709622493337) (lf 123709622493337)) (lf 3326223))) (node (node (node (lf 4630683653) (lf 3457357) (lf 4630683653) (lf 4630683653)) (node (lf 127004935774371) (lf 819749696892747820) (lf 127004935774371) (lf 127004935774371)) (node (lf 127008023109831) (lf 5682263784414951669772) (lf 127008023109831) (lf 127008023109831)) (node (lf 1053968771877191842) (lf 7453340386469849055280) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 2214731789) (lf 3441023) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 139650191573046) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713499443340) (lf 8781623033578455236620) (lf 112713499443340) (lf 112713499443340)) (lf 140203907735783)) (node (node (lf 18143619768329) (lf 1144034161180262490) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187619) (lf 131956428636256) (lf 3557187619) (lf 3557187619)) (node (lf 12544308434414017740820) (lf 909820588183601174) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16577781975)) (node (node (lf 6375612447) (lf 131951596797976) (lf 6375612447) (lf 6375612447)) (node (lf 1482909) (lf 936823494652641288) (lf 1482909) (lf 1482909)) (node (lf 122060489244874) (lf 7231979448788838760480) (lf 122060489244874) (lf 122060489244874)) (lf 3326235))) (node (node (node (lf 1138699) (lf 3391835) (lf 1138699) (lf 1138699)) (node (lf 3288670247) (lf 9371999926323713490988) (lf 3288670247) (lf 3288670247)) (node (lf 5973352517) (lf 738667307118805004) (lf 5973352517) (lf 5973352517)) (node (lf 131407143297191) (lf 7969885257028256448574) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879587985) (lf 810733703893778460) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 9371999934020294885434) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 6272613642368306118676) (lf 16040730831) (lf 16040730831)) (lf 9372026984762097385646)) (node (node (lf 119307817394313) (lf 16107233392) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557072917) (lf 720652914045222924) (lf 3557072917) (lf 3557072917)) (node (lf 52232775720983) (lf 972886377069330454) (lf 52232775720983) (lf 52232775720983)) (lf 140204310388927)) (node (node (lf 87046200935750735069642768) (lf 7527091322972686172188) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 140200551833775) (lf 7969714090555602108424) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364418639) (lf 8781559994178788212768) (lf 69825364418639) (lf 69825364418639)) (lf 3309863))) (node (node (node (lf 81000833945388945089052676) (lf 3457381) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318121808009) (lf 981883681524891700) (lf 97318121808009) (lf 97318121808009)) (node (lf 99740291233317385855918090) (lf 7010483400919983849484) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1925227) (lf 8781623064364780814404) (lf 1925227) (lf 1925227))) (node (node (lf 46732801122323) (lf 12080701492) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 119860995244116) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353743) (lf 7453340371076686266388) (lf 132506252353743) (lf 132506252353743)) (lf 958547)) (node (node (lf 85232590957989897477251082) (lf 810731502521712664) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015642841255) (lf 936845487771353136) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568621101254) (lf 7969732114849716273178) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3482023)) (node (node (lf 11208532131) (lf 123155772080156) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 7010555456314998652936) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621479638) (lf 8191327236412815376420) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3391797)))) (node (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 810742502202319010) (lf 8486466136592473571368) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14228693186) (lf 7674737322161552801800) (lf 14228693186) (lf 14228693186)) (node (lf 1013431976446263456) (lf 7453340383171314171946) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1187979) (lf 3187075) (lf 1187979) (lf 1187979)) (node (lf 129204227498147) (lf 8486457137089800208438) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 7453277316283856453644) (lf 42336231399437) (lf 42336231399437)) (lf 69826572574767)) (node (node (lf 30238247673875) (lf 14228185172) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030849709) (lf 14630551642) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 909815090625380374) (lf 14295916691) (lf 14295916691)) (lf 958549)) (node (node (lf 88521223397525) (lf 8265123213309972791320) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104751532957843482) (lf 5903624711100845686792) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123159866687640) (lf 8781623041275036631066) (lf 123159866687640) (lf 123159866687640)) (lf 3293461))) (node (node (node (lf 581639) (lf 3227987) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 9371783753541599313964) (lf 100617059360931) (lf 100617059360931)) (node (lf 1035945575865442438) (lf 6272559594774731063308) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13134604253569890156580) (lf 7674737344151785357360) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 3288473609) (lf 702645113813434392) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510458404) (lf 116560715481146) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465223) (lf 891794094777614356) (lf 5436465223) (lf 5436465223)) (lf 140203907735727)) (node (node (lf 48929945346057) (lf 128652189450340) (lf 48929945346057) (lf 48929945346057)) (node (lf 12550840499) (lf 15704342628) (lf 12550840499) (lf 12550840499)) (node (lf 117112149942421) (lf 972874282441244694) (lf 117112149942421) (lf 117112149942421)) (lf 1040507)) (node (node (lf 4228112407) (lf 92369446043676) (lf 4228112407) (lf 4228112407)) (node (lf 4228341815) (lf 6272586614173472079880) (lf 4228341815) (lf 4228341815)) (node (lf 999919527894007962) (lf 7969849211738563002400) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522845))) (node (node (node (lf 614411) (lf 3211615) (lf 614411) (lf 614411)) (node (lf 335911) (lf 7822257255745224917044) (lf 335911) (lf 335911)) (node (lf 5973254153) (lf 909804095509020684) (lf 5973254153) (lf 5973254153)) (node (lf 1071983720075411622) (lf 7969903271426765963326) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1204243) (lf 10470088732) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 116561923440716) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 7453205263087864905748) (lf 14966972615) (lf 14966972615)) (lf 7584210993)) (node (node (lf 118757524668552) (lf 6198808653873847435288) (lf 118757524668552) (lf 118757524668552)) (node (lf 12148056213) (lf 855760903269236748) (lf 12148056213) (lf 12148056213)) (node (lf 103367511432038939215151174) (lf 972891874627551254) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140204243271870)) (node (node (lf 123705863905425) (lf 102265050841116) (lf 123705863905425) (lf 123705863905425)) (node (lf 139650796011694) (lf 7010501413119470108680) (lf 139650796011694) (lf 139650796011694)) (node (lf 105785658228184424395685918) (lf 7010528450110397169700) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244331))) (node (node (node (lf 774704907479523466) (lf 3391851) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 96768366002312) (lf 123157382692916) (lf 96768366002312) (lf 96768366002312)) (node (lf 129206509478091) (lf 7674566187574735667212) (lf 129206509478091) (lf 129206509478091)) (node (lf 13355992209000575352874) (lf 7969930299621600002122) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 29139004465157) (lf 1144013269854748683) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040452263) (lf 1144030862041186388) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353681) (lf 7969876226739257507860) (lf 132506252353681) (lf 132506252353681)) (lf 974899)) (node (node (lf 120409073885339) (lf 7822239225953552613400) (lf 120409073885339) (lf 120409073885339)) (node (lf 135252682399922) (lf 972885279906660420) (lf 135252682399922) (lf 135252682399922)) (node (lf 5973401685) (lf 7969759136447480545306) (lf 5973401685) (lf 5973401685)) (lf 3227913)) (node (node (lf 11476983971) (lf 128653330300956) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 7674638242969750470664) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 7453340380972290916390) (lf 1843297) (lf 1843297)) (lf 3522869))))))
set_option maxRecDepth 524288 in
private def p38806 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e8280acdff1c6e30246a282dd017e096409e9013837240461b78f42a01f0f8c7d0c25d17f93dee1b4836b1a6120d66bc8d89178e360c68a82e904b20dd405f813d037e3d0a3ebc81b10691eb644f87ac8f8300447d087d68f1b030c02f8f7b0c0e1f043c6500d81c204c4092500b80c63ff2029c04100a540260748024a00f07dc1104f879f0e0a5a752c0651d4940160688f4c8f271e4c04e4f7b897a3dea7e0c03d1f81400e06d900189a602c27ffc5131d593ff606d8ffb89aa02c27b7cf6f00f13fe612680529fef01747be4ff59e9220927f9c18d03c13fc61fa8fd09fdf00140254f559eaa02727f6c2e31e653fae06d8fe69fd32094417c8a1105d3f9e03282ef0161124e0338492864f0c9c0584f57813a3d5c093449780ce125a7f2c04305e202c27f0c1bb00b63f827f1c3751e853f860728fdf86ea3df27eec297001a05ca7ebcfd7092d3f6e01380789fb31dfc3ef4fd7802e02c23cbc79701393f563a583ce9fa700e409b81269fa319e423c4fcf8f1a02727e6cf3704593f2e09e8f429f873f0c04e4fc9878a28327e3c03904a600ac0254fc5826e02f412c82dd1e8700e47b088630fae08ac00680051e853d8601c87830f523d827aacf5504613f0e3c98817910e205a7e0c0e5037201741cc837502e63ecc7dfcf590f613d1e008809d1e8e1daa7dec8630fc520b640d882c9edf3dbc04e4fbb8f1e02727dcc2f50dd13ede066832a9f6b1dfc3c44fb381ca0492147c399051d3ec628985c30b51223e021888e9f5f0bcc1ee4fad80ba0a3a7d5c8b51013229c4044fa99eb21f127d3c8870fc13e963f188630f153e8e06682d1065520f603080cd05a201fa3bac77510793e8643187709f3f0bc4122488f85e2223a7cec8b510af229c42b4f9b9eb21f7a3cac7950139210e45388429f3308e41be4807847a0df23bcc779100d3e5e27c86ee8ea31c9c2e5875080a301040284f9586760f341ce4f5381963d4a7c9ca4b0ba629227c8c4d701613e3e27185f89f1b03247b64f8b81a207827c4c2911f0f02747a387dc8fb7227c3ed4f858c2215d27c1c1f10c9608ca7c0c89b0fa53dfe3e2877f91361dfa7bec03b013a3d5c0964f7b818e02727bcc8b3100d3dde06c861703d13d7e3ee8f5f06351e1e45087869e633cc418d4ea78e1a1d1c75388929eeb1d44458c7471d4e22c27b4c05d007a07c47b482910fa23dce45087dc9eab3d543e94f71807a3da27b7c78d113e1e127b6c06100fd1dd604e87750f2d3dae3c8809c904f226c4134f6983e208b27b3c1a703c1014609780509ecb0fd42ad842e9ec700ec01380b50edf04f47974769807602fc134813d013a1e343c887690ede1dec3d28f618096000c0924f5f91421fba7aec0671eb7134405847f38fe602727acc89b0f493d5e3d28f5591361e423f9c7931dca04923b9c7730fe53d4e03081a700fd3d4644f87a09e5f012c04e8f2f0ef53cfe44387b28f9f3cfc3e74f4f837204927a6c04100a13d2e44f87ce809f01040274f4991421eba7a3c8a10f1d1f063b487c103ad061e03181869e8b1e9c44387d49e8704940258f418f423cfe44f877a8f3722843cd4f3580ca3cd276dc0671db53cf60f78357006a085279dc7730fad3ce617e838090ff22d4453887e9e6f1f5c04e87730f293cd617c82ae9e6707c41154f31813a1fb4797c89f0f193cb602182fd111f07dc1224055808201523bbc777111d3cae27284b28317018c0c54f2989be17f2793c4df0c313c9637884d70db13c8e35b875e84030804101871a9e4305b40cb47f7914e1fda78fc0d903cd3c7639584290abd3c6e1ee80af0bf53c4e3a3860d1e26229240ec1fb00491de63bc881c9e33182c38f850f10d6211429a4f178e521d4278ac60910863c4e45388689e2314642c98f0f821e1512786c73f0ea1225644a870c9e1713f43774f098f76211644e88449e0f03bc38d4f0590ba21bc4074f039082215645988549e03157c420884d916621323fcc89d0ff13bfe00f80210c6d3bf617c82aa9df70bdc156450b890a12ca280c501014a142a77cc71f0afe143c299441b8042106a77bc1f905960aaa778c4df1de13bd62b580f29de701040698277009d3b061ff8ec09de3159c2fa4eef80ce13641ff84969ddb3bb4617844d18413bb62318451183d3bae18d87cf113e1fb2774c04101a205440284ee790523b9644387a69dc717d439985f89dc302a405680249dbf1d1c43a889d115107ee0fd81fd0e3515c639b8571008a136421d4edd808a136421c4edb89b6125a76cca5907622b62765c04101b23b2a76bc6e90de20bd476ac4e301613b4e076852a9da31c3c38a85729d9f13542fa4ecd81a20104765c15700a13b2605081e69d8f1854762c4d50a113b0e02080d304ee014a760c06709b2123a2bbc5770e2215c275fc5730ae21cdc75e4eb180ce0fe47584ebd89a63aee02283f708753ae602080d500a53ade30a84d50bf13ad602084d308753ace02080d500a13ac625584d1091d3abe26984389d5b1d0c2378eab8b4e3aa63a388551d4f22cc4514ea585f60aba751c1ff05553a8615f8e9f8e8e1fa444888aa9d3b1c643888e9b847a0e0274cc74308de16b274bc6571d1d3a5645988b09d27147428f80249d231d1419d83bf07353a3e0ff82f704953a363a185c30a26169a745c311057d3a2627584ef15d1) (ReplayFast.packedGroup 6 0xadc04ec0351fa500de3f88ceb01960b6c7c68f3301020ad4698809d018e382c2588e01006e1e947e9c1ef06ae0a4410a87cb0fbd3f46458874c9f9f03440a8804e9f9b064c1c14fc5914a3e5643686089f0703642814f759f023f727b7c1371e9d3da66f2807f835601fa7b2c1a71e650e0e07187ae86f70dec38983828ba3070c2e8405980b23dba7b1c03d1f993d5601e8f549e2f1cfc7ba48b380b23d8a2b8c5710ae51ebe17287ae851f017414748af80be3f42456c05f1fe122ae1748fe0915300fc7c148a7898e3d92451c1b3201922860229002913f06cc7e9489d83663f1244dc0591fb522561718f6891231d147ca488b8e7e3c5a025c039009519fe3a0867e8d031d04340467d8e8219f233dc7410cf516be3a185ae8b571d0c2d545a78e86169a31fc71d0c7d05ce02d8172845700f4115407980b201e214ac05d05290a4602e829082eb016c0ba417980b605e203ac05900e911d602f8474885f00fc217417780b605da117c03d045d08ce01e8232845b00f41164231807a08c2096c03b0259049e01d8126825300ec094412b807604aa092c03b024911ce02f847288ef017c23b407780b201da444c4ed09450d6639083588a731c7c29c45378e3e14da29ac71f0a690a5e02e829688f3017c23c474d8e7e1d321cdc745073516b63a185ac8b531d0c2d443a18e8a0e821cfc745073d0e763a2839c8a671c7c299474f8e7e1d3a3a9c73f0ea50a4e02e8292910f227444a4851913a214243ac89d10e9220e45388a28a2f226c28b476d91361db23e5c89b0f951e7644d879c90df227c7e74767913e1d9a411c89f1105208641188209023208c40847ff90461ffa3f5c8230fd51efe41187be90db21bc436485d90de2172429c86f10a521264378848907321bc41c47bd90de1ef2440c891110120de448883690ef224443b477191661dc243ec8b310f9206e40d888a90cb206c432486390c62222402c86310091f3643187cc90c3221c4304803910e200a3e3c8870f8d1dae450876a8f9322843e44747915e1d1a452c8ad0e8d228e45287469133228c3a3489791561d1a449c8a90e8d1c3644c870c907f225c386477191261c3228bc83f0a2d00463b880108edb1db4008476b8ed600423b3c76700213f7601e8fec9e9f039401d8f4e9f6706c47ee4f9f80863e7a7d8c7431f611d4639f87509df7019477d4efd80ca3bf2778c6131de13bde0328ef69d5f01147574ec781b23b1a247c067091d021e0308086810701840414e9780863a5a122c043048912460338490892b019c24a424b8086092a123c043048d092602182488567019415942ab80ca0aaa156c06505590abe03282ae9d47019475142b180ca0ac221dc045087502060308080810b0184042418580c606120c1c063030506260318188887b011421e443f808a10fa21cc04508713b761ff8edc9d1f010c74747f1834e054479947dd819201047fc85d51af2406c0648df9013a1e4615a878f83563db204ec0c900c203940dc803b1bf60b6c02e878f031a076c3ee8291052600141cb8fb307b2226c05783010f221fc4708809d0636130c36d85091c151f7602087dd11421fbc80a831a8f1f032403082db00ba3db4040878f052207bc3d2c2d51bb91e3e0ab8e0d025e010401d87df0fba226c45087a50f1e1fbc093809d063615342ab855909761b6c7078e051d8e10e41fb84b2a03703247a650158dbe1b8c7088e0b201f0c047c84fb3826a03940dc803b0f3a1e9408183871f653fce5d2819317253f7602d80e3031e05ca7e1c63300491fa644887e89e67032c0f0407f8196018416a807e8fc71f8c0c8818f18911f8e63e819319bd1f4e14887e310c61e2c7f980748f5f01740dd8399203605ca3d3c05d0f8e1f0c44388a10fc21ebc7ee45d58baa403c6ff8e371b12387c6a287a707d236ea3d3c1f101ca06e402d82dd007a1e9c65182b905221f7c44d87d306de3f0a3d3c1f105ba00f41b782571e661f5444387d30f4e226c09287df026a0a4467b82b51ea5403e1f18d831bf6386469e805b03760e6407282e903e20a5c3ef87e31136218c3d287b51d9e05cc09781c9031a3e2c6d94fef9dd233aa7e1c2571e653b3e0dd803d06ea3eca41ac6151d9d17562ea90151b111ece00980210875175641a900f1bf637e45f48d791a623dec2ea47a180ba018414982b500fd175607281bb017e00e41cc805d05be1ecc0bc8173031a174470787a1026e36a406585d48f4306ec05f80390732017416f8fb30f421e9c44f88870ef63f0c3f0830905253f0e01c805d1ec2218c3f18fef052d1756097813f204238322e8c5d11efa04b42ea87a910320f3a2e8c5d30ba23f0c1e747b3807201743d887b31136221c3d287e11f660a4c09b8133056a36a47a98ceaa01f20d47bd900ea03b185c284500f85d200f48078bc71b0635f468a80bf04b201740f881bf1f8a3ccc7a18d6f0fa604cc44d8cd30fbe3d4c15a8290a01f0ba401e805b203a0e640f882970fbe226c3e9900f1e65407680e8e18a043184c0f1501f8c260792220c0450881407617481bb1a6e2fcc7e5c2591f95406e7d08296a03317e42fd90178a4216f27d3c6b10ec53e867d387b2993f03642824835906a40547bd8c9f07c637ea40cc8631031327e0dd82e91f420f8c5fe8d3d193e04f405a8f429f9702fc7e54fa184ae)) (q (ReplayFast.packedGroup 6 0x37ec6c190271a790dce01a825786ae040a01bc373006e095c5f9813d1a6d406e22a8e2a8bab3f8420f4257a09636b409c8d36806f0dcc01b83e91b5907ce831839a806f00dc1b982571afa0b742ea81f3016602e405f8c9917e6018469b80410fa619143248e31206e38aa0f9c03706e6095c6be82dd03e62fcc8098d369ecb138c82b4ed587ee10e23f8c3011da907ce1b98d7d0fe207ca3d2c35700ea040c3cec79d0f1107ce1b987a5193200dc6be85d5077a40140a88d3703e633ba3e9c36f1e9e191e7a2823083e700bc0c980e304ae2dcc5ba82dd06de3d3c3d187a90f363d2479d8103020a05d40b9822b04620d54288839b03e6191c82c47a58baa00dc1b982571afa0b743d287d30fe306e469b47d38fe233bc071806101a2016c01e8f650462406c7b58f590fa5406e02084bb01620c043228e309ecb1f5477287d3824a34da3d2c36f1a6d0dce01b81f105ba0dcc15c82910fbe3e043e982571fba15461b78d1486e700dc3e98c6f04ae154409787a506e6052c80d8bc68f4b04bc0658f6519a605147a68bc68aa30fa43e98c6f1ade00dc12b87a5178e154483947a58fe2334c12b87a520e701fc6ba4f7f9efe075a838c4df087141be74184cf1d01415e3ad9056a0db3d64835c36f1e9d0e2615d8388a0d30cd41cd5067894201da01bcd79006e37e2832c4d30a05418e7bc8898a0c30fdc2b38438a0bf008c20e437386e635ba82ec1fb04413ea6301855703ae3ea40934eeb85ba191436f8eeb0459416e2ad812ca0b32044386505786021b5a3e9c3e90fa530b62608c2d0eb630aa6ebc36307b12f8e6eb83d88fa700dc12b8372885b0fdc2204373806e07c416d842d017e2f8c1b98c7d0572009c14887df0efe4154025437397c610b401b87d301b20dca657d0510ef6415a1b9c0bf03e20b6c1b98caf20b20ae41488f5f1f7a1e2c275889a86e702fc0f882db06e5415e0258027207941460f890508fa72f8c21680bf006e07c416d87d3025e0dce81e82b9004e0dca3e9c1f10fa6415c82cc13d18bd415e0f887d32079414e2a0841e8fa702fc16d805d0572009c3e94be3885a2f8c8299055827a347a829cbe3205e00da828cf4b0fb6413e1159003052d41262a6864108813e863ad85fc9ecf05cc7d0829697c710b401b80cb17c604bc7b38145209141360fd8224a093412403f8ce497c701fc5f14d05896234125f1c5510fdf409c6954551817e0b6c15b8550885b00dc0f882db085a2f8c82687ef18f941360f882db20961fbc5c9504b825e4012657c1f105b632bc3f7c2b90fdd2f8e216812f17c6406c5e9504983e20b6c15b87ee9eeb3dd43ef504787b60f643998dd786021d725f1c42d025e375c7b28be29baf032c02847ef85221f7c7c0838d045510b601b842d017240f421680c7011e02cc01b82db0baa01843f78bd31ba6010482388951ee20c4c3ec881b0d4e403c6eb5047808219243228dcb1bae134c822c30101611fbe01b87ef2061410e3548c2c8fdf3ba401b807f0fdd41068138d5aa0771ccc3ae47efa04e34ac3d28cc0885b00dc3f7902f03e200f416d805d20762e4c15c8895052219043ef8fbd1eb22ed40dc80e5024e1e542a6842d0976307422083ed07ee00440198c12a07f20843a3503b9dd240f415c903aa07b409c62f503b83e20b6c1488fbd0f16409c6608c5f207300bc0c98074a06f0c0481ac4e1016140ce01780748fdf00dc3f7902f0196069c0f081512063409c5da47ef806e1fbc8174f5f85b63d7c148502fa04e347a3f7c7ef17c72e943d2807f17c51fbe3f7902d856a06ac7c64d539d6a354a815cedf0c7d40a6660902786de40967ee8f451e9d1fbe01b81f105b622541488f730fde19ac18d502390a620fa80ac0e503621e243c28f590f5a0494806c17320070d8c7ecc39707b13d8642a85c50b4d22ce1fb841c8aa307bc015837385223f640254037806e0dca1c4c03103de01d47d2829086e70fa46d44367856a06347c640378baa00dc64882b901720d9c7b0824d01a23f3c675819301c600bc03a87890f3a3d640278d31025e3d3c1c4810286cf324405c82b906ce33ac0c9802f00ea1e243bf837317d205140254373992233ac01780b9032601d43c48f590f3a038c802812f1fe2040a1b3cc9101720ae45b88b6f05b63ba45f48027116604bc0a9804b1a6238343bd81b901ca20d47a887db06ce0dcc09382910aa207d475348b381720ae416d9003014603647058d31004e06e409e88b3106a130426183631c1e38443ad83dea007009c0f0818d00ea1e243bf804b027a34c27fccf4100953fc61c38fed9e9e34c201bc26b006d3d861348be8806f3d8401b4fe187fa0fec38d4fdb825e0d8c0208d31007606e47a78ee50f2612ec05883d70602384426784c31c1e382c30a90189ec30d8c7b08ceb0f4a3f6a7b0c2db1ea61fc47b282b517d204bc05f8d3103723d847a78fbd1dca0a443c08005009520d60258f411e9d00de01b8be904d200dc5f488351fb701fc6ee4835817e0b6c01582b703de1e941488ceb0fbe3d943bf812f00951f7639985e90eb900de13585d50fe233ac07180410196018416d8037031a34c40dc81350fba023c0638e0b1d96383480a8fdb024e15342ab85591c1e381441a8eaf0a4e16f27edc7a30f523d244318173072e0f641ed83010e921aa470847a585b6) (q (ReplayFast.packedGroup 6 0x9c01c805b1a621dec3be878110de1e1c3e384bb00ee075c24c85ff09ce140c7054d319c020bcc05a80270096093419582b500ea40546984ceb806e37e410b8257192237fc6758be903523fba675c0d71af22fa470082f3016a009c67580e31bba025c1738e111fe2383e025824d065e1b9c702c4671c1537766bc8be901ae380417980b5004e37743bd877d10461e1c03a82b5065a1b6c2338e0b0dce38447028099037a1aa470787490c2a135480c4e058f5a33ac0718be90072016c4378175099e13342d18e0f1c0a1854778815f03d13f6e312863e9bbb380405a83891bba0bcc0138fda9fe31dec3be87ad0f0e05cc14280749fdf035c0f384671c16185c2348e0c9fb7035c025824d1f51380617980b5004e00e402d818d0322064c6d48ceb01ae079c0f081531c1a34c40dc80e51c021dec3bf8f511e9e049c1b1855707be383c3ad86151c22382c2618f6f85ce3daa700c26f009537fe10b8be904ae324405a80271bf235e401b8dff05ca0e640dd8f6f0f9634f43d38785049a01d403b82b50932119c7058e0101b636a40eb85ff065602bc2814e01842e2fa46fc8dff05ca095c64880b51ede0e246ee80271af21f2c69e824d0f0a01d415a8fdb19d606a401b80d71af237e412b8c91042e2fa40138dff1ede0b9405a83891bba34f412687cb0f0a01d415a8fdb19d638041954fdb8f961e640718fcd020607ac1a8821e9edf35e46fc821717d2095c64880b5004e00dc0c68191032636a467580d71ede012c12682651bba38047d4c2cf0655380606b8dff03760e64172803905ea384470081e103ce054c7068f7b08ca0f3c705874b0c2a383a700cdff03760e64172805b1026205c7a48f730f260a5c700800d0b4605e27b7c1911b52035c0c68dff03760e6417280b50072016c3bd87ad0fb621bc14b8293001a0ad40bc85a31c020cb42338e0b0dce38442678e0f1dc718540f34e0189760bd470884c3099e382c70786150f433adc771875e84af085c5f4803704ae09343d082f304ca3e8c6ee47a18f4236a41f28dfe8f4306ac10b8be904ae00dc41e82651bb9095e01b821717d235e46fc82571b5202f43d08d3d1bfe0bcc700802b0052377467581ad1079380605e81b100961dec7a887ad1a6203948068f6e9a7b1f2c3bd804b000600143d747cb87320b943d687db1bf6003414b47a1819a06341b3c2d31ed9095e01b80cd00c2085c5f48df91af234f41b38dff05e601fc6ee802b04ae02340608e0b114238143d081a719d63f4c15a827d06551e860f386170f95095e025877d0f361e840d38ceb01c6095a1b3c0cd17d20d9c0d38ceb01c600a43d78dfb03de1ec46ee877f05a2012c04180c11c1612c42308e009bf70e640dd81729a7b00dc0668061042e2fa46fc8d79031a20f46ee83671bfe0bcc0f387a10182382c45086171c0a1f2e2298e0c8f43078401581ef00961f2c67581531c1a1e8469847cb8efa1f241ab829504291e8607281b9009620d43bd83631ea21f6c1ef83d9024e0e5c2ab82971c1e0b9c3ad8e1086cf2fa441e8ddd019a0b9469e802b1fa60a5615a8f6c842f00dc10b82671bf5085e6bc8df906ce36a410b8c91006e37ec05b819103de00c415d80750f123d643e58ff10429085e01b8d791bf20d9c6d483e51bfe06c40208061137636cc6ee81ef0f42023404780c51c16375c7078295042e05546988e0d01ca155c09387a31ee60a4415a879f835a3e3210bcdb31bba07bc0698d7919d6038c01a835706e63f4c3cf82b50f9a020c10b84b10c7a380214ac18d031e3e3467582b502aa34c414a8e0c9baf0bcc7fe47a19b66377403081b101a601047ed87a105ce38446eb8ceb02aa34c470680e51f523fba6ebc1ef01c600d41ab83730f321e7c3d687cd1f660a1410a4db385e636ca3d0cfdb00c20bcc069804103de34c46eb87a09fb7018417981b101a6010402d818d031e3e3441e8ceb056a37740aa81ef1a6238347ed809b05ce384414a8fef8fe2383a14ac0e50362155c30181270f461eac7b98865052a05b42ed4fdb80760a447b98fbb1baf12ec0584d838dae1b543d2c62d0d211e860d8805b007603943c98f671dca0e5c6eb8f4e86cf00dc6fc8d7906ce1e846488d8302a234c467587a5011a37ec70cc02f1c311e960c980e505e6034c0208fdb05ce38443d28ddd04ee0cbc51588eb1fdb1acc05847a5805e0aec3d24fdb871237ee7618ddc9b070bcc0698ef303c237740c68d8301763acc7054d83857600c40f780750f121e147ac87db052a0e5c1ec83631fd91e8617980d31376054467587a1011a360c6ee8db384ee3e8a6c1c035141b40b47e947a182ae3834020806101621e841738e1109ae1384705844b1c091e866bc8d3101ca06e401d804100c202c425d805b0f263f6c3ca8f3f07b23ef41cb8db30f4126ee0698f4c86cf37e46bc80371bfe0e641b38c911b06377413b8fcf19d60dec7bd8193141a0ecc4dd4d8383de3f347f743679af237fc0dd8df9073200dc6c181511a623dec67580e5024a0d9c3d18ddd1e9220f46d9c18d02e5360e6fc8d791bfe00dc7798ddd06ce34f66758bfd85a63d4a1b3c1ef05ca038c01a87af06ce3f4a01bc0371b0636cc5fe813d1a7936ce8258db3027234f26c1c0371bf6097c6c147c383ae01dc3c387c2a06f09340294e1985763f4a6c1c0371c32) (ReplayFast.packedGroup 6 0x63c6dd436798122ed41ba902485a33fbc5d241ad8d7a1d7204ec09d006e085c1688d7d04ba2d946cb8cef035a0d9a5b2cc99004e2d921b3c0cd06cd365e6be825d00522d96025877b1ea23dea3e7c1ed1f8e1f3c11542d1813a085c01b8bf305a22d941798bf301a635f46cb8c991c0a0cac7158e309ef741ac69b4e31877226fa715c193032233bc7e78dac9c0b34dc13b8de5006207b402d803d01ca0dbc83587a30f521dac79d83ed045608bc17586410c9238c47158e0189c210ea6cbcd971af937c61698f8c9b2f2fcc6d98de503da018417980d3008234dc1b7906b0f523cec115822f05d6192471890351c550b4601b809d17e6085c1688b6584a22d9a168c09d1c3e00dc5f980d31afa085c1688b651bca09dc7d442d1813a387c10b803706d235f417a82d11bca284613b837b0d1e28425b3cec31bc92d961b482d185d207b411587d51dca3b3c69b40e781c60dca04ec217006e027407382d11b2e31bc12e802716ce2d941de82e303e2012c3bd8f4b0fb63f7414b833b1b33418c1ce4d9784ba0b446cb877b1f8e012c6ba8029107a06b46694d9785e60b8c8284d0589be1102657c07f1be10b4612e82d105e60b8c65742d184ba0b8c168877b03e21f6c14b83971e963f741b18cfd85e60f62168c25d1f8e012c0168029019a1fbc41e82d1010606b467e84671a0934c603f87ee81cf027407382171b2e362412e8c6f004e012c3bd8f4b1a61365e6c487e11b120b8c0f8825d06d23f743e88f3b1ee61e0c148804b056a00a47a98cd29a7b1ccc2f4876081cf027410b825d01cd1f2e62f8fcd1981039e04e8217006e0b8c0f887cb1a8a0e6469e8297031a1f7c3bf8fc7009634ac01380e68f970b8c80940e7907a317a04ec217006e039c04e8bc70f963452616c6c70eb91f2e3e582511d8635d23e5c0d305c607c43e580990382365c61682f30fa21f647b9881b052e0a441cb82b507ba0cb43a4875b0db61aa46cc47cb81a6010417982e303e20dbc7ee87d11ee60a4415a832b04ee35d43e582bb00c231ba616c36f1fb9027604e80d3019a035c06d8b9317a6309c0c88bb503620bcc17181f100ba00f40728f67072e0f641ee83631e9e3b943c984c31859027604e878b87122ed20d4c1a903c10e2612f9026813b02743c582e31c020e2412f8ec30fdd38060c88e011a3d1e2e17982e303e238141268fcf06560ad414887df1f7a3d643c590391ec341ac6604e0585e60b8c82887850f4e0e242158d2b04ee3f3c1958cc1056a40ca3d3c18d032607840a89028813b02743d348a38d621a3a3d3c7a7207a09447618c8a8f4f1e9c4518e051b662fa2702c06100820bcc7024e0b84a2368a702c2e300ba00f405884bb20da3daa5f4c2511a55228e03087a700820bcc3e5c0b10976139a3d3c1b10372347a3bec3b307b9139e17181f100ba00f47b587951f023ef4827409d85e60b8c04e818d0856317c0d3807f198234ac071825106e641443cc442b85e60b8c0f881b901ca3d9c1cb83d906c640942738f4e813b0bcc17181e102a210ac62f8cc1107a3e3469582b504a20272215c2e303e200f40dc842b207a41ac273c24d0f460cac7b982b5052110ae020805d00c23e3405882b509763e22073c21705c607c402e803d006e039c06980cd01ae036c5e38c0917a62e4c3be8c27073206443d38f67052e1f2c0eb80031ee61e147dd84e700ed039e10b803701ce36245e3842b0fc30f946b7420d85c607c401e88a3006a03843d187a90f363dcc79d8103052208347ee442b8fc210ac5aacb551a29200e3ea880307292d561b481a719a606fc07081250f523cec5a9c25f1fb91f860bb842b98de345417181f106ea06fc2158cd31f9e093413b8fdd1aea1f4415d8f73052110ae17181f100ba00f401780e1024a1e8c3d48ee50ed63cec3c983ed046612ec21586410876363a0bbc2e303e220f47c68d75056a094414883691ee9039e10b82e303e2017401e803717d238143be8ef11c162d4c5aa8c0917a60e643d787a7052e039c0eb87e11ee63cfc7dd88991ec205da705c2e30712382c7618dec9de30b8c0f881911b760e6414b87df1eb23b3c68f4e059fe2381477882e303e20e647e68fc1052e1f7c7c08f7a9fe30b8c0f8819319223fbe7f78cf71f9e09348138d449fdf0b8c0f88399052e1f7c7ac8f811d9e3dee6608fcf049a33ae7bd8fdc97d3085c6758be91c0a085c7d1ce0b1de338046a24e1185ea3e8a705cfc11c15383e1f28cde9c170f9468f4be999d6085c5f48e0598123f045da4be999d6085c5f48ca31f82317a5f4c1ab17d1380681b90269bff3d645b84ddd83e21ebc7e080e3198136a660483e517a535e60f882e305221f7c7c0824d1a630da47ee4ceb831a085c17181f117d232466048399052e1f7c7ac8ecf17692fa610b82e303e200dc5b782e303e220f47c682b505221f7c7ac8f8116e23b3c7bd8d2b04a23f725b8d06b1a892dbe6518399052e1f7c7ac8ecf18bd1df60dd81b11b75095e0c68f6c842f00dc6bc8df9042e2fa412b8c911bfe0bcc7008ceb1b5234c46ee82e71c2206c405a802716e22dbc707877b0efa1e043d687870f8e01d40eb82b5050a0cb40b9817711321b9c07388551c1618142d34d31806e085c5f48d311bbb036c7024d319bf200dc6bc821717d2095c6488dff1c0202d46758da90362)))) (q (q (ReplayFast.packedGroup 6 0x77430e4b6f8d7e1af405881dd16cf13fc30e4b658d7e02c20eec1dd01612d5618882c096a704040cd483b90761fac1614a119102225a506cf790f710a86150868c910b073c0cc482b89aa13fc058480389ba1b4a3f7c5110b591f8617c83ab07c11f2e01e882b104e3cec7b5800904591ebe03080cb01611eb6249849707f212e23cdc7ad03721e6a3d6c7ad1a2607046c647ad837e06ec0e18d188f4f0364771479b837a06ec6a5462b8c562fdc1768c028f2303647fd478b8076156c4538ee70259194e316868a8c570b8416f8c0e8aa30bd4373851589ae1b4a215c5ed084f14842db43838c5a1b521b9c7330ebd0dc61b5812485a303bc19f818284bf14842f085b684af03a40cf81828353060c0c380f10b6d022615b81ef1ebd014617181f107320dd47024037806e01440d48088843f18d47e141a98296415204ec64d0ca61c6a01bc0370112014404e80d7025e06a20a3c6370e3504ce10f8133028e357210fccc1027e341a04ec13d028a3302028c08900a202745e981391769085e179832c83d71cd43ae4051806e035c044812f035201420d5c5e90c3101460448051174a04d45da4051806e0144044417781ae0782028c0d700a1040e20184010e35039e02e82e507323e1a04ec037011204bc4dd4089806e085c04e808d02ee02245f980bd018202d46d68e2d19322ff47b4806101ce0bcc450901a81cf094c0f68cef1c3e0d5c1b48803045502260bb809d0112022c0468217006e040c6d680e7016e0e0c64c40e79b5a35f45b98b75007a33bc76180e3031e37940f6803501ce1e643d68f4b0ece3ecc0ba851504a207b4115822d0c560cec1b4837120b20e6a081cee9042e02740bb81ab1932097c6be808b011a00dc677819302060bcc5b380e303da039c3cc87ad1e9605cc801822a820705dc6be81ab193233bc0c9802f013a023410b80371a6e387c07183751d9e1e8c3d4879b1e76040c115835103d607b46f28277059e087a0d5cee9006e085c04e817704ae35f40468cef06e636cc6f2803506ae06ac0f68f8d1a6e0ad4168906a84af094412b8de486e7387c1b48cef06e606342138de503da039c1158f4b0f31109e13b8e1114210dce41e8f8d1a6e379415a8ecf03da00d41ab82d1842a1f343d44257835620f20bbc09d011a02cc10b803702ee02f406080b504ae35bc6c98c6f04ba018416882f3114211546c742d19b1207c41b48fdd0fa23dcc3c88290852b0dd40708fdd1e8a049212bc09d02ee02d410b825704c240f212bc09d02ee02f410b803704ae09745fe902e84af02740bb8217006e095c12e80bd205e0bcc060808d016641443cc902900520a5469882f3011a41440718799008e0b440c6837285a302cc0f081e70c2e057a14accaf01ce3f4c0c6829484af02740bb80c1017a085c0f880890116023401e803704ae36ec66f8dd30732038c01482971ece1f7c0c68f810eda20f41f68da304a63dc42138641041a372a12bc177042e097404e8177011a085c01b825700521f2c04680b3035620f47b68d971bd9095e0f88e2b19ed0836269843a82ef02740458217006e095c5e3817718de02dc6b7825f041a3ba4669420d8aa20b420bbc38302ee36240468cd30f1610ac6b781771b1236cc6ba8cd3006a02347e982b51f1a063468a836f04191e2e6d98d75006a094450641778f1605dc63780b71ade05447e78ef31aea0aec6bc478b8116334c1b4825f05a33f743ea8ee51a2a038409241778fc22d540bb4257813a085c01b825704be0b443c5903104be1e9c059815103511e7e28c85428f170b441c1878a885702cc81b438385a61e7a168c2f303e2022c04682d108562e947f98b9301c602ec7b38c27072e0f641ee83630e920e0c7c08b52885710ac12f87a7a07a02dc817442b85e607c404680b30f4e093419582b505221f7c7ac8f610f5e02ec0c9842b1d72356a3d7d06b18bd1e9e04680b3207a1e9c2158cc11c323b0c69542d185a21e2a1c1c08f011a02cc3ef888505220ad419686db0dce410a168c0b3206e0b440f88089011a00f481780c520823b0c3f78383204e330407380e3006a1e647a587671ee20fb432086491aa50e0e8138d1e85a306ac6f8425785a2095c10b809d1b5202cc7d142d185a2085c04e808d07050e261c78970870703d41c1425785a203d410b809d011a0e0c7788257039a31f212bc037042e027416881f1011a02cc12b82b505221f7c7ac8b7103e20a443ef8f8101ea0e0c778818d16de33aa1c1cfef16c90b4610b81f1013a022404680b3006e0b441c1838917d21ebc67b8dbb01c6031472e8ec31bda09440f8803d006a3f4c1b982b50f32020c7a5876709623dc41f68e4b0c823ad41f78e528f5f07c43d780e31c1d2fa65f480e30f5e328c05b8dba97d3337c05b8c488713085c0f88037013a0234168838317d20e223e5c1f11c550e263e583891a892fa60f88ddd1bfe1f7c8168290870730241c18ba48f9707c47e087ca85a306341688be90fc620f4648818f1c1532461288ce497d30b440c68ff116df07c45b28b6f03e220f47c682b505221f7c7ac8b711d9e2fa25b2c1f119210d9e7cd829685a306341b38ff105a220f481e436783e238ac5b242d1831a3fc41b382d09c570e641b48e059eea0a5a1b3c7ef06ce40f401a8f8d1b2f0ad47e94d1f9a3e063c6604b6599ee) (ReplayFast.packedGroup 6 0x1f3e1718f7084a7094c3e74ff38e763fca862c2831d21309e12790b6972b309c24f8b949b8f1cd48624dc39b86113c6e350eb88ce11a473d50e9888e3052873c7150e1e15d2872c1cf11bd198e41787d08cbf198c387865e9adb30e463dc1b318691e760ca879c98db31b46b6819318f531b60ca818f18d9438e38586ff0abd4386242868a91af1cc446b50df8c961aaa7e3c1b91f8d437647688f70426250a3cec0770f3a041286dc50f1e39047e090811f1e8d43662878532a1a702b402285fb21a617e286bc0450a3215d286ac045008230c45dd855918450e0e33083830cc5434e2908574975b05045d650d182722e6a5cfcbad026a2e7a867c117076e046265dc14b028a04f465d50cd84663d1409650cb86f60e041a283dca19301140218d5906de38227cacf0d1f2a22ea863c8211179235e02280430d6e198a45fc8d7117d431602183d321870d141c250c19e2a14ca85fc223217b0ed411050238e56408c78e50bb8d0e1a2432d50b99e8204aa85bc2dd1ec5404609e9010a16b1c5438c8208a1670acc1d882aca16307b4175822ca15f3b8421d50ad8c5a1a4a855c0a501461d6c36c50a987f2123a853c0e3032605d2852c7350ebd16ce2d9818aa1470ecc7b64fd58b4a05e20e1c1c305da3f523f2c1b901ca04b2215c523062f101c38d431385c608ca186c1bf02590c2e23e842a8523017c33c81f105223d8c11688950fb20c4c40d86a685230c2c14887e51ee6206c7dd83170d4d0c2e186830b20db41b4353507f87260e4450549e78b2241fa4c8c897110219ea478c80f10ba16a242dc88110b5236603e88c98f5a12d2461c8c31192258c07e89e6919303e40808990918725dc4e780fb14d922fe45f88c90202230a46bc8f111ae03f446c48f181f603e447850a18086091c00d80b0a11701cc845509f8d6e4276398875ca137146484cc73b0e35425e29085b71b1e15e284ac67b10fe1d32298c7070a6218fa849c83910f1424603984a9912e20dc254456f8e7615ba085c0251d261514085810903c1423e2e385a6a11b18a433d508b833a3c2429b50898b2e35d23d2c06700ca1e92843c0b5004e0162791c7311e45421638f833b079a07ca841c6250e3a3a9a630c06700c616ea62ed08318c2126c62e5083893a127c6a850819cba182a83fc5190bd241f63998572a0f73a543a74ccb80ce018400e8cca907f20fc83cc8490a6541de20e8548a0eb1a543a74ccb883e12da629cccb18ee0e6462947fb90ee1fea839c5911a2541b6431879497a72f4c3a34c5380c2018c6298c769bcf0aec15b8c9a990b321415c8de6a0b3019c03084f90969415e03380630bca16ea665c0651996415c0c8819319ad415e665806100ca30fc0c78c72a0ab11bc2d34df98a2214d2632c06700c6319269bc28908de387c69b83751bf1343e313828908de1a0265cc7ff1095319628d85bc98a731941ba8cb91a1e065462950518a32164c2a2504f8f023326013804a98cb01840318d6519920654632504b91022032665c06100ca018c6338d67032a332a486c3bf078a2432821ca110cf94106458874e8eef225c3bb86e4a07b165480d503980ce018c29085ef0b7d40560338065114507ce3a281f298ef01840318c6b98ee31aa6b5ccf90326329263bd01519b6064c63b4c6b98d635aa81bc509096940ce2e385a8a063019c0319016a05f242c1c388faa05b019c03084b4a05314446575027994614ca812c7431105406e2f4861a999b1ac43774c6b999a06546355015831e0644621501383263202487c5c7121d403617b81ff048d400e17881f704e2091a7f9c5190a8615cc2ba84df1d753fc639f86a1110622d47d141f3851207ca102c205040e1c6a7f7c85710d2182a7f4c05d05b61e526c4cd89077202027e9c4c507ea10bc7f484789f9f184c2fd450781b6141a7e6c4c907ea192c2174fc781ca38aa7e1cdb70322361a7e0cda9092d3ed617481c31ed53ece09f812a8c0318042ef4fa98756060a7d1c7250e9d3e7606b80b09f37138421f4f8985de0b1c7c3c1f905553dee0108e0f1d26045a7bac5230ada100c38d4f698a422fa27b3c6270c7d3d8624e849b18893d7e626813f18693d5e7ce85a89de301142bb4ee789c21d72771c0d90196312a697c6451a5d19362b384030eba193421d4ecf8cae092a03acfb500e9397643688a49ca7019417c80b09c631a347774e2d81c2039461b4e2b80763d5a70cc1ef05763eb2708c5e907b5383e31787390e35382e2b38e0589be10fa6c7c4d91b1d37fe1d582f907b137c61d58efc9bdb0a2434c8e249bcb141430e4ddd8a1e15f429a4dad8a1e36b26e9c5cb1b971d446ddc60b1b6721b445d4dad8afa1d4429a8845116d36a629085b89b4703a40c14d978d321d3a6c9c51b0a85363e1ff843a9b13033c0414d798b8e182a6bac51b0a89354e242825e8b5f174c2d74d458a361522698c3c5073d19fe44c887d0cfd34ae39d85789a3f0cf466f4d198a32151a68ac89711021a02689c5190a8933de19e836099df21f43f34ceb890a16f2672c4f90c41337e39d837e99a717042dc4cc18af61862657c535194721244524c91908a202a63ec4850b6d31be3de88a4980721a43044bfd8816150a5f9c73b0b2615ca5f4c17f0b712f4e3df819a978f0be41ee4b7589ca18225b9c51b0b6d0c9e18f832696e3)) (q (ReplayFast.packedGroup 6 0x296c9258a529463225c440924a8c0f28c41d892530e3e1d04452884910721d1c3df810108d64954039925117a612940ce816509ca07142dc861d0a1a14d43038b2ca4ab1c7c3a0889711021d1c3ff920708d62bcc9258aeb042647a41ac869506661ba42688491080e2bb454e87390cb5494e2358a4114a2494638f924f882e491a926c4d1247d492e31486a10cf5491e3a088a523d220e434a924694630ec4518524980e6129a518c74108d628c43a0871f114a47a441c869514d2105c923d2270945299606d832a94631c7c2358a65146249160399243914a20e4920c40f094d48fe26e86e8a2fb0c148be523d90ea442291dc4e50de148e626e80b0a46f1ce4861523580e6229441c84a6a46747fc53747fb8ff60d62918c87910f61ffc424922ba4560d62917d1fb13a548b61c38aa6a4571c2c29b5229819e0202913c4e50dd1489639c8578a447101c31b5221870e2a7290fc38f143548760b28da8a31313448c4521b8a5206042dc521989a2124290bc7fd0ffe21243a387030a6d48561e992138e6a1d8278cc5cb1e3148466518538a41f0404657520d8e6e196a905c3451c1d48262e59080a40f0ffc26c8490a40b398472b84431c9d480e541916d1515480626e86d8a3ff0e1c55051fd871e28928fdc38713b547e61c38aa4a3ef282c1c58a5ca3eb1a548f451f38e4a2cf28f8c7271e2d47be1c789bea3db274c53c81cf0b8e42028f5c3010ddd47a63a086271321479e399871aa367028c05291b2934f073c0e489a6a3cb170c84051e390ea3d9a8f0c7270ba63c5a8efc49709a212e28eec1cb1cb945660338025022a45628edc391135d476608480f2a3af1bf4786500980ce150c2a283f9201147560748114a3a71c7454151d184ae186a8e7d18711ed3c1639088f687433c141d04c0390ae300a8e6c38f1459472e1c889b8a37f005c8df51c9872226ca8e3c5230049471629c853306ae14c28e1c729078e1d3a8e0c23d0cbd46fe0568496a37b101c24b51b987a646e28ddc4e50c3946e639a8764a2ab137417d91b29a2b345437a86f70d02216c2d64d159132345442a9154a36f1cc433251b58e720df28d9c2b30046125a8d8c70b0a6946be5a78b230e7e3aa28d6c42b092d46ae3129118a353073c0ce51a798de06728d2cca30a6d468e2778e5c9d533aa48cd51a18c523452197c0db065d467e0e78f12936b0e444da519d820203f44b4519b8a22423a8ccc5330abe110c30451979da61c6a8cac025069a464e292871a9e0714443f78f030a6546462928d2aa31f2ccc2e38b22a31b0e3c515518b90aa219a8c4c4dd0ddd461e1c38906a07f40fc1f551858c521cac3b85183878a2b326e5c5cb0afa0f140e78dcaa303104c77c517f887219928bec4e50ddd44562be8101039e44546ee517b870e2aaa8bcc387156545de5018101160d45d638f8a6ea2e71a6c7d14d158e8234528b8c1cf1cb945be2098f66a2db1c748b2516b839e065a8b4c1ff05ee0aca66cccd907c6336a8b3c0a30566007c0c151658e82189c68a4bd38e3e04045e951638afa29d233fc7410cfd404639f874115193dfe05e8f7e8c9b15a432640e78376039a3e1c0b70f85379e12e9010990b379c6424fb5807a3ed28b0c4d50bf5180626086009fe7164c7f9478b83821e2a14ac1bf05293bae12d8eea9f970b747e550e988aa43a2877c45521dd3f560de8fd4a0cf02ec833515f85e63e721b8c1bf06e116be28985ae851f0b9414748af899222ba456c4c5115922a617388a8914f00fc453512582ae4492881c02f22053b3e17f8ecea2bb0f1c4454d89819e362244dc0b51135444617c91109d470bdc751515b8926124428d915987f215228abc41d0a85455638385aca2a7028c05282ad004612428a8c4e3229f0bec058506189be41828a6c7210e8a225a161c2130585452e0bf912e85833a7c160478f81961e3a8a4c37b120d451e38b8660a28b1c641c0488f84e2223a8a1c0cf0109450626e82fb0d0e1b4a89fc4e30eb617e2189c1f1062544f62f78da8a213105c7b34d6b9ad6362a809d109202635c289dccbb177204d45d451398e561c9c5a5414982922e6a7ffc5d31ffd44de33790eb8cd62cf2776ceed08aa43aa03ac02700e93ca62b58f288b6703c42d951359e8a04aa899c1ed05d208aa898c0c90101270e4e089c5082e270a897c51b0b7144b605d84c300b144ae38d8fe1225318c4012512787ee3aba77dc1ff1df501d605a807500954496068804e83d70f740f583d8a247136c2da85f8a24318cc241868a8da307dc12546cf8d9e02bc3684fbf9f7e05e288fcba9027a331288ec05b01ca06e47a3511b8b02161457c511986663a9a88bc5110a65445642188690c1d1f0e01787c2984f07b46134e5d9cba183a889c6110b4617d2888c3a51ded443e0d980c31c5544361b18dfea217153444f5109832a063c63851078b2e0782882c46108ce39a2881c195016e01da880c73b07091f0e0ca87c28f3b00bc05b879c97ab16842cf85190a912f465e78bd508862f4287fc443176d43a622690e8a1fb0dd444e4f7f826e3dfc02547758bb621943d544f18eea13c287dc2891d2143e634d83c71f4543de1d98184a1eb1c643898578a1e702fc12c82dd10de38ac3bd8003009543c6228845d182143be23084691cd543b600983b5077204527b8c1f11ec5) (q (ReplayFast.packedGroup 6 0x26bc2c98b0e939313a457947059676492c59846078e0a181c581487f8d42492c43f8fa28c0f2a3430387051391181e7398607139a230c54691190e421d04382846b112e0ec443b8a811489446691f8492939b1c1454686070e421d04777846b15ee2c2457c85c7139a229444c8b0110ba3a54746908f22ba2bd42869225154141e61a283ac9ce71c1457e4a8d8e0a29ba4e6d24b10fe2c92382c6070e0a427c90a89cd15161c7c59f8b4715662c8c312872d0e86144488c4a7796662c547468b2294af41e443c4a378a22143c58549cd939a181c3828a77246e485438f846b14021a548ff4a01892e0fe48df80670ec60f5405884fd0dde033425c49cd95061c7c23589cd23ea181c3828a77237e019c235876307aa02c427e8a36939b29dc23584f5146d26d62748e728e0b1c144e68a570c0e230c4da88c31646144439f871f151627fc30e81db114a18644d988490af603f429a49b5951a280430e81db1369295e4e6860714ad48de27a923e94af11ac5a78b2314ae2cca31cc6391d4d295e39f8a56a43b105c81352018b12104c29949cd8c0e273446183b12401230e26888c2a42f104c81352018c3a48fc8d7c78f0f592c9635087250e992a6e2889026950f08f491b49cd8e0a181c2358a87139a2c9454d4ea986aa3a9a592c7410e3e226442a919b076627da54fc89310ea0d542988ea695373bbc235871f153647a451c86950d422c841c3865f047a2a924e6ca790e82295c1d989cc950f0ecc5034a578e3e3aa251cc38f1445230e27c84928e0b230c30383b11516040452b873f0e3e11ac52a8b3f16461c142888893235e2bbc4228b33147214d252bc71f164a2d0452b8743042629f644987f9108a104c9154a0f80e60672461ca770762230c08087410e3e181c2358a7d141e13e430c857b153e47a4449869510ea21145408a86953f1d0438f9029163d283e08087410e3e11ac54f91e911261a544228a0f150d2a7e2358a9b8e821c7c5968ea9163d29f653b83b111862d143a0871f08d62a6a507c2130826283a53bc60714e7493424949c181f625ea461c607118627024e7cfb92401230e3a0871f08d6224c44c884510aa230c8f486950dd213e43a089ce9187063453b8a850a22466c2d38a7d0ba613e453986190af6165446185348e0b04043824a0f820248c47b349d18e8228ca481c5cb0e99181e303847d13a246c435f9217243a427c90a838700ce2a7c48180b109fa19b43788329141d489e3888760a43b29bc90bc9d1243a485c545521da43a46c434a9215213e11ac3a0871f112e22041c3867b0c522aba90ed09f23621a5423587410e3e225c440867b0c522a2290bd21522f12a061098a80a3ff47a48bd51b18ec61d7438883a70b712c1619486f0946f1c7c5418a3723d1291e3348a8893a3274452383b313d1291e4e886070762291c27c846b14de2c0c5228afd0426189c540887310fa28dc33d4afb89ca3972523c46b0762181c4e88a4714de2c0c3908afb148a1cfc44b887715fa084c22e8f6695f72c0c52287210e7e225c43b8afd15f2084c0e78f6708b23972523ca71160a291c57f8afb0e421d04109889710ee3d9c54084e508ba45c27dccfb90de146660e98e5ca2cb21b442988490e4e45928bec5cb1e2d459628785cb2331442606b86f0a1870d14849c7390701409e38f902693a3274484983b313fd424e4e883b121260ecc4e989c704261d0438f889710ee45ba849c3b313f133be070910e9503189c7b3840b09721ba437880690d2a0c1433d8cef0589274630389d11502424c27c8619167e0e4438f8b4f13661cfc2ca8893162a21148c0509382021c7c5a78b330e7e073c4498747108a1efc6ee8197243a2c52808d1b106b1330639d857295031d041d8860713a21c7c2358a9b150245ea554c4f90c392a062358a810e821c7c54dc893108a21d48f4869502022a1c109916e9533104c29b4a87882614e42c486e909f2293a540c1010e821c7c23e806708d6224c3a38897108a1efc440838f168a492c4a18a27167a2a0411e873909f21bc4861915f0c392a065968ddd22d648745874a3989f233024e8c9d11515276627c8618939f1a5491389ce93af0ca419080b093a340442358a830e3e47a434a86e909ca13e44e7c71f14fe073c2c48e5c938b13e437449c3839e221415c83ea8c0f181c4e189c5139348548ff49c594de270e30383b3242a270c4e289c9070e27624e4c46b242a0ecc4fc9251070e275a4e2c71f076611ac4e489d1249e273a4e1c607242a0ec44e189c51471299e25390930c7d28e6080846b14ce2a041c38a390e0b01cc3824a81870e2a6a533c387155127161d886071386485423589c4946f1a5437449c58e821c7c4528839138a494491049c5938a28dc0399240946f0e1c51b49c5870e2a624e1d09f13822a043348a86938311ac53492511505181e1d9860713d2181c5818607076229bc390846b0e82291445288390e8e1fac57e821323d21a5456f8073094a45f416246078766181c4ff83b10766181c4e0874108d6278c51989f893831c7c23589c1138a270c9234a33882e1c7c452889322ca20e443a84a705764422303c3b10c0e28cc080871f08d6295457780730e0a2d0439f92428e0b1c7c1098417242e129c1ac88370e0a225a18bc405062d28ce38f846b2022299c9228a3297a7) (ReplayFast.packedGroup 6 0x48845345281a3f229e293fc0c70dc20b84798527d8426292291ec71d0e8248f20cdc72f033549ee1c689928337048c0cd527990ee3d9a0cdc19b0b5128ce3a08a32a4ef1e4c43085daa4eb1c9c28985d31eae3c327ebc0671fad49ce38f8f16a4e3170478b4dbb9b763c32519c46f146549be2768e5ca4db102c31f526b877a1d4a863d0c707d52c665948fb1163149a63938fd0932f171c2e58996a4cf0e444d245618b822fa20cdc19b0ac1499626e8317092d40d60229034a47b48f4449526382061102930c5730aea137c2fc525f814a17ea92ec7411149141e28380db015e0cb292dc52323cd3cae2358f2a8eef0c443bb507ba0f6210292cc5230e35495e2688492a4ab0f9478b525390aa16a278ac40f09d2162478a911695cf13a45735251881e409a927c6992385493639f8741169d492e44188b50ea5491e26d8490a487103c77c52418e82220a91fc4e50b821822423c3e5210114ce288846f0b12103c2748533094620dc42352378a2216a2819c51120653da62f78f68a44b16348f6521b8e521d3a901cb1d0a222be28ffca7f0b1229ba804c387201147b64d585891325477e1c7896ca383136c2fd503780c2019c04f80a9206d46ae2879026a33346ac2c49198a23746ac2c4899322362bd28d5d1ab15f146fe21c865ea35715fc58651998b062bd2601cfb10b86300a8bcc979071a29728a5c66b15114466330865b04761b52884c59f0a850d361a5834d0049423e1c38391130140261c78a129e33477c25b4e8d815e17d25adc3f909212cd62c1908095cf163c8cc48078e72201a54dc24114ef198432e8a4d89c210e2461c6990cf61bec3a748598e862a6a303c4ed00e612922b7c57d1e3112560398b5a87470fe424a419b90a2216207fc6070336230c07f8a8b01fe066c390856f213e48541d18b1516462cfc5a38ab30a261cbc3a191aa87471ccc0d683a28adf03fc303819b07662d3c3908eef08d61cfc59189ff1666171c0e79081070e22642bd8ab310aa29dc28c856e93eb073c305419b8c0e066c28d85b92436452c8849008833703fc5458607229603fc746819b242a0ec484f851b0b72059459f8aef13fe2ccc52a8b471566084c533862506662a043dd419b8762181c07f914b0a3616e40b28e8d0e4211ac0cd8aef169e27fc52a873f237d066e59a8ae713ea293439f819a9d1b03fc30389510902486c033802506962a2c28d8e8d17a645e2746cb3f0cd22d1a539c32104f108fe11f83d106f5280628985a68e0b084c7d240ff8c0e03fc46180ff14e603fc3a0846b0e0a29e453f8a0123a62a0c44c91e910aa1a54746875d0e6629d2500c70514fe03fc3a083b314f22a442e38eef08d6474c8f68883113215ec45a885522ba3a342d38a5d14ea14342b7470581fe1c14235921522f61c84500470587661c125e9c7390c621c6a382c60701fe423c1d8872108d647a434a87050a3a446424b470588d61c848f486950e82226442a888310d21c145e984ab0dd12f4e23585430a9247e49168e8d23fe15ec27284d1092e008408a85930c12171c58d470588d61c848f486950e82225c440889310ea3bbc382840b1ece084c1088bd323822822382c3450a8615ec38291ff89721bbc8fac0cd1ed91c163a0889910aa225c440846b09ca134424b84071c1e426c382917113de3a344f651af8ba6171c586508f8e4203fc777874108d62c7c5a28b2d13f2171c0e788831132420445a88550af645748478e8d155614342b78b0e940347a434a8a01223313d4374508d878e3c5a739c4e90c11230e1d983b1118510ae231845d08a239a21d1c4970ec20e8c21548c39186187473991ae9f4b224c540c7f910ea0d64540863e9c33146c88c4a6780e622124e1cc6f22d503fe303914b0762146c90d85b923ea1c843a0846b211a270c88480ff13ee271c109889323d219a433988750d2a27f44df83871ece276c205845d08b208f42a18e5d0cbe074c76e859312cd03fe235914b0a3616e4884849902ca0e5c07f86690ce60e1c5988a25154e08f486140ff8e421d0444988a523d245b443a87bd05ce22148b580f501fe15142a4857b081645c47b380bb042638647d2807893874234303914b0762146c90d85b923ea1c843a089c313c6271c109889310ea10447b349c983a6259a4e1c6070a36452c90d85b92012423431383b123ea11ac4e18a4f15d2084c039841114cd270e390851b0b7205943a089c9114a220c8f4916d242a1ef440f86950ec60ef44e191b1870e28ea846c60722960ec428d921b0b7247d4390874108d629448ff908d09f218642cb91daa11b452c4fc87210a3616e40b28741165a229444c81cf0f7a21f48b580f501f215144e6857b2102172c5a2909f23622cf434a908ca3ff27e40b2900915d646fc59651f582ca1d0423591d3146a47d48ff910989f218748848618a3ff274c54191d30e8229fc44988a52406073c43a87bd032e066407a82bb0a92102c7b351f593a605948048a6914fe46fe03988a50f7a22128acc7370e3544262cb910903c144662a183f90839066e45280730f7a20e40cd50099ce61244011801722b2165c8044e73814a1344546c61d220e18620cdc4a703362a0620580f50a9127263a08721114a21b43de889310ea073c8b580f501f215142a4857b081645c430589c90b9627341ab8f66939b))))) (q (q (q (ReplayFast.packedGroup 6 0x11405693d70a9a17ec99a8e091ab20104611892f12b61c4405081e903ce054c097818d1a06473c9b9802901c204141bd8be90f320ef44998f5120d649d299ad3d7239e1ce42148948925f02b42a685fb12b624e438880a1008a010c9e38e7d1c26358448f892f117621b44fa88df1e1e23440f49334a7ab4f549ebc8f71252461e39d9186a7ab24e42a688f727864f4e39a9186a7a311ac34553cf821e05629e6c16d1f614f2e19a839ca793082c18282789bfb0dac6fe53c7808a010c7098d611cfa24bc8b288ba925f1c8c786874d06ea192c48387391291248e49c892f0b96171c49153c590120e729e1c95b2783172c49453bf90120e6a699c04306d60da469953bd8236057a9ddc04327731c5c9dbc70f07014ed63a283350ee14ece0558043067a0ebc1bd83810e6a0f72899c91f0afa24e23e0c1ed0f8244ca7e5c36f1f9545563439154958f1cfc5634ad78e7e2b5a8e9c72123a53dee0118f7a823f00ec08f45d1807617423f9c03b0fe54ec63ea8781009600141164fc780b63f1a9d7c71d11054eb63a29210a757106c08b53a983923c229d3c7310d9a1d7a9d2c111273d4e8e02680b0a74303647c8539f8b2e15129cec74511054e6e18286eaa7330c441f54b658d7a2d9223ec47d0b6d3c2628880fb0a6a3c24790539785ea3e729cac5e50c394e4e2e3888aa723028c05286d4a71f1a347518664a71b018403384b6a717018c03385bca64343bc9908c16a7130f741bf53878aea4c8c2b95385a5f64c229c1c73b211d31860318067203231829c0d36d06fd4dfe1c3890aa6fb330438c8cdea41b10dc35c920ca6f70bfc37553798e221c4c079537791a60e4447d53758e7208f453b40c98192020a9b9d303239d4af658d857f161138e695e8e3907d236fa9b8c7170e1e0dfa9b7c23504114db611c83dca6d7165487346558caa1c6a9b4c5110a6d4d9e2e0861aa6cb055413f497d878a25f29b1c3dd19bd4d8639c8660a6bf013413f535d8a36147c0c551fda35e47f458e535b868a4a1a92cc73b24b14d6627493578b963f129aac10f03b6165c30d81af0b6615129a9c1f31629487e90f8a68a6a30cf47074d31851234c215fc289057d4d3e2f08da8a69b11bc43f4ad78e8a1d0456b4ac78e861d14563534b8d5e1a329a4c6ff1e194d1e3a88a74a3271cdc8c94c959d464cfa642cc851c2a325415e8ddea65b019c9965345878a0e729a1d2fb21314d0680b91610b750cae04f80a706554cfe32f92c51db94b3e0be92cea67b0bbc15750998a4242628dfd2c5237d4cee17782f50d194ce617782aaa66f0a241cd533583a63762833c03320cd4cce0fc82b0a23f447c0a2813517714cc628186eea65f1a5437552af96164abc58a532d87f200928c4d189091d4cae05782aaa6534c3451a5327880a123a971cf0d11164b8a8bac72122e94afe89c92bea64b434c77851c18b7247042de532389be10ea985d30b14b538fe2ad8fc69c7b2b741df8ab697ff2ffc71e84491c7d4c862238c20a63f1494079531da48e16f2677c05f099233ba97ec6f125fa1baa98dc73925f61c6a98cd3050e354c5e43e867ca62b0fdc8574a1982b2167250aca15077e28627e4c3c71f914c4e1c78a20a6230f1455f530f81460f72908c71f24214c36530828915154c2e5a7828915b94c2639d9192a60f1a4435a82aaa60b0d041a18024a5f70d1c97d5303808602ac9685301949e162452252ff8146029436c52fd89ae140a97dc34900494be626a8502a5ef1354376429185d60a42879c03d21e54bd65e3837ca44b13a430751fd8b962c2a8f6d22523da163c57c493d95aa1a845684937a3fa29fa497c93d126e170c49752f395220e3c51752f18e7614941a4871aa5df33042bb852308754bb63a98fa31642171c59852eb870e2a5a974c71906f94b9e584858916754b960ed861ea5c71c9455752e1958a3a4455252df9e9a09e295ec3e307ca36d24cfc3c5073526661df898a932f265c4cf85d3133126764d285c31339094e16e8252a3bf1cf438d507fa57a41fc8ef52dda5ba0e2c1c6896ca5bb26041c98a12a4f749ec55052db943a0e3c53752d9878e0f1454b52d7878a0e6c7d58752a5ab03ac076871a83b3076405852d3943a15fc51052cd89d24b32968c3dd06f54b3e29485b8a59b103c2c48e70a3ef40248fb52cb8a4e1242961c46b09694b06961858d25814b2625a87ad08f63b6a963c51125494b1639b865ca5872bd42c38992a58315fc4cd4d51824628ea6a6cd511762113c6a652bf8e4a2c4a95ed07f12f14aee05183dea573294c1098a88a31b463454551cba3962a4295bc2130422282295ac66f151d3f5e26e8fd6a5673d3413f52b18cd22d22957c46f15c14ab62f4909ea55717945f452a994b2084c54752a7916e3c32952d25311314a8e39387291545066e289819a9eaf1c9c2e985131eae1d32950c0a50bf945ce1e388b122e52dbe5b7875ca53f14442898af49d3313ec27980b090b7216c74c47fb84261fec7b347058e3a1c1294ec67b10b616aa94dc66f166d4a661c889aaa52f1cdc38d91298c5e44a294acbd300494a4e20c8548a5231074947c02304414a3638585a8a2f30ef466f508fa11e45e2945c21b00494a265488387156d4a1e39d838086db48b453f43659106207c1f5836506da3a9a942c6b7213e1bac6eb86e8a507) (ReplayFast.packedGroup 6 0x18c5d58b8517762ed42d284cb037a0fd40388473106220cc4138f3f085e429c2a9844717362ee48298bb080e3019c5da8061170a007424c849f083a2ec2036c1b901ca0fd4262855b0b4a1e2c4538fd3104a20a47a4882f1dca3f540ba8473024e0a2c146806d00e2047a008cc1d12ba2f1401f80a700ce018402b80650036018c10888fb075e245c111890b079a2ebc5c78c0917862fb4072836f07ea2f9c122824d043a2f7c01881ef057600443e68214843b01945f68061171e09c410e8bf7057223ba111c9470e7250e49ff4211928e019400d806306a24dfc39c90792872245c475822304222f7c5de839917b5307660e9436a87308f4330871706f950de7918ff5a78e251a60ec0a7183a23ec1d783d9128e3fd435b865f047a4ffe33988ea9feb029c04f89590ce223ac11e83b5065a09fa60ec947070e242ca1a8c1c984b3de49e54c1d8cbe08f41c788ea97eb229c7fa8fd497d703943c58bf497172e2c5ed82bd17d52fc6398862d27fd2f16a19894700ca2fc40338c1d0f4a254c33c8c25178a50d635b93c78cde25625e2c06517e2019c60e8679184a251c05480a7178a360c82c891b278e10446085433929a50c63348946a78f007448d842108de308e6328934978b2574054806700c624ec80c8063178a019c61193c70b9624d449685210b7d50be6c7820d096949b6286870724da1522a16c23d064a09eaa15c0210a4e50a60c185bca84f106424084b6a07717bc81d54258cca3b7434554238b6a17d2040c4b1010150865b287dca83f17cc0d6499d89fe2672a0ecafd0b122cb2a0dc9e901fa274aa0cc6bf0dd5505e190823904fd50569cb86e8935b1aec375499d83be18824cbc997133a26b294ec46f2539504e394873f079a4102a08c62d0d19503e31686c10d1950362b38edca81710142d88496a8130f4c54354078a361514a02cda30b79500e1de839aa803081415653ff8d82196a9fec0f51a254e169c28024a72f138c9cb53fb8e621b0432e53f9807202fc16d8792a3b3146c1a2818123b14fde28c93f58e7615d20e8c5970a95039e1cc84c90cf2039c0e8898697e714645f94f01a1b2143c78053f3879a0cec1cd50558a2641529f8c329048e4d2e316934aa7df03a407685b8a7db13e425953eb8d5e194a1b4c36927cd4fa658989b10b022c029f3c2e904614ba638892e891730bec15946f58e8222e4440867b11861bd445848b99172225c379874ea7cb134c21f4d158e8234529f1c61901b2186a9f0c71f110533466688c4699bb313466a819119c1334666e819119a14f7e9ef8a270cde28b29efc6750ce62d0a9eec94711de084c47d533580564cd29edc139029605345dc53d984b24ec29ebc01d08394f560728126a7a71b14152868ca79f081415553c9875606a29e3cc230b4a30729e1c4db21514f061fe841ca6e7081477e533584c6012a5adc4d116b532fe2278cbea66337f40c151dd86760e72868c143038a32ec8684dfd80421072028cc43186a30dc61e8051187d27ce1b78dfc92cb27cc0e98964a34707fc17b8244a30f13641ff8440a293036c899c27500a54396005800f1ec543761fc9246a1ab133c2618608a19717942dc50c9a0b64bec943506b847602c282dc62f086a1982203c7150b7216f420392469ff7136c2474f5b8e321c4c2b94e138e7e4102704c62d0cb9374625c850908fe12da6acc6b30d1934ce19d8885077e1ee4681cf790739109e2f7842698331d148ee4be9955e0e1c544495780c603647ad492f81aa01047fd492387fe3bbc718862d088112b607181b102e9081e15782ab040e1a2a0d3c1c120b5067e06a861125f1046606784ad0101038635886ea815b038447b81a70e420464014893900860e1c1c7890711ce371c1bd8381122a0ef438c8745033e15ec0568951124624bc8d18956925f245449788ed07760a2408790690a92202c2058875128643747b3492f80860104192827e924701040e293cf21c902b69dd8dc7015a02ac05080151246255c35888670d161d7415585f5064a12149984923a776010c022866b26c22522433c6b10d19069e47b8119005224e402180410b3205840af81c501ea473c1bd8381077a0cc4494804300820e3c48f88e71bba212c41087ff07d64f241ac419f808205847878ec8823323dc1c888d081c324a40708119025e167a08cc0e1015a17ec01489390156010c08c819f034e432c48341a792b61c9c07a857b008243240d3891f0a8234cc7ca844f088630620d3c95b1a6636b20cfd3c31271046646880e10af602b42fd8939008601040ac81c512b64f0c30588671d2a1d441de8d332291038649c804101c2057c49488d10b0a447a070c95b015a17ec49c801301c2046c08c89290b9643548998d610086384c097804102c209741b7819f034e367465a8105816a009c41a40e19252038449180ad0bf624e4050804121aa0414468810f0f3104162c2813d1ac1038605685fb020a24a486a851b0b7224bc46f80e11e1e067c6b088d1026e3762497c013031a045405080410f33079c0b04105a78224e2014c8f7127200a42bd8041020a3b248c389290b0a0584468410580521c449eb80e18af624e489985851e1e2342014c8f727a64f5c2a693d5125e166499a93d527ae02b42a685fb1272011402080291ba2074c87293cf11a100a6296804327aa)) (q (ReplayFast.packedGroup 6 0x1d145614b8d8bd606b24eac7a31ee60a3a4e0c3f9083d26f63578e0892d746744e089d492bf257c0e981c91379257e4b581cf12bd2e2e2fc828701612e260778182970b4cec35a86ea929f05b47ab493f874e4c3a493ccbb21a22e7a492c41f07f212d2489c4591cf523ae0e78f2091c714648ac47e7839e48923f1c33b077e07ca3bec09f03cd0a3603981010339088e02b87152715078e144806700c2019403180731932319c237816d1225047e8098cdc8023004408f822303c624d414681e991a624ec63289210b16027c00c81e903a6433c0308063035e338407d88e0851b319403380630b3615942b385be83c7078c47083b704464dda0f1c5a30446234c08f893b0152027c030801900c606340e581e3051a254c3be895d0bf2171c6418d73032605b43f38ce2851b088c469811f1276072c04f818d03c600440328063051a359c3f183af122e0a241da88ee8fc70634469801900c623ec08a80f9198d0a36469893b0396027c0c681e30fc6168c05480190b4a05b448b83af11f6045407c8ce30bea159c689828d19c11f8e0c6806700c200640318d6f02da1f8c3f3c917075e0452111c7e704460044054801d087214642c991568fcf047c49d822318ca24d43a18011015240b427287e70b8217d42b38f111a26238408891d3233d1f9e111811f1276319449a801101520074475895d0b8e10e42c98d1317e6044448591d30e524232111c11f00222484111877d0fce238c475c11f002202a400e843b213e40da471c953123624ec054801d0a6624d481c84388fcf50cc111877d12a6047c49d8011128e1f9c47189471242019c00e80650ace107c2c484131cee38a433c8e6e91c702a400e84388fcf50d4111477da02a251c4ac8667129a1b0447242238022088c00e80190036015c31690ae894f1c543484223823e088c143c0a918c1088e4a98921126a144449d895d0b8e1c7c03380611d5a246c25a938d09ca102c2c490c0823f0044054801d00c6047c2538934823f0044a198ff5023e23bc1439059123601949a5895308de088a143d059123601949a58953122e0a243be893508de0a1c48b80a700ce01944ae83dd078a387a3bec06700c6319482b934f0b7624844ae892d0b821c7c1e291f0894f4d3c21c4223875e0ecc47d88e10e4201cc92e8839094a1164253411f9fea416448d806528664d2c4a987410022019c031828712ba088c34a811f18ca4d3c2dd8921125a170438f9268823f24d4237811e84473fd4375832504450a1e054801d0d6e1f7421c411f8d2a251c023c71d23d10046a19811f075e1df40088047122e1f9c4858287076a23bc1c183bf11ca254c14488e291cb019c03290ac91c7019422a8e1c91631c4c38b865a850f0044023877d023e1f9c1d783b51216245c01c80a7013e019c030806500c623bc1c183bf1162256419683111b02385471a8c9b1c6e34ec1438285098a0fd405a8027223922c634a806526961adc4a9895d10530a249f98fab23851f9e1d78917047a0ed432f936104fe09f447786950c4618b4182820b12a60afc14493170fcd047e81780110efa011c7fa8829064a251c08f8833847a09fa414d02f00221df4023801b286608f4112827c904f3de4748482588aa44123e6cc75032635a23bec01104de23aa338c58910b1084610888ea8abb31b46684071971601c45c482b7171901c615c82bb17b901b6030806519090046008806d00e10e0e05383d880e3251c334894d00e219bc4ac83830aba1adc32f82750dd5157605383de870701949a5890b00c23c8c4ae83c7070609d413982d7190a23ba1c1c9530e821c7432f86951162470a038c07111d50a2e389914680e30e2c485406d802201c44a3806d05162564333894d0e7208f41c1428b928e0194145934b023d0a362c5892085170044038806d12ba02a4053806500c6254c1459079122e0f1414683b511de0a241bd823d129a1b643508e24851b018c0329079122e0a34139837a851b0184032828d064a0b5a146c06511de4f741448dde851725744a380a9014e019c030801d0036018c1ee877d075e23841d888ef27ba0894145828d1236416425a938d127640649a0841f1d66073c6d38bf323f90a36033806100e6322c91e846f18462482145c8e1128e027c030801d03ce416448d841d00e610446434211871e23ea08fc669129901c64a39431129a01b411e94350cbd01b604f805280230044a19405780ce01943484011814e307400880570e720f7a02bc28d023e01c40088c1d0c822f14053806705160e0c108865b0e2a18b42bc83df06c608f42ae80571856156c49388e30ce2249202bc06100ae018c3e68679173230cc0368bca8f9b01940318beb177d1576472893f0ce2253a108cc1d051608421c1c0a9014e0e0a145c28d023e01c400883bd183a2f1414587150af218b4033895d126a254c49685590aba156c615846f1236416449d844d1f290a2e3308011183a029c145428d983a0044053806700c616f438887150cc20a2e1ef823d04474ffc4a342118152029c03380651b0501c65e2801d00e2047c6328447083e2ec208fcc1d178a02a400e85f90bfa1cdc10e811f0c22107c874411f928e084408f421d8a3216442ba41d78322075a108d059278d047e4908947178a0074210891b082e114460b40718c822f140338061003a) (q (ReplayFast.packedGroup 6 0x6cc71e8f4ea28f119c62540c5818203148925133825230e2895c6e70a1102fe06180bf224b30e40948b82a23b311475e8c46a20b04a467150df887e311a868c4691899433e09e8b82a19b04e461c50c184de2e0a85fc4cd099e13246238c4f281a3122765cecb187142de1b58c42a1330f9c621508da61210e2765c3e718813b1627084409cef004416c88a1188e30ac6c0c4551705326e16d82e71882314406d84d71fc930ae06991329847099461d4bed889e311a5f5c12917bd08be1338bed188604a461c81390366010406a8beb187a08bc3ea87d91dca206c095854d0ab6313c63a861109aa3b142fd8c511bbe1b6c3a490de845f07b4324822e97d704a461c8eb904ea2faa5f6c1291b012f761b58c34825304a47658bed188609d4846412999362f7485b812917ab114462341298252135c8028c351d9604bc2bd824d187a004484c8ebd224e30fc320854d18561f3c7758c4118462282094cecb049a30f4008804118a219145ea8ecd189a40140978c3506de39dc23184510faa312c6238ee51d7a449c26983f70e6e46fc2a687150e2e04a406f912a97ab31145ea845d18992f56622815708b2312c30b8bd4a16f118c6254ecba24a31342318eb9189530ae00880d1008230ac0584beda16e311c65d8c4b1d962fb285bc04101a2004417e80b109a6312c2318c9a8c8f191c09550af88b2312a856cd8f189142ae230843b07ee311284cc4e101a20104032914ea11b0f8c620502f87ce30e2063cc510dc2130c063864105b2153461a803b037e41b461e82f70ca230fc7f488630d4e1aac33c874b1892313c7188567205d41b60df803b06ea00247b58f7d1f0200341194009800e0024866505380ba07c485b824d04b2014c5c1502f886a0a0c7d98c510a9a190402e82d9014617842da8c35186e00ec0dc9039188240bc97c9247189619dc37080c720d940be32085b5186e40e462081b91c5a35d42d18c4d00ba0b6424c902f189647b4097910f024e30e43d18f4902ea06343d3503985b20bc41798c3d188607c41ba902ca05f06e401d86e1018e13c42c78fc6a05b08cc7a287e49f67314426684cf0992311c6278c490ace3134a0885671dde344c2f085ef25ce1a8c599858916050a462648290984719042a68c3d03e2313461a8fb318860c0439b81c1189e308c38a856b0cc9308e61a81c1189e0264320854d03e231347d98c4305e631041808c510e6e15d4611846917053ece16c80a3037e0dd411987d51dca04ac7d9812f1e9a2e0a809c4651705403632b8fe29feb04dc61a4fd985b60adc7ec8fac9a4f0bf400f80ef1a4e1c6c98487370495349e010801f00c60bf4021864f04963fd47008c4723221fc47b290ab27e231041f48d2718713fd61bb82fd03fe0eac159868521324c240c54feb9ea23fac1b18c35027a04aa7f5ce971fc711546234f078986312a3c6c3ab0b66011426f8e5301661e3462080d317063c1c7abcde718793c1e75183232346403439c83770ca21c6a3c6c3ab0b66137c729878d18923b742da91b30ada062c3448f068f1b3d5c1d585b309be394c05982f90076017c25e87970fae1e3462690610ace31147b0843907e211d40118f718cee0aca3c6c03b0756019409d878d031a3ea48b38dff004218b498d4f578076363c9918e0b189200846268fa9027606343c64f4f8a9a3bac3228e769dd71f54772836f025539de175836f046139be006822c9c7b093475c4e378082034c0584c8b86c6322c61a4e3587ca310a712c05d05ca3daa70fc4bf097a13042618c471892313c6288067272e315c6204e1d9daa385622d8c449bbf0b741718c411fd630fa6d3c4d70eb618442fd4d8187ca30e26b9cfe1004935be0219335009630ec0fb802d004a3f846224d3b8e92177a693ccbb1dc5338e5f58c3898b7132c62d8c4e99bb32ec6254cd185be310a663c1f7217d32ee227844b1706326e7668c4c9933136ca054c8b82723d3a643c4d90cbd321602e8f709907096c175864b099a1a5411484250cbe252c2288c4d1d9a30e461a80c303660dbc7aa4b5b89562d6a63ac04101aa319e00887f098b7131425f8c491896019c4974c238d2a0c146338c5b018630e43758c2298cf1b7c322825b05ba319c61b81b91869319e6338c3f0f9e1f6440d86a70cee19e46248c6d8b6a3bba633c4df0082394c0688d6c98c30d8c1ef4c5b8dbe191412d82dd184e017402d8009187e30dc775822d07560be415a87d9055e206c33b86a6984f0b747b18c2703e230ec8888c3e98af137c022801118561e440588c4b01a230ce2338b8298570c041f18c429847031c7638c4a983b30d47af8fe298130ecc0c54bf784c630ea5f6c45118992fae1f48c4084a33b0c1288c3a97bf0fa461c4bdd88ba31125edc0110dba1b7c6258c4105e622825e5c64b07de13342174bc5874a0ee477e4bc38a8a3c3c6d14bbf81622d9497b81ac977b0ca43788bb581aa0a025d8cbb1182e113c7384bb1888611246174ac38e822b0a569c33b03e52ac656983bf15612ab655683bf159d2a4e1e383c515252a561e383c515292e662b485650e3526662b5856d0401260e4cc897c84932e64124497d92fa260a5d6cbad17ae04f46904bad829e2eb25d5d2d91c792e7e5cf82bb056e316a5cfcc570572349a5ccc6d1050126564b58994971f4bec66f4ac38e86) (ReplayFast.packedGroup 6 0x14461b80ef01e20b943d9436780a230dc07880ef004213641b38c3d05ca10ea1b3c4d900a230dc61a81bf00ba00ec04680df004207c41ba82910fbe20547b582971f5a0f3c33b830918da3f7462787d50bae3b9418642919eb23e0409690490625014661a81bf077a0a0c06f81650f6205e42d18c9b124630f41488c491dde19dc12d80508523037c61a81bf0f6205e4046805d0b46326c4918c3d06ea174462781f10076008414884410a9a3df43f2847106cd0a46320829118a2315c8174c9b89be136462785a51891248e02e808d186a06fc01d828302ca248c3c98ee51fd2218c010801f0f6a314464d86410ca238c462486df0cf21a9a64dcc35037e023406f8021088215341b58f7c8f6b0bfc32b87b49247008400f84bb12463b3c32b8349263e1102491c4bb18a2133c2648c4f1892248c71887171de91ec661a81bf0506017401d808d00421ec479f8f590f2612ec12e8c3d193610ec17f84bb00423ecc21c4c9b897630d406f80210026006400f80b10f6a195c62884c318963b8c3b68c390872442c5c147b5849611041b1854d0fc909763da8fbd0f623e040f88375051e0c24115425184b6310412e8251170508be25d80df003e138427184dd188e313c62485a51faa0fd41174c8b84b609846208e37170531d62dc849697eb004c00c80b3018a02c426b8c4a97e33b0c5c14835997630e23dbcee301b6338a172c6510cb21c6a117c479072e3dc204ac7b70161024e2268c4a811b006416c8013012a0234628801f012608bc12586c301620b9462387b7889a114662580d51b0108be0468c5105ca311c04a809301be00641b18349045e190432786c10d860b1c9848529186a17f4627878b18921a1c61f844d1936312a117c34906c6023462882e5188e025433b809301360b6401080130032007c12387b718820b6c16f8c3f18861a1434383790e36312461a8e9301e20fd461b8455170604a41398c391876322c22887a3189a20bc117841f08ea3d8462547b784ea2e0c2338e77189502361728c47012a024c16c801f0d2a0b84620808d0ca6091c302c2751b0102361768c4305ca025404982d9003e02341258bf107bd023604a82e7187e1a241708c4105da310c34a82e50126023416c801f06c60d241bc871b186a03c461b865b048e400c126827518762e0c015813d10690b9604a809305ca312432a8c5105da181462146558042007c76786570d060d243db460580320b6400982e5189213640588093003e0b9c1708c75187e31048af8605048a0c8c15583af02b2423a302c2e51892136404a82e7187e1a24010834921190b9604a8093012e023416c80df003e11ac302836306920b946218655186a2fd462882e705c230fc6208f891876194c1238c2b049a2e0c09e802b1ff204925fac0210cae3b142928d2701e50b961a480950126008417682e518a230fc32b86850f6f4c247624655872e18141b1809701be30d432a8b83025230e409c81250f463d243db84e109be314462782e71faa30fc1d58c368f6f024c010801918ea314432b843a8edb004c00c80d5200119563028349004200642338c4b1936134c61f83ab01e6149421c460588d6025404982d9003e092c7678652855b313c7ea8c48812b024c1568c5105ce30fc8b482ed01290ab615684d709c2177662582e9889a311a156c09305b2004c00c801f01620ab41598c3f05b6310471b8b83201a0b8e3698329048d0ab600c82d9002602c40498021003e0d3415682c704961b4c12386d906520f4c6688c40858f193c32a42ad80420064009834d072e024c16c80df003e14a40788525186a125c61b8c49055a190432b8c47058e2fd47d08c4e858f0ec477d83ac855b092c36c83d3216641e2049cc3d05d20b8c6218c3f074a30f416e8c4100320b640498e3717060ba462180131bbe312c1718c3f05d63144010801f05661a141ec8bc706924c243608ec517d9024e61e82e918860b6404983dd05c630fc1748095874a310a049c2eb18a2137462484e1188e0fd42718c4f0026377c62582e3187e0b7462082e91886026c04b809501260b6406f801f0e921b1c15682b3058e0e5c1d58c3b186e07b42d28fd50f621edc3b68865005617745c186052265377e1758c5109ae377a64dcc9b05c630f289ac75d0e1e1a2a816c2eb0ab6192c81650af898613342648c4b188e312403388a0a0d70f9406b8c389f2311946264eeb89c20bd40088e3697ab0bd47c84255825230e4020801104aa41ac620425584aa135406a8bd5189a18449cd850884ab010426a80d5002202c45ea8c4d0c2214240948c3918f61e3462382ff05f62d9461e8c3f0bf6095432487cf0a9a3bac61a4bd58f1a2f52835cdd71c691e363c683f7188a42bc3c683f707fe41ac06a8f4d02520572835c4b7033d1e3626f8041264610e42b38c4d0f1a30f40088463189603548358eb898eb0b6417091568f1b44d463a8c4b09be04a461c801104aa1e3416c82dd22af38dc620478da646190426f84390a9a30d40d98e3d188603146428fc7187e1e3461b5135825230e426f8439186a06cc2a693230c82026c12a836f0c8d38f61ba913527cd095612a825b18763b0c6204c75825230e426f8439186a06cc2a693230c82010406a8e3d18a231d4621801106ea02c409582fb0f5230fc7a7cf3b062538f60948c39186a)))) (q (q (ReplayFast.packedGroup 6 0xf841cb834d02f203cc2d185252541049e1488c41017e049a0b9c2911882025461e8c3506ea05ca148c04918a2025461e8c350372023400c82f517ea024c71b8de71705024e0248c5100a2311c26b8092845f30d404a8c3d06de310412e8095187a01446238c350026006411784bb097e316c0588ee31706227461c422f988205cc62180bf0092314461a81b900b60144623808d01be3df42a6855b0ab2313c6268f651b4e1bc20b9c25d017e01246288095187a30d40dc805b00a2311c01d808d003e1a8c7dd88ab052205cc7a4882f0a9a156c2ac8c3f072e313c626822f056619dc3438c4907ea11e42d185f50c2640ba351c051188e30d40098019097612fc0588c4b01aa3b8c5c190fd1871097605f804918a2025461e816526f230d40dc8051188e023406f8021015e0c0417d8c43187e0dd41cc825d052205e426584c5097e168c6278c491896125c36485fd1f1e14947c24049812a30f461a81b900a2311c046864b099a1a8c3558c41017e320c0248b8306ea1ab462146ab8d4602bc0288c47012a30f43258c350372037c17782f3187e310c0f8903907320dd4816854d0ab222a40248c4f189a1f440628f491896444c0bc46a380a2311c04a8c3d0c9630d4351836f0ba11a8e61a8095187a0dbc024c051188e133461a81b9011a016c01d87951e76025461e864b01be1fcc7aa823304b607b46208c3b00922fc22e8c051188e30d406f8013003202cc06280b1189613542688c4f0f16312204ac051188e30d406f80130032007c04a85d10166031405f8c4b18820bc47f28bd51ffa092c2688c51189e0d8c62486430f1517462e88c350d460bdc17e82f1187e310c620836b05211a8e02d8c350372023401d8165012a17443c98ee500a2311c06f801f04960d8c1a4844d1efa069c0798c4b0a9a15646278529189a1354328c6110be917460288c470026006426684cb097e31446278c4b05fe4e847fe8ce2824f30d40dc805b011a037c3f987690272449204ac16500a2049c1568c4b012a0bf40288c470026006426b845188a202c2156c05105d105ce0288c47186a016c0dc80df011a3df42ac8c4d0ab6313c3f9812f00763eec7a483e702e630e40c6901e852301446238c3500b606e406f808d1efa1564626855b189e1fcc097803b1f763d246fd818d07ce407c61c4095988605940288c470026006409382ff012a12ec25f80b118963b8c06d8c392132310204ac05102ca049c17f8bf5186a06e402d8c470076023406f801300321e4c7728bdd034e313c2718094824f4de4458865b0e2a03ca028c29100a22f746214051986a00ec09385d10d4630f43b68c370372023402d87b30f2a218c7dd8f490cae3144028823b0cb21944320829106c6037c01080130032007c5ed878d072e0d348ca82e50a5205e435586a7193619dc77787490bfa0ab23d9c0510ba21a8c61e823b0026006405980c501621ec62698c4a8f1b0f843a4875d0d56137c40d80b101661e5a3b6c0ef01e20b921e7c36f186901461488c3500a20f3a356c2f305f2310461f80bf04b23212028c29106c6007c7cf91a3048a310461f82fd017e310c1df80508d4730d41b78290824f0a4461a86a3216e049c5c184bb0ba2008400980190d5a02c472983011f6631447578f068d5b03543c68c4b0982313a351c127170604a461c81391869049e61a86a3027a049a351c4bb05220d8c00c801f0d46028c136826118823f9461e46a3849a09141308c3c824f023c04c84bb0ba2190461a808d01be008421c854d024e3b949d88c3d0cae314485f90d08cab310c7298c3e8baf30d400980190bad174601085d10875175e6eb80db18863f941ba8c3c8ba30a441b18c35003e02bc12583cf86de30f2148c29109be313c61a84bb0382134c62580c501be023426c8c4900be1fcc09780a51e9a433a148cc35011a008421c843b0a9a19041e78c4b05222e0c094876d01aa30e40298f4d0366093411d812f0c8e30f2148c2911882008421c85250a9a10ec61a80df21a2159c62781c1025a3b9409e80bf0c8230d404693d9187a0b9432b80ef18a230dc2678fc6879f008421c8c35079e313c2b38c4d202604a43c6813b1871110662785671f210f3e06280210876190421c85250a9a30d404680df038213047be805b001230dc61e80ef05c90a4661a80df00420a4417882f305de30f46218c3f087210ec2a68641061a0b8e7a28312852300644508e371866312a028c05d186a023406f8019003e06fc0288c41052230f417888a118960f3c7f28e3701ae2e0c61c813717ba1fcc85784bd18a2312432b865505c50f3e0288c41052230f41788c35037e017401d808d003e12ec26f84d909c21e4c3ca8c4f1892314440b88630cf2070c3a583630d5a19041254291986a06fc02e803b011a0dd414884bb09be13843c98c4f18a2205c0e14291986a0dd40f88051188206fc02e803b011a037c010801300320a443ef88151ed60a5c1e786a318a20bd477580b117060d9e06b8c39026e322c7a14051986a06fc02e803b011a037c0108051186e0d9c6248441187a0dd42e88291102a3dac1e783e7097a131c3a48c391896313c3d3817d1d6d174625d84df09c23fa462785d118a111060288c3701e203bc61a81bf0076007c1728441015e12ec26f84e104963fa46278c5106c6174640c81c28883) (q (ReplayFast.packedGroup 6 0x3c400484bb099a132c26284bf18a2313c6248c4b0b6a125c24786830e361d5475b91231872184474c8c4d05fe0bd4180813b187a3104621825521fa2e0a004c00f186e30d404680df002600640048c4f024e04b40248c510126138c058800b18963b8c80580d5187231045c18137221d002e0968009189e012462880930016049c61a808d01be015461c81b302e501260048c4f025a002c093800f186e01446238c35011a037c009801902f631048058c4b009209340d38c390366113c5c18e3701a6136c0278c49025e017c71541a7825a00246278013001e30dc0bd8c412016312c02ac0511976311a024c12d0012313c009800f186e05ec620900b189601446238055187a192c0058127186a023402481b3106905ee0288c4700aa30f43258009189e04b40058127186a0234009801904b601240d981ed187104b60938055187a01446238c35011a05ec09681a718a2192c8368c4305e60be46208c3f04b611343e78c4b0fb220b47e68bcb18923ac4622412d815e049c02a8c3d0012313c0288c47186a037c04580c5017e312c62085d705ea0bbc0968c51187e1ea43258f4e834f049c02a8c3d186a023406f830105f6310c61f81bf06ea3fda0bdc12700aa30f40048c4f001e30dc61a808d01be16d4624805f02f6069c6288301188606fc7ef41a782f6003c61b8009189e16d462485a3024e015461e8051188e30d4046864b20da3f4c621867905f230fa0bdc0af024e00246278c3501be022c06280bf189631042eb82f505de04b46288c3f0f4620bc0d3412780aa30f40048c4f00a2311c61a854d0ab2313409380c5017e002c6258c41015e18442eb82f505de17d46288c3f0c960c4c33181a6824f01446238c350ab231342a68009189e003c61b80130032049c0d98c3902f607b63c88cdc82f7184c05180af0bea05f40f34127986a015461e836f045e310c0288c47186a1564626854d0012313c04680df02f607b46288093024e43343f9422f80a2311c61a854d00aa30f40048c4f06ea05ec0f68c510126138c214808d00aa30f400c8c8b1ea907b60bd8055187a0024627800f186e01446238c350076023406f80130c9608bc7b587f31eaa3e04097825b046631040f6900b1876312c2278ef3170508be0288c4700aa30f432586950012313c0078c370042004c00c805d00be252c61f8c4909b616d424b80b125421a248db417b80aa30f40048c4f001e30dc0288c47004202bc0bd805d00be30fc62482fb0b6a125c62885fd0d12192c8db894a82f705ec62080a300aa30f461a803b011a037c7b587f31f0204bc1178c5105f630fc7ee824d04b2013c5c1422f80a2311c046864b04b608c20bdc055187a01446238c350076023417a82ef18a230fc325805d1e6e0c4a02ac05505e2310417e8c4302f640ba0d3c00f186e014462385a30b6a22b4624417b80aa0bdc61f805d011a0bc462080bf186a00ec17e8c43037e1e5c3eb82ff18a202bc0048c4f001e30dc0288c4702f615342ac8c4d0c2602542fa8c490b4622b20bdc129170601541788c41017e30d417e8c43037e0bdc61f805d05fe02bc0518009189e003c61b8051188e023406f8e2b025e3d7c8108613089e05f43d08c4a80ab0ab402a412789c61d6c7e7409589b6508a02ac009189e014462380130032312c26a84508017004c00c80b3018a02c426a8c4a80130144623801f001230f402a82fd00160d8c1228095017e18146204095801e30dc2e0805500160d8c00f8009187a0bf412580f101de0b1c04a8c3f00ba190461a81c100a2311c2ad803b011a037c0098e2b0f2e11344168c4b114e312409c89571871025684e87e08017002461e805505fa30d40e08051188e156c0078c3701e203bc04680df003e069c3d5882d012a3df402e805f001630fc624842f075619048b4824b0d120de438d409580a2311c5fa809480ab002461e8051188e004c00c8c4317ba015405980c5017e312c6208bd505e2025662886430ba101566218051188e037c61a8bdd034e1eac4168f59001230f40e0855b001e30dc077803b011a007c7be8e25001630fc21782f70c82024c1258c5106fe337c39a874b126100261e7805518820144623809518a2192c0938c350382156c04680df0ba200247be412780a2311c61a80df05de0bcc61f8c4306ea0b8c0d3409580aa310461a81c100a2311c2ad800f186e023406f82f517ea024c7158f7d012a04bc1b183751872310c06b83d902f60782049c00f186e008400f805d00be30fc0498c48812b015462082f517ea30d40e08051188e156c04680df02e5015661a81c100a2311c2ad808d01be02fc02a8b83025230e40938c51012a05ce09c8e2a812b007c02e805f187e312404a86871171049e05f8c3503820144623855b011a192c12d8048812b003c61b83ab2131015605f80548127137434382b30302125a02acc35011a07046f340498f964394217400f80a2311c61a803b011a016c0dc8095187a0a44620822f017e19040248c4f0ab6132c71f8797025e20b4217800f1ec6093412c8055170501260b98c4300320a44620825d0026024c058804918a2025461e8051188e30d43ad8127097e316c7718b831872318444e4127809231440b98c430eb600641488c4104ba004c05f8093016230d40dc805b02ca00ec04680df00423eec7a4812706c6) (ReplayFast.packedGroup 6 0x310204dc1f71ae50156114837a809f41ac005c15b188e002c02784df024d013e02a804f1896056c623803d1c3a2e0a02ac00b009e312c0ad8c47007a2e0c61a81c10881002e0278c4b007a2e0c70a809b187e01940278c4b0016056c623804500aa04a461e82dd007a2e0c05f803907ee03147b5805f1892136472980b118860bec07880c71db903c60ad8c4700be312426c8eba818b026c61f8065009e312c0ad8c47008a0154062843b1ca602c421c8c4305f6031a062cf810016056c623803d170601540948c3d04b202fc26c8c4900be031421e8641045e309c62140c5807a2e0c01c8055017e002c0948c3d05ba056c62384d91892017c7dd8f4904b202bc04d8c3f034e310c062874907be2f1c1b18397075608ac61b800d193605e2062c54d00aa04a461e82dd017e00f45c180390016056c62384d91892017c3cb881b10ca09640278c4b09c231443708f31056a137c62780af013630fc30086a9189a19dc2b285692801026e0278c4b0016056c6238055025230f416e803d1706096405f803903e232147f486411f7a218c22d8c4507ee363c700843b1892314405786790dc20a5c35483c509ce310a027c00b02b6311c0228055025230f416e803d1706096405f84d3009e004405882fb187e0314642864108c2026a062c04f02b6311c02284d3002202c418081ec809f056c62384d3008a00f45c18055025230f412c80bf01e207b47298c3f009e190475e8c45005a0314418877f1f02012c0908fdc818b056c62384d3009e190421d83ed018a3124628804501e207b47298c3f0cf2002c00488af08ea168c24c90650462313c0db81bd187230dc0d08184846318546b6404f818a3124628815b188e134c02280f103da394c61f8679025230f40f8800b00aa0b7401e8b8304b200243e787d10fb23dcc417881b052e1a9c1cb86db0a0a126423b85a302de013a078c0c51892017c0ad8c4709a6002c0228055025230f416e803d1706096405f80f1190a08bc32a40f180aa04a461e82dd017e0314624805f007a2e0c01c800b02b6311c12c86411d7a03c46228c4d005a3cbc61a812f026e3ddc61c422f801601540948c3d05ba00f45c18259017e3d541ba8c3483db310c0df8c34818b056c6238d8f0c8204a40ad8c4700aa0314621800b187a0b7405f8edd0a9a41b461a40c582b6311c269800b008a00f45c18055025230f405f8e53187e363c32080c520a6311422f8c4d281a049e61a81c1189d002e0ad8c4703da002c62884c92159002e0ad8c47008a07b462884c9189212ec02a8129187a0b7405f803d1706096400581271886394c7d98edc83db07b46278055025230f416e80bf007a2e0c12c800b024e310c0ad8c47008a319a0f6c055025230f416e80bf007a2e0c12c800b024e310c0ad8c47008a130426784c71896314462483011eb9002e61a84bb02b6311c0228055007a2e0c85f8c5103da313c26084c7189631247ae8d8f00161aec80e8c3883db42fc6288c3502b6311c02a803d20c231140da8c4b18ae003a0dac03d08b62e0a090c121186904a609482fd1886069e1f18054818b03149a58b5a825304a40ad8c46825304a4625804309a605ee00880b082b700f46c04129807a30ca02ac05518810316255850481273fd461c408d808a02c400e843a80ab00f45c1801100aa023461e804302b6024c623864318a201248a34093807a2e0c23387b0811b015400886450c92314462382f52069015602a803d170601147f14055807a2e0c13780c518a2004401e8129011a30f432f80551fce02c461f809305e601743e78c431f0200f45c1846108d231146269061217e3ed4627408d807a2e0c0468fe2829b08041234129807a2e0c02a8fe3007a42ac5c14055802200f45c180af08aa015462340c5802200f45c1804905ea312c05884e117d900f688280d300a600440948c3917d6310401e80c5189605340bd88a0829b2fac6208011025230e40a68e3702f70bcc71a414d988e09345f58c4104ee30ec13a8c3d0022010401e80c518960124628864521621f6441684d109aa312462788a7186900f65f58c4104ea30f4020803d1bbe0bac6258c511dd60ba201ec01117d63104020803d18a2012477585dc807b00445f58c41029a38dc25d8275187a00f413b8c3b049a04a461c864521623e040bd8c7b1ed505ee61e86450d2a017c4a58c87189105365f58c4104ea30f4126812918720b6417a82f305de31446218c3f0c8a06d464284c3099e42fc6258c4f04aa053462641739c163e420adcfe5025b036c8a34127986a06fc60e40f188a6117c88e409b9d7a3112049cb831fc62e0c61a80bf18820bc461e826105ea314432282f318860314625808b027a38f42a68461224e3112047c08d0892311a046c2f1185600445c180559142451a028cbc51f51013e0c58c368093036c5ea400f9706023c04c809b0092004400782f51ff901260218f56801f30e4620909918722e0c0248c3d0976002c3ad804f0bf644fc0079123189213146238567189a056c6ba91ec801f12ec3ad85fb0a9a002c09b808f001238b461b800f072e227c1f08ee506ee0de43c082691add013e5c1882b201a3d92024c08f0132026c6f3400f8eb6026425d85fb227e15342d18fbf113d002e17f8301187a43f462140098032004c0108c3500a2311c0078c3701de))) (q (ReplayFast.packedGroup 6 0xf3c5cf8c588c9319bc4fc46459d7e1862321c33506b105361bf838105fa0532302c2fd049518060b681c9077e3c8450691dc8bbb05b48ee45d78d624f420d3c3bd034d17462908c7c8ad31cfc8b945678afa374a2b2c58908264712273c6230df641d434644df88264842267c00f0cb913061e287508977087c348413b826e04ec5cb44798c4a1cac38644778b06170c7e244518a361214a02854888831cc42f586cb0eb910be45a842d9012215c946839c87db33e46798cc51752338487e8cec87c3305424e8c1287bf31746a743cf80d22e7c69282bd1a690dde013803100662f821b9c10308710dc600f811686cf028c0f0431b83663dfa186c2bd0572378217bc0cb01090bbe13a824685d71cc43b042e997c61d82171c2fd07b10b86268848e85bb028c1ec42ad81da471a14bc5e70c3e0a46269857684df04442a287190a3a147c945836084d319f4825839a84cb0cf49a8929484c7368c80b426198de3c820c2c0e903090976081843c84b71cdc11e83810e321c5c2ba843526350956358837284a34b6455b42458b8e3fbc2d44233877e3a443bc83ea846347f459d422fa26e2d0c89b92b0845b008c15582b105f64482115c485114508a631a808e8443055475941f7803e08820f8c6b10ebd07b628c851d26e906de1909418836b1ad47f641a785060e6a0d0c33d02e6337a0bcc62f086a196a0b9c3af07b9056e19e9286829303ec657412d80420452094c12913ca03e4535412981f603f44e5412780ce010c17f92388243019c26d80b081e303c46618145176d03c609a813d174d031e0638d23027a2f62063c14b02722eea062c7110e320dfa05fcbb108b63082050cb5716b2469a04dd3c10d1502665c6899d0161025e3c287ed113613ac18d4093a7b62eb2048c59f0a89023e242869080bf0094749929280ab12cc028c4b7009f033c7b6403d8e8600b638f92c6805747f43a6400f8e2e1c3c1be400da23e05040a78148801702b40149324801325f41e38982800f0bd4373832c800b1b3c36b84dd0d21000e23f86528003000c01e8b83018e31040008fe2800700f4860400180020b7c62182db187e0b8462882dd187a025c61a800b0166029404f803d1706002432b8e9706ee0de4931813d0a9a35bc7f5877a800330d400580b3007a2e0c0008099000a000c0278ee2800b0154620803d170609640028c3c8007000401e8055001603740038c491872003c6238c35170600ac61e80030ef63d447a58edd1b1e15343208e6f113d001e61a803d0992131c0064003987200ac61e8c35007a2e0c09b8055001603746208001001e311c059804b000e000c6228ebd224e19042a693d91dca227a015c05518820144000800f188e00b461d81f71d9e00ac628402d986a00f45c1813700aa3104028800b0166028c99a877b0fb6017c61f83e7005a310a02fc7830ee61dec411805518820144000800f188e002c0598e8f1d2e190462886df06360f9c15a8c4325763bec3a486770d49001602a8c41000200f45c1800517ed01560008099186a002c059803d1706036c625804f809e3d5a028c001013230d400580b3014a028c04f803d17060d8c0288c3d06ce00041b18051187a0154272800b014200f470f80dc80ab30d4005803d1706312c77180db1872227462040518016013c3db8c4a809f003c623803d170613042618c4f18a2195c0b9402b8016130c7718bde801f30d4005803d097e13342658c4b1dc60036628800f189d00160fb800b014600f45c1824d048e00141368c40800b002c05180db215e312c62884bf0cae311a000c00b0142027c01e8b83001200040028c3d001a00ac1bb837904d209946208c3b0136023c622402b849a00f45c18f2d1845003661a803d170604f4006802a805b07bc7ec402b8002001461e804f001602cc01e8b8300723cbc016802b00be3112027c00900ba016c61f8c3703fe0142002c03d170630d409e82510002013c002800d801630d40d98c391dc60704627803d1706116c6228cbb08ca311c8308c4c800b00346208251186a002c05980a5007a2e0c01c8f6b1e5e43cc7c080050a9a08b4214864121bd013e61a800b016600f45c1805d00b6024461f8c37221a3d0a006cc35001602cc01e8b8301ae30e40d98de6800300040638c408003013c01e8b830002098c12c80c5187607dc61e4001801602cc01e8b83007230d462181bf00023dac7c08f5910de1dec0528007188a015461e83751eaa03c405f8641001a113c1868c470a9a10b202acc35188606fc01e8b830072002c059800110de1dec0038c4500aa00ac02fcc3b03ee002c050809f007a2e0c004802507ee3f8a02acc35188606fc01e8b830072002c05980010edd001e01e8b83005a024a000c04f188630d400580a1007a2e0c004805d00be00040038c3f1892015461d81f9265a311406280930ef63d4409e837081e30dd411540c58016028c01e8b83049a09641228c3c8127002c059803d1706116c0258ee301250156621803d170630d409e803d1706001c61a81bf001602cc1b580f0809f310c00580a10012015461e804f00ba017c61f8c4903fe03149968c4481e304947a09334818f002c01e812d17050316005803d1706031462080db08b6312a062c00b036a3b8c81740bf8016312c77180db1d95013e61a81bf007a2e0c1b1804f0ed2) (q (ReplayFast.packedGroup 6 0x59c91982e71e2e17046d48165095a22943de8be1039e1d32256c3b507620ee4944873f22ea47ec5f042e7876a0ec40ead2d92511059e1da814d0e760db20a6c3b1077212bc29083b509b216e42e08167029a45d45038b3b15ba073c3a292e72101071e07c8994829b059c1d883b9095e0ed48e583b1076a0ee426c90170a4216e40b384af0b2628140a6928882cf148426c85b90bda170480b83b1077212bc9c583b5056a071c0ea857b140a35d42a180f507f20b9c256810916b2053440e820125b248bc3798a5d02ce2a5a379c1cf07620f6c2e083b50e523c5c8fb8b6b1706054413c4167839e1cfc390838713ca2054789924b120a24241c78167098512b62bd8d7501ea2f2c25686e194c20e444c444ad895a163c4bc44ad878a073c39f872113ca0e4440a924b1e260e3c02d8167119e130a173c4af140a29fc1c38aa7253205366ba85210a860fe49c592fb268612bc0849129029907560e3873f0a4216e42e0901707620ee41da8bdb078a0b9c256854307f207544418f1716b221a439487250dc227d455387e116611b864ed87e113f912b629085b90b820f14173859303a90b9e37987211e1a29fc3e589d283ab1cfc0ea929914fd07564418869210227d44e441c78a4216e41da83b1077212bc15a85a30b82071c2bd8a0522ea1cfc44c8f790a424e2c0ea84ad13d24c4455f8a6f24960b9c9e544ad87620ed41dc8521271612bc2e085a3038e15ec502858903a90b9e34a805b22ea073c0b38f130fa2139418286e10dde2f544aa824d098507568ba873f110622d48ae8aa715920f1478b89370e4a096c59841c7a2ea1cfc44c8f7917b62fc41e2924b1e2e1bf437f839b05ce071c57c8a7f241e27da0e3c05b110621a484089f521aa071c0ea88dd13d21e4c6578f3f095913661dc83b109b2368c2e08165095e0ed45e98a0716762a4456e81cf0e421d1484088a50af61ef46ba874d16112f4e1d883b909b2060c00985c102ca12bc290938b076a1cfc5fa8a6117b60e1c1c7857b152e285c12d8bd297eb0f145f886f30df23c347d5934497e30f1439f88991e2e3de437f934497db27244fb4bdb9592277c53081cf17b52fae9a4934489b3148426c83b907620c2e84b857917120c2a5f0ca5d152229845efd063112126461df91dc89b314842db83b9076215e426c804508d612bc9c583b517121c6c3118be118fa2f7c56b8a8b212e02745db91d325121c3434c899097c706fc71e4be1a40e18b46c74bdf8a4216dc1d883b9095e31f456b8bdf03ff0ed4919908f03fe47da5efc721245a225c4528877109215948bd44af8bde1ccc25782e897bb4f84434871f081e13a42c492110c1e06542544bdb8e4242025ecc1cf21012f568e68a8e97a72e240a64bcb93a60e444b34bc5944e2eee1c78a82976f0c9c3754aad96622ccc5928b3a93bb1c5c0a6464d89f21bc2257c5210bde40ec55684af0b6e13743268d2a92c34bac53040fd976e277407e8960976f040407c89848ae3097c2f08570976317844ec4bad870e2982257c5210bde41f2185c2e5070107fe18583b907622274290938b076a164c8288b590a8626742b88015043212bc2f78b8305ae07fc14c93a304f12e7e6fe9428829b0e041bf936d02992e0e18e832317152d66290938b0b2641444ce88a90052435a5abcb37039e280a2b8c5210ae12d2629c8cb90c852ca61da92da955b148489e8b8923cd2a4e0c1934e94d72a4c5564a058052434a4f2d16b13972834498499da69e17848e8498382ca334a4bec6b1207524c61e293ca924726bc1c88a82920717cc77348d78e2e1c4c38c820522d222e432e40ef81de06222afc5130ba6157a458c5cb1ce522be951872f156d22b68fe8b2a9153042401241d78362075a06cc0d9201d229e2bf916491431c9c481489d890250aa437c05d27f11fb63f68f228d5b036c35642ef85e20bba0bcc73702f1001e06d800690c718b49fd483f8c624f4a41ac1fd044920c62c993f6905b1cdc82d44ad831e12b2411c749257d206e399941e8103033c0404819803a3dea40bc71f107d2056390903e8fe70d241c044c3898649fa3f6c8d725091f861a38bd28fbf0fdc20085488fb73b7489384b489c31a2c34884e1229d075e05b81d68fb306e49ea47d78b6a3b6a232c711228902fe05f8bb108a6112c2228c14817f02fc232845f08ae307a232ce6908ca304205fc0bf1cd50b8e1718f228fab0e9c7d747d18e8a40fa304c11120a1169e3048f2b0b4d1f3e2e58f948f9736cc4fa47b789de183a3c6c5cb0f191ece2f881ac8f63090410447a181f633fa3cbc71f195d1e4638f90288f1b0f3478b478b8b2e3c3a3c1c16d25491dfe76e84b282931c7c0a446458b2e19123bdc1db0c391de669e90450fb9191628c86450a851dce55484f903be2d943ae87630dde1cd417983d9155213e41d880ff096a032c851476f882e143c07d908a817f02fc73d476d8a3641723b4c35f02391d3608081968e972ca40b68a048e1b2a3c36fc38715691b1e3638b490d422d32363c6990d362d1a34bcb4b16a21a5c5a746ad89ae44aa355c7370ae91aa605885f10d8e16ec2db81a90e221c548dc87651bfe1a4a353c0731d3e0b12352c6c10ca51a8e39a83808d1318b431882b28cfb1214a028529022d198e348868b05f61b5a32dd4150de1195630b8f82879f) (ReplayFast.packedGroup 6 0x35740f789d50fb104de0138595017a3bc49f1812f0bfe05342a683e31cce06f46a485771da21f6408587ab1cbe2194098c5a5098e176a094cd610b4a4a0208cc2190049042e7ae83ff1dde0a6c34686c50419016e02d85a5098e49dc7e38039177103ae08d815c81c70f6c71c40bd8c2a179c2f48059004e16541dc83b502ba058402080d50236006401080eb0162030c1d883db076a02f48fb40c38e763ce45c740bd863a38e202cc02707720ed41d885950f3e191430a90731b4604244f38519025e15340b08eb9049a016468b8d710366038c2b68ebd0c8202f46bd8be306de362c061864681c720c41ed809787ca362a02cc5950f3e41cc32289e70c2a058475c80810212146409780591902318c04b883107b60f946524097849a15342b68ebd0c8202f46498be30fa6030c65240598b2a1e7c75c824d20e6010432286150212279c28c812f0bfe153404b856d1d7a190405e80e300b20dec12d80fd814e0f72071c7d90f523d6479d87c503ae36ac1b487d31b7e030e16c83dc817b0804172823d069d025e2ca86450c2a279c09785ff0a9a20c41ed80590fb23d643e281d703aa36fa02cc3db1a920f946904035816a3322013c14d0a9a0ee41da83b1056a098c0e38749006a41cc3cf811521da04b400f801901be03ac074809716d2345c02c84d91d66020406185c1179231c46b88137017a009c44f8ee50f02012c5f8838880b300ec3cf85190c3218846cd85e706ce042c3d783dd1f3a02cc0688c711b1636145e482df037e009c0738d952152126402c912d097e367c6c8809d0875025e1dc82b5076a053413182e7006a41cc876809706ce071c3a48115018618642f387af07620f74094801f025a006408580d11f3a016c07585190bfe196c071811901fa1eb411783b111c61a24a0841198dae046435540e381661d242a6846b01c64e446c186d70d0a238a071c0e31966119c5cb40e381c618ac2338e6105be391207ece4318523a0c73f826d0072130a071c12901fa12f40714129837606e46a440e39abe30bc74281b90992038a08cc09d0dad03f602d80e3185e2ee4600849d00761b8c27840e380b600e40138f6b01ce3d646af8e61078e1f92061ceb709b1025e839811501d6037c00c879f0a3215343108eb11d66020404b8ebd013a22cc24c8e9905b2030c6908dd517ae320401d81b911ba421a061c05b032206c46318cb1196e2e5c09d84c9017a38aa04bd383043900d61d8814d0772061c1da811d038e1d2417382630a9a00d41ed930f07ba2f1c179836303c20b641808621023e0464347809701fa038c0b6818f025226846d78ddb0cf2375204bcce119aa33146798d0d1a0e016c0d880e5018613247be4035876205341dc825f030e179c1da811d038e1d2417382630a9a0ad401a862103c202cc06880cb01ae35ac0e68cd5198a33cc6848ba9000204c416f8ced06ea09643f28f51012d07361e280fd839a03f44b8413199aa33146798d09175200040dd803b05be009c0738d07026244b402c889b1a1a12fc3c48d011eb226641ff87b48263126425090a919fd039e24e881c806b0ec40a683b9030e0ed408e854d1d6e047c0308119059a0b541698081019e0fb405882d9006a0bfc347813119c2335467c8cc51a1a339c6838cf1007607bc073413181c6063c6df8dd51b5e376c1cc8679039a261a071cd711a2e36546c28d9f026233ba01ac3e7006a35c468b8d8b1afe35dc6c28d7b0262093c14a403580b6063c0718d211b7e37546d28db51b9236ac01d83f1006a0dd412787c087cf338467c83e719e50fb608e8041008622fc1f641cd81f203ec52f41c784c60ee40b385ab05ce098c0a6854d07720ed41d885e9030e1e4c31088cf0f9607244d2816d039a1e7c08e81c719a907360e68eb301022f2408f8c71004e045406f8d17113e3b943c0838f00951f2e46782630f260ec40a683b9030e17a42d582e70f9635c2467c3b10bd2233c2d548dd898a13246e78ddb013a3af23c9c14d076217a41dc85ab05ce098c0f080d70f26233e1c8898a903b12f402c47938bd20d9c1ee81870f26362c3e5c16d24cd1e4e933816d0de70f8c6c245ab85ce098c0a6854d07720ed41d8825f0b8217a42f3818714f624044bd8a6311fe23f40e48f0902da29c46b8907306ce18540f0811501ea3e741ee8d9b0166037c3008f211a2e36146c587b905be0f0c42a8f7d097a16aa12fc26304bd17b63378a0289b3146475f8542895b06ac06c901a861707149b3426387720ed45e58263076a16448ba814d07720ec418584d912ea25cc2569117082625da26cca6f14c207247848a7886170e440ff8993134626246fc833502da21047bc934484c716440a683b507620b9c18584d9020217b439985e90ec20ef41c889a304c626222f6c9b915ba4ea459544d98722264a185c30b14dd12b63a18ca28617298453c93a912f10b9e1dc83b51795098e6fc833502da340c420425f8772059e9f181e10c3505361dc83b1029a4d3c2f08521076a059c2ca908f0e760c2a0ffc1ff283603ec07c8a6e83ff264c4b3810112f1059e1d8814d07724d3c2f0825f0a4215cc4ce86190c363bc42bb873712ae0ffc1b38eb502bd05360b3852d07620ee40a6873b0a420ed4847859320a2150c13183f903fe10720b3c14d0e761c8c1d883b9095e0ed48ba92890e7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec0008377039a0f0c1e08039174e2e845d28b9b097a22aa01cc57b007204fc09980e7198507365d1813f197905ee0a68027012e0ed41dc80bb018a02042bd862109fe3d340bd41c792d205b44d2417b823a15ec006896702da268a05dc097004e15ec1dc83b5076202ec021817b09ee4bbc00cc7a7003105ee04b80270af6186431085e703be06b40e6812905fe1bba05dc0970e76009c2bd83b9076202ec0d6817b0bd21e9c0df837a835b025c39d80270af60ee42bb85750bd21e9c0e340c5804e15ec1d881ad0aee17a4061c73b0aea031406183dc839b0c9417890a0838f0ec406281bf87ba0bcc8f541ad812e1cec013857b008a05ec0d686210022196a0dec0270af605d475d879e83730c041ee41ad876205341dc80270af61cec04b817b030e01141da861509fe3af43cf820d026200647a681ad199e117c5ce41ad87720ed40ff4129804e15ec39d809702f617a40ba83b107ba06b40948620835b13fc046417b8c3215cc291820c82eb134c79341378e760f742f481ad25dd04a6013857b012e020439d83b9076a34f40628cdf26e2330410083310b82179c3d38247064a1bbc0468d8f0d2a4bfc0ef869105064b5c0ba4097804e15ec09b80970f3e191441883f70bce10ec09b80971062009c2bd879f07ee41cc084873b21ae14643f08011004903960b68af7020229e205dc0e50bd20ed41dc83b1004e15ec05d8018812f0ec409b80270af603942f480bb07720ed404b801881d731dc470401981d600641a48128812f039409b81df0762009c2bd85e90176179c00880b10186025c21a822e81cb0ec4013857b0c324f8c77885771eb6134c072817b025106ce53c8f2113a505ee0539362826f009c2bd83b9076a04dc0b381758bd2472a09dc3b9076a05d42f4896b132a27ac07c8a70826f0ed41dc814d004e020409b81ff027505d61dc80270af6059a09dc081076a0ee40a68027026e15ec09d85c102cd04ee09d83911326259c4d1816d0a2223c449841378e7615ec28c907301ea15cc2e0813702761c841c889a312ce05b45f8413b92f22f2c0e48a79078a05b479087b91d2a3de45f5413793ce472a098c0210235030e39d80c2816b0ee47c54081804e15ec1dc83b50762245c37080b50102004c02093bc8103009c2bd83b1076a1b8409883b9122e02d439d81290e323d6c2ba85e90bce02c4040815f012e10d4029823906f61fc45db822e8263077c31080d502c104a666f928705fa0f7425687dc816b1cec28c907313ce1e7c86b8109016a44a44ee40b5a5e2426c08a80b525f5042e99190e6816b0fdc418404b8d8a194a01bc16d0a2223c48ee40278762009c2ca80370356012c05d80b4817b3b04993857481771cec0218045015615d41ee8719220102d60138595006e186431081ab0bce077c02580b501021cec0af80bb017a030e2ba80c505fa119205ec097086a014c11c831d06f60c04377822e8177077c0bd40b58e76077c2ca879f21ae20c41fb817b012f029c97d80c281030ec41dc83b501020f7417e92870692046a040c3b9076a4dc4978811a80b7040455f404b829a0ee41da83b12502012c4b0816d245d01661c389d28097009c2ca83b1010205341dc81871b16012c16786f28097009c2ca83b1029a0ee40c380811b16012c63882d30de5012e0138595076202040a683b9030e362c6bb83b5006e366c8fb824d250218642e08621025e153405d8031007a48cc83981511792345c025836b037e42e201bc3b1029a0ee40138187076a016401b805b0b2a025c3d380b5208e34f40ea8d8a812f165481e8d711f5e025a05ac7a71eb63b4494392f122924ef202dc037076205341dc8027030e165409785ff0a9a361402d83631a2e0f8c1f48d8b1ae2077c3d38ef11b3a15dc7ad8ed103824a1c085812b05fa36543d583dd098e219469d405b804e165401b83b1029a0ee40c3805b1b090206708904680b70f8c1f48d8b1ae21e9c8234037825200dc0138595017a3bc49f1812f0bfe05342a682b50aee3b44085808105920b4c167813705b20c7405a8eb900b502d609d8e5e80b705943cd81cd038e07bc09887d91ac2318c5dc80b500b504c63d187ab1ee6219414781311ccd04de2ca857709a63bc40bd4129806e009c2ca80bd1de24f8c09785ff029a15341d890470aee3b4466084d30216394c34880811f5e0bcc3ee85510dce3a7419740819c8e390c0d98d3e806f009c2ca80bd1de2186c9f1816500b204bc2ff814d0a9a0ec409b85771da20204269810b1d02357472981bd0fb238bc3d487ab1e762194823836302520f7417e83011c1a00dc8378e8306261a842ef412989a60396008877881033bc4097814d0a9a0ed47ad857709a6394c0e680811ac206f42d284c70262217c4308f4910de2ee40a88cc50252429c9438c6305fa1eba040c54d025e3bc42bb84d31ca6073416d8ed108d61a440a683b9076a0ad40dc87d90f461eac7728f730f922194098808101ca3f1c43780b9186232d40a8805305aa342c1268f3d038d039626484711d0e0a4c06c816d11b502063ec87a31e9206e407281750102132474380d900322474479811b0202342a040c7d90f4620bc77281b905b63f1c43780b9186232d48988081093239d41f88472839b38cc69c81b3837a06ca0e3cdf71a5a06ce2d284c70eea1f6209dce2f1be6) (ReplayFast.packedGroup 6 0x13942778add07ae07ac25a84b91db21ac440d80e68167009c01781010165032e1d8814d005e073c01381010e9a1eec42287b910aa3de41c380cb077a03e4128812b1bf248dc2bd85c126f904ae56289e5165503e61d8814d005e073c01381010e9a1efc3dd88450f723de406583bd10e21ccc3b085c10b1227d2065d3cb158a02ce2c48df8804f073c0a6802f0e420ed41d880f9004e2bdc55f874302da0e4491980b320c64f2a059c3b1077205344c981870e760d8c55f8921123e09342a683bd07c60f0c988837b161208e43af876109c602c40598323009a35a46888bc1019604ac6348ee5209d009e07c814d005e00b41da817b034e0e44013816d2501009e28c802701ea27941c38ab713021ccc2c98543027615d20d3c17b00320ee40a6802f005a0ec439d8ff303ca061c1c889a31362069c07a8d130a9a06ae33489cc834f05b446888d3039e23ac4f287b913723de49e583bd07c61d7c3b08d6909c60c8c18e80b082f700bc01683b507620e1c3708ff3152d04de0e789f51af217043b08adc81f300b41da8b2920fe3fcc8fb40e58826205a061c1cb0b163c2205cc16d132101e638e939c805f05341da83b90762274c53c8a6102da00bc03c802d076a2a240a6801907720ec453089d314fe073c53c816d005e02e454780c3151618a447d88f710d222d43068b2509ca2a44399881b01ca0ef43af869516ca4a7446c8a6881cb0ed41d883b9029a006401780b9151e00b45448a6113a629fc0e78a7902da030c54588b5164a2a4440d873310d21834272881f0c5223ec47b83eb060a1bbc34a86bf253a29a4464807d177d030e53c8a7f018610b440f8869116a0fac306830509ca1bbc34a86b125da2a42061c3bd078a095454840b993a629fc0e780b910d213bc30640b994c2274c53c816d00f3215c2d486f7273900be1da802d005e016e8a58a8e805f0ed400c85c1029a29e453f85c715221ccc3b083bd0772274c0e7802d151200bc40f83eb0eba1a542e485c5076229840b6874311f223d415a86db0d622a2c314805b049a474c45290430f7a0b6c44280b91e61016e1358a0a805f0ed41d88a610772274c0b68809073a1be49ce402d803205341da83b10e6e05ec02d8a7f14f229840e7816d005a17042e285c90b8e2a443b0909f0eba0ef434a86c1151600bc3e883eb0df24f1440f402f876a2a3c1d88a6102da1d0c0e788f911ea0ad418c83071f76474c5418787114a098402387bd08de22140178078805b0ed41d8805b14c205ec0a68a7902da006453f83b9005a030c4bc842d10d2163c4fa40c394f205b453f81cf01ca29bc8ff80c281cb23ec47b9051026603d452e81b3141a2642016ca6114f205b43a18a7f039e23ec47b83bf14ba061c0168a6f026607945b1908104c215ec9fe403d8a2205b43a2803d195e180c130405b8762016c97583b100b6245c48a80e5076a04cc370405b81ca053402d893512660e448fc81331345016e0bd801900b6039407c893912760e1c55381332531039602d8019029a05ec1da80e5026e2c7457c9203245a24dc0b6823d165a0dec1de81a681f3073c3a280f8834f104c9e58c910a6d04de072838f00b605340d391f915ee288c58f84130b1219bc5a48137164d069e0bd81cf01ca1d1402d80f98e420982072c019029a0ec45648ac5157e2b34209867080b71c841dc814d02f60ed41d880f5020203e402d80e5066a1d141da802725b608f41bd83bd1b3103e60bd801901ea040407c81a7039e1c841dc814d0c820ed41d882b50a3241440f289a313121d0c19a816d211e0e3c1ab907f030e358c11e82cb135e35946b388950c4e3e920d3caf920a226aa0bdc3b5077205ec4e9838f0e6e238446f89bf047a4322099c5190fc204ca0bdc3b50772274c1dc91fa82771ccc1fb8903087504de105942c826714648288593106222a4094c3f70a85039e1fc8fc0818b004c0208ec902b205842c9811a818748dc8c589f481771f2410a40818d8242940d39410807313bc8b84027a11e41449194019829a0ee41da83b1003200e4040802701ea41cc8ba8053158e0e1c5488a7913a602d60b68bde804f00e404083b1004e15ec00c8053029a0ee41da8387152229e44e9816d1122203c40887bd117a06cc185915c810300e41d883b51759016e530805b13bd00e61da801907620ee40a68027152e014c94483c50102170452e89db154a05b401c8930810315ec30d81c5010203d4839809794ba276c08092328103297494089db02da272c79040538e6617a41744039901e204442e88bd23ae16a200cc3b1012e00e49569303004e15ec04b8039010213fc27b801900a602d4660861502b902d605a80b10d762eda029c09700724ab404084ff09ee009c2bd873b029a0ee402980b50e2a059c0588f2904861aec33240b5876a4dda029c09701020064013857b007213fc74e805302bd006605a83b9076a0064292811a803302041da83b9016a0474013857b0762006466040b5812e020427c873b004e15ec3cf88b304390206013857b012e00e41d881ab037e0dec06186570dd100e639d8039037a087201cc3b10772009c2bd809702f602ec1b381371a7a0ed408e80c501021cec0a6854d056a059c0d681e1016a17042f387a7025202cc06580d7070a1bbc19887171b1e3aec34a86d90d220a0c16592d7038e)) (q (ReplayFast.packedGroup 6 0x76c86588df12663c840b68c250f71002e0208015072223440b081c502be03d41c788e70086473c1bd83bd06c6011400993030016256c861935b03b6208c4a48929023610a400b80291e1a3e8c2ab8d2e8053010c02088bd10420fac182827e802f256c0e28391077a011402180411842381c00b8f0d1cfa22d445b88bd0c2a1fdc42888211cf6438c1f580c104a60d6200bc0451aae010c70380411842256c2e085d90ba63f2c4998e410faa44ba00ac043239e0dec1de93bb08ca00542bd80172606430c1a283810e461cec01488f7072223444ad89491252165c214891f018a134c4208e95109a3c347d1855f0b821a54350893312a20a842dc8df10d19134e287857b0a69005e47b80430e6a0e041988dc727763c140208017071e0e4447388d1122a1d1405684d30b2e24a448f850f018a4dd413e894904160d643ff84791285031602080f5020205640ed88de815b371c48a839111a2010c39a838106620dec1de93bb08ca3c140558045002a02b469580c50eb60ee415588ed0d1a07cc4a844d9808a010c4f98d4286df010c0208be706de2eba269c04308ca01149ad8d2b0bd24c0a264c139179d131e373827e898718b436091b6897f0dac6a444bd82da300a256c5f1225d11c6238866d08e719cc59e4471944e19a4514442d8d161a4417d93ce87e313d427e8b8a87db0f4c0f843e78cde2b621efcb3f0cde2d321e1c06301610f063f582be8753111c489425584aa31aa139c273198d0e762d884db264d0616031832f03090e660b6927487131a6437a431586120c5452c43858e3a1c7c57e43779d2615221bad25927090dae1b5855b0aae395a1b5ce590ab2399a1b4caa3071628821a7c18701e50cbe38d83198a52149c012431395560e2c513430b956a0efc56c4307877e277a173c9bf0716276a172c40526a10b7e62e83df18be12846ad42db8ebe17f2167ca2d06222822165c53f1da503663b0861b01b2186206ec04d03be0372164c4ff0ddd0a7e0f58762852b26dc1c88a8e85271cfc3a28adc851f10a42ae426d8b3e3862131c23504f1097e09e81351745096665e8145175d09561f283bd07c61f3466c424fa1ee0eb2123cea31e6a0df210ec52901e508560329150841b0ea45c441ff8c6618d445441d58a1648fc63e41cd81fe2dca085c10b1da1071e2908572837b15fc58d41b38bc616ea0d3c6c70d2d053627c86f1096a0334040413b8aa6155c6a1412b8e261c5c32e40819eda12d202cc3250dd5009e1dc802713d200644f6857f0a1e0ec44ef8745204e0ee401389e9082627e2016c57f2355009e1dc8059004e0ed401685430b2e2f2a016c3b9005a280c09583b513a60ec44ef801913da146c28e89f9010204ec073408193c627bc19a87450e4227fc040889882774d2c9f582c9231101661dc83b513a601648f740818a26215482a85c10ba6281c84f918513f901661dc83b113be1d141da89d30e4222641dc801913da0534289813b076a274c1d889df066a1d143908f7900b2188c31687710e5627f202cc3b9004e04ac0a685a3034e01644ed801913da144c09d83b513a60ec44ef83350e8a1a44141839b078a281c04089fd0e56420c4fc41a7a7863ac485486190c3a0294883405987720ed402c414d876a0ee401389ef029a42245e5414d877227bc28d813b004e237c47083b113be0ed44e9801913da03d41c389db034e05343fa86431796082c084942907f24cb497d81ad853e18d49b741a7877a0f14503817b8e6a17943b0414d9ef23a5428d93cb02ca432c8978a070b821c9c786413b87720ed44e991fb077227fc09d83b513a60ec44ef83350e8a1c8400c89ed02f6008428e83f9285227bc289814d140e1c9c753414d877204ac4f1813b08de0ed400c89ed0a26069c33d869513a61c8439a814d0eb9069e1da83b913a60ec44ef87450e4228420bdc12b083905362e08eac8277189c4fc4137809a09e2095c3b9004e0ed44e9838f137e03e43248a0281f30c9432640b386e61992013c3b9076a274c1d889df0e8a1c843a383b913f2009c50180b301cf19a44fe40cb8b06144c2e19022804f0ee44fc8027077227dc1da89d30762277c19a8745003227b406580e713fa1cac84140cb93a61c8427780ca81cf20441dc801913da0ec44ef89f7076a274c3908745110622d42608a0701ce224c0138335110e13bc72e85551e25039e1da83b913a60ec44ef83350c46189c4ff80810d821a3486289da819739742a78f12805f0d240794027805e009a059c3b9076a274c8f783b913ee23841d889df003227b419287ed0de2281c27285830e4e0f143e7402f877227dc1d889df0e8a0ed44e98721003227b444c8e95005a280c47083e50ea21fb4503402d87721922013c3b913fa0ee433489f880330ee41da802d005e009c00c89e9070e2f2c7f989da80330ec41dc802713be1d1400c89f7029a27bc01787210a22224c422920113f1009e00c814d005e00b41d8802715922c740b68391245a26ac39d8ff315f2480c08080b31016203c42287bd10ba14dc5a987ef0816127c034846b096e2ba2059c16d279624c41de83e516761d8479085c124a61ee2013c14d004e00b45908669163d009e0658165005e009c08081cf07620ad40b680b31096210c3df8869033a0e1c0348a970e76162430592250c1e35e409b85c11572) (q (ReplayFast.packedGroup 6 0x926124827e93530a0413f937b0da1269611b90b4902f105c40b47078e0e18fa4d0cedf1ecd26762e085b2932b17944ca4999a54218723a5c74b15b526561068760904b20948748c1108b2307a4c5c5930a3203043b99050930f4efc45a418b831625e62f282e8911f1bac447897892f70cec1d049798dd2449c32f49779ed2014a4bac0a325f125ce00887ec92e3028c11d92b292d71bdc15649698dee197221bc6b9086e197a04cc9570e6a165c04c4559977a19ec2ac49658646013414049618e9a4d7a4add2d5022d156600886e90ab21baa480c81b1201247e292891e92af0f5c35f90a492ab18342a14951863216da4a4c1530c31250e250861c92731dcc9cf493389c62a32494c6f106523ee4058485b8022216a082c093132e32d46188d61020a367248fc73b270d24764b281c9039e26a20aec15f02ba01340f34915920a12e2489c9050de1241e26d8080920b13f427a80b092073bfc96a49018d2e1d3447fc4ff0de1005e1d9801691fb143c90e48fb878a478247bc46f146123ce4e284f9139e05322b6c0110ad923c608087968adb1ac42b648ed89fa1bc2473ceff25e1237e92f808091bb0f9430547cd8e8a1f3246dd12f09b6233a46cc2070d1d23466a29331225d233e28d9404917f183438d48ab935a02c2454c6af0dd1227e28d871a91370f5c058489587a202c2294c5270a5212440c185ba910f1ae435d80b090e318342a2854308321dca437c6310e2a18bc3b9854490cb2d9c05848618baa12ca42fd3e30161216e27f80b09057004432dc4f913b2196c672481d883a1e7a095c23d250e0dec861812b0d6e1aec1ee4819847a1ce435b909f101f197432f862f20e12036087805e9017146c82647c3809a20ca0c4c7c3058903a607481888fef0fdc9b047f58e7e4822009c50f00251fc60ef86dc8fdf17a406c47e5821a00920a4c50f0291133e39c823d0fe6099217ac73905e60bd426747e182fa0872365c6cd0d9602c23ecc31904c91f4e39f874116811f363a08aca8f970f143e4c5cb1b750ab615691588a47148c37a442f879a4e4c2e3816d085d09be2cb826e8f8b16443cf41c78bc2071a3e0c48d0d151eee2e08aa88f73171c78b47b5822242223d7d1a3267d139e14184e68d8b1b0c36280b087430a241d047ad840a0ac23d5c1cf014301cc0504787a13e1e1c79146818bea0ba2161c6271016203443a87e9110218fc161849f0d0116b643e8d0e873b05b4289839c874311bc289816d074216b23d4d0610cbd1a962cf8d74873b216c687436f83e21d741ce836e8b531b0431686a50e6216a23cdc10d0f27146437a40d981b21d723c5c11119ed1e2607980248f0f3a341ec42a18bde0a823bcc31d064602c22f9c0a303cd128605281e08937441c0f342df8be602c2056c2df027a02b45ca849b09422e4a3bac3d7274d16ce70c8b72896309f44dd827a83db1c540f640b38e2a1c640594017a6aa1e2c087859703b6152c310861b096216cc00b4085819a02121bbc0731901002e0058376842b002c10a43c380160f0a0c2c00b03090cbe005832e8633002c18c40d9801603621bac00b06e907fe00581fe8267002c0994119801604623b9c00b1151138600584e08ee3002c3b9465b8016196a3a6c00b13ad12ee00584ba84df002c137412180160482156c00b05591be60058b708def002c89446f580164a5a12dc00b04b51bce005931884cb002c1324099801602620dac00b03691b8e0058f5c8dc3002c6b940498016012236ec00b2089017e005805e8d8f002c5df46ab80164c6a354c00b17151a5e00594208d13002c4ab467b80162d920ecc00b03b119c6005932c8cdb002c982465780163a62324c00b25f5191e005928a869b002c1a6464580163f9a320c00b103118e600587ae83bb002c0ee462b801620aa307c00b1dad02c600580b0804b002c012460d80163a4a2abc5570d210f861a283d319bd0c9e2f28c7c8537179486592cb0b7508ae00586b1202a121411583e105f20a6c1938f0b0d510be6358848504564384103870f05f207c21f0c00b015e02941f046038d623e9c3ae87110e1e1cd42dc8dff10cd177e005873516dd176e35885e509a615447d387110e6a219c6ff90ca8bb30cec313828904d106a60d485ba8b930cac37545c58e261c5c1a081f11dfa219a159c2b311720be43af45b189f22764310878f259116ae316938e8b533b749c74575883e12ca1cec2f9040e0e749b9436f91460dbc433456d81c21564374455d80161ac437480e1202a44d43458dd70e1e07c22acc00b0e6a42946eb875c8aaf0e7438d45558dba128a1cec711264e0e74616450ba332409a1f8c00b18fa12149f6850b09fa0fc40da82a70d1d0eae0058ceb030212141d584ba8aa7121404793c90b7515462f287150e1e16dc34184d28a9f1c6c10fc00b043d13c600585e520ae036426944d98b2635d2269c5e50eb90f8624586a886df18cc7fd436b8b3a0a86399909684af1b0484e42538bca186a062c7431d55030620c8542815b0f845c840ab8a1e1e5a022c5110291010e2248dcc80831c642a44029877e31aa00bcd89035d00561b58d4a802718e4813400b8026002c0558907075e0f6448a83bf09b211541b74013a766002e47b80150086473c1bd83bd08ca01041c888d102be058407a81c50016371c056891504ae) (ReplayFast.packedGroup 6 0x19a47b38b4693c31cfc3a28b5f13c22aec0398a3e9793108c2808e891c9a3884521cbc918ae31645214bd58d222f543454c59881e104c5754c578822104c56f4c51a10a2cfa627cac126a62922626cacd03e6294246ac8d51489312e338842c96f708c42fb8b7b1b1a33ec653819313da281c8f089ee98932ac461b9429090e456a075c77d01d5311e02692fc82932c6c5848149140d31169519040988726cc4c489b712de37b44dc4b6b83ca2daa61ec38d156d30be0e48c34981b31ac61a4b6b8e3a258c5b54bb18e2a015c3064baf843e1abc8ef4bad80ae06d45e940c787b63194063491996962cc42e58b12922311342238e4c921f0e3454e490d987a30ba46acb0303e62afa466ce4f08c23032465cc6b12cd231e05688c5987e278a0a0c3db073a2eac09ec1411a9204f460641418282053c5d748c187b62eac5f580f184be03c45d68bae80e32ec403840c7815207942fc88c114d6031c4868911121e2462460c8c5119a235446388c1085e232a5bcce19119d2b4e8f6896f131226044d98b7915a500264c48981067600244b78989135e26cc620c71d03e530fe55c8a9d0c022b8a61ecc35187a110c7e18ca0987b36e409c8d42985f351c09c8dbc979b028c1254a6b94d6052c09c8bae94d7346c09e8bcc867f0cfc336822d185d26b64d6866914d510ee21d8e011b1e02bc46c4c3ba69618b49f586af192930e6983868a813719c4983809a986f0084615409387b6161c2cf80930012265a61ac38d13b530ce60684491cad265e2fb89971ccd2f8621f932b17c10e764d989671336268c4c489af131a0e744b74c31946e1e5a3b7ca590ede26da5d0cba115f92b163a18745158930be38b8c270cd930b659985cb16290a1e44e828700491b16362865e800b0aac0024c2b891a50a23b7caf1160e280c5a1876f162d305e9f48c16806f2c1c55a8a03164e00dc56c4c29958e484457a8b0913d22bdc4ea8abe8daf18cc5e98ee10dad309e2418690984b199c4d74c2393622c042c58b30808b27f44d88b01008a2c8260bcb211bf22c02567c745159d22b660b8b448187280c5838b2715b226dc0618b36846347f411888ad1843170c58d4c1f94b22d3456c8ab5160e42145a844c9976213222c8c5910f8a0fdc40e4c1d94a219bc52c4c1b87ce2b32130c71d04c130663d28c02982f27e458f8acd016a2aaa5e0cb4f1566463c5e04be797ce2aca608c82518223bb260ac4231049304e26a8504982315049d546dd8de21bac27e84f50db92936526846908ba118c60a4c0ba64243bc8784bf598162fd4224845b1ca9302e7268c05089e39222c6c9670b1a27a2601c62d1803464c291802497f7116c2278e3a97f318b447142919d8e0a442824bf78966363c4124bcf8e6e20b437b86f2855f0abc1044a4d979e11642308c2e93773abc52686e88f5f1abc9f587af269516ae35785aa8247048c1e742fb8c62197c10482fb13752fd6603844318152e9e55589db154e2ad45d38a9697c33b745f04bef9ab2123a5f3cac3169e2cfc4ff8ad517ce2c8a5f5c9b70cde26ba5d9cf9314b513265e884c9027243fc5d94be78e3a02d25f1c27505152f867cd869297b73a245788b07259a2cda002c0050d192f5617d82aa97a71a343478067043d2f3e7388467182d1d5e3ab873c97973e6c2044bc99606103c5774bc3962a15fc5814bc193fe2c0c56a803716452efe010811686e7040c770837297732fe42218bfa976f2fbc60d867918252ec609e8bb11a9913262648d4c9763116c2248d54975b051409e8cbe97532ea43378b0f163e174c5a24ba9962e2c9c2e98b508b0f161c2c785831335161e4d5858716192e9e277871d18312e9638b8408957b048c5554a43957a0a2452141cb93722cec0e58a0697470a245224ba193f22b345558037163d03963a0862701c92e763a287969737463c5a741c78e7616540e34b93a7da125c76d84a1155113766728f331725124639a8b970bca134c0d484dd09220a6c0108182972f0f4c0bd4b958e6a134a5c9c4f9259227625a0c51b16820fe42de4b91868a22743244b8f9c1e2e2e37b86aa85ff0bfc3af4b8382da34c25b8c0f50f2d0106020836096df0f8c15f48b190da22c25b4c5930f3d2d9e2ca8ce509f22ec44ec81df1eda4b225b1c59516c51fbe2ca87ee96cb33947a98aca96c7076c672498393ea260c8b54b598e9a1bba5a9c5e521392d262cb815e9683146c98e912e9207240c08b44279b1e109a572c4ef15c90bc6178824a9653183414e90b48df3415c37c42f585e20bd256dc72127691fbe39987ee8abf1c9c2af49958e262652565c4f909710b2e1fd82ca9563147494947838e8a1e0a4f8c741208509863a2826088ef1d0c23b44798e3a11e24d3d35d1785258e4d3896303a627c254ac2370411281639b8717140a19b246dc8cf0922368c46d4a8d863a09ea4cac719132a432a52fc73114bd29ee38c851f0a3a191c1b04a718a3241cc08686f4901f427c39882e38d6e0b8c4074a639e460e0c3f64a5f8dee22fa518c62f24b528460538172940b10d433249f3a062148437a49eb867a279639c8e9a93bb189c13449d78e324a4c336447b88f644624e4c2371391187e2f4861e8df31794220909d0d9a1be24eac5130ba61e0a4e5c0210921272614e820889e31cc427849bb89ae1b524d6ca951561)))) (q (q (ReplayFast.packedGroup 6 0x327c06a815908460f6c62b840281b71e941da80db06c20cfc168431b924e232a168c3af076a036c1b083410336024c1ed842317560b4431687a51d461a343618ecf190e14140248bb485a30ebc1da862d0e321c4c21682d11dba1982168c713076e0b449a78ec10cc1036e0cd83af012618b43d283b5076e0c6c116841f0cc6041c012883f046e036c13c8f8d0cae12e2331c62d08ae198c11d80db0501198e22b86630d090c6e1db83af0126066c5d583850bfe0f6c1da8423132e021c4f08c5719420c6c72789cd15d627e40398a50939b19bc2318c1d15e24244501431b9bd600c4126815302aa36dc6a08c050636368c7e149978336108c1db83af17560d741ed837118ae3064201c59d2582393a0cdc0930f4a09bc1d783b5076e100c8398a7b0a8a15242bd89970436012c3388dfd090a2fac61a89a1163e2b345558b0f175205b40cd49a1958e1c741f3866f16a22ad405a8b26809718b40258f870d21265e20187a514f615241d7862d076a0d8438983410686312a201c3af01261e9413783b506ba0d7c20182370961237e555838d135d1a1606d845704f1100e31687a50c1a034c3468ea305564ce405192de81a70b1c2584093876a100c1d78685076a024c20183af0436034c81b835f04160edc005860d081615142bd8bab11be167c09788e316862d1459689cd254613bc3e748e38e3a0f7e36b83de91bf15ec4c58beb071a2e9a3cccacd0512294236bcad713422d7a367c41f0e1e08b2201c09301a6100c1174431890a31f48b088de88070d6c10d83af07b60ed460c862d17aa12142018bab18cd100e2fb8edd075e40dc10d835f07b6002c2558bab0462398c2268e5881a70edc1da809301a60d7c10d835b010e08bc1da83af05620f6c1db8bab11c603ac306800b083a37f40c18c490a462dea069c3b50126140410d835f075e0f6c06981610d9e2eac218843b080618cc5f046cf976215220b0c41d1bfa19c431986d681a70d6c10d835f075e0f6c3d28c190c5a2eac069800b1bfa19c4348804b1ded024e367816106c2024c81b89d7075e0ed434246cf876a024c81b8161067e0d82317cf8d1d663d3422b84b5014a497c20c853f1b4631d222bcf8d1d6612e20b0c22f01260ebc1da83b708ae18bc34291990b322eac31686cf02c23e340268dd1045a107a0b0c5990f32058406b82808d9f0f6c0f2867d1b7e352409c89968c5f0ebc1ed83b7022207942cf8587175636fc6a4813917d5115e1d7835d01260ed41db84570c5e1a16628866f183d18be39b85d50c5a256c60c883f046e036c13c8f8d009a12e437184b681b747d419680db0971115e1ae8bf90c5d112e90284571c9a112c7244457888a115c72a41a7843e1a140328bd281270ebc1ed83b5076e024c1b087190e260d041a181a70f5a2eac47185490d9e021c5ab8b7da852060c5bd4b578746437446848e39792307a367cbab15ae0f6c2a2859301c615ec04381e500122daca148183174e22645f38c6b187a3a549278a02834f024c1b0834306821c5c3898719075e0f6c1da842d034e2eac07180d3a33216640694663a67609e20d3c3af076a024c1b087170e261c642168343068214041ed81a70806038c5d58430834f0ebc1da850101260d8438c834106861c5c389842d1756038c21183af076a1c5c3898719085a019c1ed866d086a321a071c6710a91024e1d783db01c62b5c5d581a70cc6024a0d3c5010d9e069c5be8e6511323a2474a8b5123862ad2331c3af175614041ed83b50c5e108c60f8c571d123932317c35d076a0ebc471810d0c621bdc3178ee1014e1b52071cb5701270ebc1ed8093233216645d580d38846315c7274093875e0edc08881e50b3e161c5bc80931e9a034c07144318846321a201cd8f0876100c218866296af08bc65b835d075e0f6c1db87370c5a2fe45ab895a996f0ebc5d54cb5826a3502659c9b3131a26bc91e8992992b325455c4cb182063b84931425f96062c247f88b0084b3097c12c4caf9d662662652ce1b1bd60aec6504ca39d66188264dcbab15ae2d7c4accc45008e2d3a36ac6d512b12ce61c68ab296332c6459c495980ca0f6c4a988ef122e25744ac8bab1bd9325654e8a4121f62bba648cc9115a1303e72d8455181d324e8cc85991c9e322c7114c9194a62d1c5a59085155d322e2098ba2927b24f456e4ba396062e8c55f4ba58e322e92643c9111c92116472a4c51959a2d145558a5118a22bf2642c8972422409c43b8530990718cc116c22d184d1b5e33180af00091a16367821f0d0a029c36b4c7b8c6630e20b1c5031f0601340b14c77809a077c0b04c718e7e3f42637c65f000e09fa215c57f15f90ea621583a91ce2113473547998b321e62636c16d1a6531a63378b16915b2b1c4564c678b3246642fb82311ccd2d5e211850116ae315e62b8c5915f92d5e7268bdb1d12054c5ab8db698c319a462b8c6098c701cc6504c6199422bb4529807313f92d7e5d58b5e9783224c8f18bc08ae316542b84c5f83e6307262ecf6707bd316e38e924d17821d1c408866f07ce307487d8ab488f718bc777847a85e30a04178827c989b1c3c61c4a5594aa27fc8488aee97832c0c57788fd16292d7e5668aab167e0cec626442f85260e145e08893115a21d48b78af916122a8457b8abf085e27a2521ce4f1486388a55dcc57147f) (q (ReplayFast.packedGroup 6 0x4f47c68acb029e09dc47f8f4c829f2eac1ed8c5719ea0e141b0833111ae2354168814181f630d209ec3b5075e30ec0a0820b027a13e40d984b2827b315c09e8cb282830ed41d78c3b076e0d84140834311ae050404284f9107e12ca0a0cacb18ae0b4409ecc05028a33d209cc3b5075e30ec1db835f177a3d341b882b101ea2b5c14091f51596315c1688c051c36053c9088ba281e32eac1ed85a103ca47b45698c2f1b7d034e1d7803517560f6c09c80d30282075c83983b5075e30ec1db825906b6223c0788d7509ba04f41ce40f18d721a54839853b1daa0b1c63780f1135e26cc4c0896f0bb2262212cd07318761a141b0814d0e320d0ca1482590739034e09c83af006a2eac1ed80d300221b12069c3af076a0edc1ae835f177a12c47a68f6d1d462b2c168813d033614f406986e885a325bc4d7898d0822329209cc0350272075e7598b051e9904e609c8141076e0ebc1ed8035175603ac53d85450b3e075c10d835b18020a44375864f04fd0a4613884370e99075e09c8141076e0ebc1ed83b5006a30ec5d580eb03ca0d841a189d70306021c606800882830ed401a83af18760edc1ae835f021a15045de84b11e9a08dc00880250ce21e4c20c88cf028104e61d78bab07b60edc09c80eb0d8904e601a83b7075e0d741af810d177a12c47a68237018e25543c9859e826b04d40a18139197904d666d81351a35069e0f0862082ef01042a4821b1761045e31a81a681db296c5a78add21f62ada04ece0b27ca250c21f404b8096100c61940938baa1b3c211404b9c9230142298e4e806b08bc02583b5076e0ebc01a820b02ee0e1404e80930816107c44e86d717cd024e1d783b7076a012c01a820b02ee02740498054813b0e1462b83de812700d40498177070a0ebc02583b506b6082c5d583db076e11ac0d98117013a03541398f4d03ae3b7432f86951935027601a83af076a024c02580ed076e082c0bb846b022e0f6c5d581b309a20d6c1af809d03ae0b4476e84fb08bd075e39b83170ae1045e1c28be7115a045c645916c813b0ebc1ed809300962eac01a81b302ee0ed4999835b04360d7c07681d7063202741688edd09f60cfa04ec7370bc209642bc809d1885075e2688eef24ae125c27d80210a460cfa0d9cc87240e3bbc76e84b90bc201fc30e4177806a086c1af83af076a024c02580ed04de29ec005854502ee40147a682731d6618749c887a882ef0ebc049804b076a03b41378bab07b611141d783b70126012c1da80ed006a0d7c10d835b04de29ec0bb800b26662eac1ed81b3285237f412c80812722310a0d9c3af076e024c02583b501da00d41af821b06b609bc53d8177001641cc0d98dfd096a020403f899883670d7c1d786470fbe23020bbc00b20e62eac1ed8b5b07f23b743c487d717d618747c580f0822f2eac4718b3f16860e245a240ed814e02a436a4035875e012c5d583b5076e05dc1c28035138203b41b0871906620d0ca148be718be306a076c423070a0edc1d7835d083e00740108523113a22b45d4866f006d00d60bb8385075e0edc17d803506c21c641a19429115a19bc4d08a02806b0bec0498177070a0ebc0258bab076a2b5c1ed83b7006a3e3477484b718ae392c65087471022325424e8e4d04420354609861a806b0d741c283b5075e2b5c2ff83b7049a0ffc076812f009e12dc62b8deb180a32843a38da3006a20846c387810f8e075c6db83eb03be185c64f87a7057a0a440d98bb31ca103b61b882b1022e03b40cd80d318850ffe2598c57180a119c72642fb82ee0ebc02583b5076e019c1ff8f8d05f60d84389866309a20354282866d090211ea331cbab07b612e462b92071222392217dc3b5076e0ffc7c6806708d605dc04983af009603d41ae8ee90cc63acc26880d5020e14144cb8edd13c22274012823705f5198e25c86210c3a05545df924687ff019c04983af00962eac1ed83b70cc60d843898717068620fc268866d07fe446241fcbf51dde2a4c76e466380ce11ac0bb8093075e012c5d583db076a0edc07a835d0cc6134441f81070dee265c76e89cd13c22274012823704124cf413c49e1870a2b5c5f388ad22da22945d18849146e2a624e6c38517560f6c62b8e49180a2d7c2298c5a932f1cdc4f991ac907f2eac1ed84448cc72fd4903828123ea12e20bbc04b01260edc1d7866302ee20fc465907306c21c641a18545273e50a47668eb3121b26647a648cb822215047748ca2907f0ebc5d583db076a0edc41f907306c22d2438c8343285209641ce88d313ad20fe1d78bab07b604442a0813d17d505de0338b5b07f21a142a081771dd21882342c06706c2275c5ab417784de15043f28621046e05dc13c46638096024c1db83af0f8a198c0208111119e1a147a68ee9195d1a163e283af17560ed41ed83b701ea044446784450966021c463839c8cc7024c3e283af00962eac1da83db076e019c76e826f0cc61a14362ca7b0a911a163e28f8d1dba2eac1ed84571dd23acc7a6939122a6368c4868c428cc72fd4222cbeb033704f430b8a6a81b7495c5bc8da30c2244ba025c093075e0f6c1da87a50c5a066c06d835f04360d6c0258c031dba2eac168822d08fe107c64384fb088a1b1222fcc6f088b08ec058440388be1114603433f8b3a4b042018f4d18650b465d58edd07b6108c64384d10a0a) (ReplayFast.packedGroup 6 0x31c0818c3b025e0d845de827d0662235c03a89c5024e053203ac281060a0e1456b83db049a315c211808716be23546508c05194a37ac67a8a4900ea28ec31d850f032a0d92081c3b5076e0d741af827d01be03ae0a7814481bf196408189ba818f0ed41d78c3b076e2d9c2ca8c570846393c234846300223014726804d09ee1d34455404b80820ed41d783851756012c628819f075e0ed40258ad700820edc01a80df070a224c42283db175603ac62880c703fa082c999842f113a107c64982910dd61bc435d890483fb0edc0758385076a0ebc1b0871906621c5c1a0834311aa4604627920d03fa3e341438bcf119208ec48241fd8e9a0a02025c3af076e0ed401a804101be2eac063800907b630ec158815704360d6c049938d190e013c27e84b7090600940258ec3036a1baa025c04b0b3214940ac80f30be61a220abc3610e2e0d041a1822d00ae009206fc157075e0ed40208bab070a07f402083af02ae002406f804d02aa0ed41db8f8d006a2eac083835d018e0f6c158809308964e3425b821f170a1b8a0abc3b5076e037c7c683af006a01045d58009020e0d7406383db18760e146288157083e0074291889d18cd055e56b84b9096e13d4235899712b2324c34a933d0dd5037e06f83af076a00d40208bab0012041c1ae80c707b60e140ab81fd98a2067e12f86691921055e158809300964e340ab859881bf0ebc1db804106be2eac004810706ba031c1ed827d046e0a1c63387370baa4e344b540c780820ebc1da83b708462eac12c8f8d05a207f406f803500120964063836106860b4402683af076a01045d5842307b60b1c12c80410b320ebc1da803505a20ac41ed8bab08461c643898579033e321a168c00904b201341d783b7076a00d406f804117560e1421183db18764bf45af8277267a09d40758361192620b43364259876e0ebc02080df0012108c1ed8bab18ae30142338e4d1e3e056206fc3b70082002401a83af07b60ed41af8107010e108c1c280df02aa013412c89ad03560b1e158844b0a0602a405784d10d66081c25d425988460f6c61d92fd267a2eac62b8a43194a4c0206fc0df076e0ed40438041006a0ebc1ed8423070a26b412c804b03560ac66c7843b004631ea12cc3af076e0ed402080df135a108c0048087020e0d7c1ae83db0b3207f40ab801b05e107f61ed8385035731845af4157843e2e640a240df86be03d40208035075e0f6c1da8c3b04fa2b5c21183851d462eac4498c57180a386c42284690a722e8a020c009006a010406f8143a0b209ba06fc0110012044482882590e7a050c1d783b7008206ac1b0821b076a3e3455884990a5a04bc1ed8a7b0c8e1bcc2a280df0c6e055c4d684310bee07f212cc0090222010401a8143075e0edc0d583611d861bc437583db0d762eac075890483fb08c467d8dc10f3a329a0d5c3db13ae2eac0754143806a0024088804101a62ac482883b5076e050c39e81ab14f6275c1b0871b043618dc0fe89a906420ca4114c905010107f625586830dd106ae3be815882870024088804101a6414401a83af07b60edc5d580eb14f6275c1b0888f0d720b1c076c74d04fd034e9c686c4808300d4004811120a20ed41db83af00824f5c82f8dfd14f609bc0698c3b0e7a1b8438b809a81a737f404383db16ae2eac5be404182221b14020854b013e165c24d8159018f3b0c6234009835600d40048143076a0edc06384f901a63e3449240d3806a03b400480c709f20ebc1da80d30356050c1db81fd0f1e24920fec4f920b226b41ed8ce5155216742f385e10e9a061c377831b1eda107c97f83fd045906ae01a80ed00122ac406983b5076e031c839905909f21cf453d866d0e360d840fe86370dd21a0c0a640c7875e03b406983db076e07944d68135135e19a44d840098286108c0a1803501a64f5c0eb905f05e237f41ad86e101da0024839873c80130edc1d780350286075c063905f1bfa03b465b83b703ca0ed40a18035075e0f6c09a86710012087c61c418f9e9a3b0c47f4145828a301422a8e48828b11842238c0682870ebc1db83b5006a034c07681ab0286051427c84b91f1a2fda0a2c9ad07b605147c68c6118ae33d465a89ae828b26b41ed808718c2315c67a8c05028a26ba0a1c3db03ca16845d591ed19f2393c6df814312c6259c209818f032a263c4c28d3312fd06ae07683af07b60edc362854b00c6018404f8bab11c2126c63540ed876e06ac09e80ed119600d4069835f035603b42a0882b0407417c17840ed83560edc09e81ab06ba034c01a83b7075e04342a0853f01da3acc7a6809f014a0ca46d18ebb0dde4bfc5d78577203217e4338868704522de2076c1ab0a7e15041d7835f01a600d41ed83b5076e2ef4178828109623db4011905f060a3a3c1008203285e1c8c77686ad09561a344678ad717562dac607893d0e8e20440768f1717361a8448e87d083570d7c01a81ab03672ef47a641ab86be0edc0d5837101a60bc20d5c35f006a034c0d587c50e7a2ef42588f4d05e2008c100843d0a7a302a0d5c03506be2ef41db81e501a60ebc7a683db01e22eac466859f0a9a29ac0d589b0827326cc4d8887f137103c62bd879f0b0d034e01a83af076a0edc61d80d301e204e40a7c423083e0fe40a6413d977e107a09cc3af076e0ed401a8c3b01a603c45d583db0272))) (q (ReplayFast.packedGroup 6 0x184e30982e88edf280c0e4876e8f3f25bc4c689670f5626aa3cecabd161d18064fc8aab163e180456646f39a8a17943794793969a2bc455a8b1714b2280c593897b15b11e06388870f0a921a4420e848921511d96388870f0a9237f482f867105561b24345475f95fa162c596473d8e8a1d0456a46f396ae2dca091c9db138e048c4f646e79d4a3cd43af46d795d62c7c5668aab167e34dc52842db85563bf405786c905b61d9236ac8e111a6245c485860112691b3e51e896f1476271c3008a4a806f0c2c01b46bb9e32013c7b684b3014a46f2344c1672542304c0d346878e7208f44de4263876e1cec19e895710360a8447391ad0e9a241425a84b31f1a1064012864704c515de39d833d12ae206c25791ad0aee2182342d0590e6a2e34341c74d0c990abe53982ae889304342244663822233dc1db866309fa079c0ac827304ee1b741bd46638dd24bfc4e780808cbf197c06f81ab865206aa32fcf6d019a06aa24bd05909f21cd44ab8b8d0baa12cc058831703be4e5424b4659847209c4792853e8ca3056478f86f08c9f0f7468f46458bd2165497745f98c6e465a2d0c271047216822f9c46904591766665822d0fe64de41bd870f127e37c42dac1b50d1916863788577999624122a9c41d1bfa154a2bacd1f02b608e40b94571883610842a9c67118f514fe13886ea820b17dc082453d8d1e0b84374453b87021c4461c86710a86088413e452d846a3a8c5d88c390ce22f4c2a18221000d12e667b810d043e0cf41db83af0a3630dc29687e48127024c8aa857481271bbc8fa8093097108b610f822d0049001e00382808a73252430e448d9d463bf41bd44538446087c2298711280a1234012852d846a082415292d08977009424684ba8a572f4c032821f0f820092103ccf70e6a07c480a86b112ae0ebc19e8111020e2f4c2258ea326e6081c0119287026e14aa253c5230436002418d82fb094e1c3c4338f871f123bf405183b72582078471c452386be148a292c6b10dd23e1c77e80a325f23e9a291c00905f2176c2e286b10dd240541db860308aa08742da88a312ea081a14fcea30d62148c190933900460a7a291c6ef1d6609e224ec6b1093a0bec377870f2672219a168cbbf202a1ac42ed82f90c06166c2f88d050e9a0b4437740e18012206c80a874d01c1145e00486b10dd2086c25384d10a060bec24e870f18f60cfc43345038d6213e427a850310ce1c3c2fa875c8a073bf42fa8fa689a3086c17c84d1091a31ea268c5db0d621ba480a8647020e180c2f88162894f1ac4374849b094e0bec24e870f18f6219c24486511dfa1d8a253c4f90b31127617d82e11899126e2ed8598853f3fec14f4137a02a122c3a68137016111ee31b909a88d328449b8805688cf04340128fe112a9118619e838088bf1cd41eb8f9888b708e499d827a88ab086c18c8c2b0c8d114e197823525ea0822225c21f004a0c5c34586910d920aaa218c71b0a920ff431b406798ca146c61b80250c12019c2188dfc88930ffc31b80250e3614fc9c6442f94f6002c217871a888b146c44f843b2446501221dcc65113e3514217ceff0dc1100e11a84b087ff106418b805487e71cd4306800b069e1b82193c735043e1c6c1c082350c1906a6316942482f70c9c0bd85e5172a0f5c40181a8864f1cd419e85e5172a415c2a881a9065e450410d936e85e30bc4193406784de04440328067094e4e7a1efc7310d8218b432e836f9d46503a089c51b022650121b2c41d1a89038e28d8c3718ca0024398862d113e0d041a187e501c650a219fc6b101c21ba499c802305c10c9e2f2851b0b72368c468431b8d621ccc4be836e85f71ac41b742f18bca15441938553244d0b462118eb318150b1e14489b285230fcc28b4259871a25ba11dce19280d074e0e481d313ed08de334891c83fb2cfc5758b3d168a4d3458f41aba5fe0b220cfc73f0e862caa046c38522762dfc0468992832b363c5b993231eea38120becbd71b9e11246e4404397a2370c22d804282eb22cc2a1414f990a216458f414982fa087a0a2cc230089049e31889c8820705244dc40ed9606291455f90fb154103ae07d8a44811b32144d740758a8204f2025c9af15fa2c7c56693a913f101065ed8c571ce100d65ab8b9e80130ebc01a800900960edc1da8041011a3e3402680df17560f6c03a84231f1a318462b8aeb13f2318c52840df89f212e44e08080811b00d40258075011a0ebc1db83b500822eac1ed80eb1f364f94374408d80ea0ebc1db83b5006a0024020804b17560e141ed859501be108c0468f8d009a06ac1588c8709ee03b437581b526d6015a076c3210c8a1b9c371868e811b108c0a28a4d135205d427f83210119037e2ca8b6720b2031e27c862113b2077c2f381b516b101d61d783b7076a00d4004804100962eac1c283db18762b5c06380751f1a037c0a793331d862b2c3758c570d2a386c622930a81bf0ebc1db83db006a0024020804b076a2eac61d80c700ea3e3406f83610662235c076864d029a3b745f140ed95ae0e141ed8c5708462d7c46a8e1b194a4c2c52492a30afe004a06fc1551dd2339462b84231b4632847278fc313da15fc4f44075875e0f6c01a80090082012c1db83b51756031c03a835b029e05144dd80df003a10cc0764075875e0f6c01a80090082012c1db83b51756) (q (ReplayFast.packedGroup 6 0x400680910b32108c1b087130f6610fc0b183a882fb000400680710122315c211822f076a179482b899506c2082c10d9333063216dc235918702f62aec43988791ef220e464a84a309ca4e5437481df0cf505ee59f8acd14a22c3c59e82890852389a048c51b006b00d46a24071801a0ed40388091026a03b451b8ac30283104c2854091876a00341178071026a03b405684230122082c55d887310f23de443e8849192a18149218b15149243ec560413595d62cfc56689f915562c7c528897b161d02461b087190e261c5c1a08343171a124c21f8409004901c600683b5015a2b0c000826f01221c74038820b01ce104457489e315c22b8c0e785c31669039e51f866910e62b445a38b2115da16b45294071876a0d84198866915a22d1c4fe8b1316422bb41d08a52801b0ed400080e719ee00340388135027f126c268413581ce01c4091800d0081048e2ed817a80e30ed4073873505f608ba006c735067a0034038889e801b0cf400640ef96262c042be8b308083108c8cc85990a020102073c00101ce08bc075c3b50b8a145c1b040e784c20ed400685c5045d02465758acd13f22aac5968b1f14a201cc636400d876a0d8410d800d05b6155c038c7150c6641da006c7110e1e15246fe86710d221a2c3648f8680030244000800d00e20cf439a890311b60c5c4674091801a000403884910e6a0cf467b821b088a166c0f4832f080e3bfc0c1407180e20244073911b0b360ed40f280f5010e039412c8c35121e074c1bb40e780e2003404880010a36236c08688cf004619c488440e583ca1e7a048c071001a000429482530b3a17946d1912e80e30ed400680010e7a01c40f286a52236166c46f8479010e03aa038c00d000214a412986f30b39003604880710e6a000419e800d017f0dc405f400d800201c41da80ad0122021c39a833d001a0794561810d0d4608d465887e5062e3f841ce81d30b3e161c6e48b6d1baa373c64087c1093e110c8b88ae8815b254c470891711de246c0f18934812301c419e83b5001a07940008cf70d4609cc493839c80e301c40068001076a03d404386cf0f520e72038c00100e20ed41ce80ad028203b2038c00d00020ed40f28259073a30d40e9890f00e60114043933318e60e345598289152d01161b0871901210036006800100e20cf439a86a3046a011405fcbbf0bf10116038833d0d460ed40068cf704e209cc02282ff0de101c6006800100e203d41da80ad8b020e7436788c501da105c51b853710961efc0734071801a160400083b5073a03b42ce92c10846104c3d080e4801b000411783b5073a003405f833d0e6a1a8c22f8b8d04ba01c4139885b182101c611a833d048e06cc249808700e202c40f088e111de246c4a38411027d01c604f832909fe1f947f080ad00e2290205fc00d01ea00041da839d0d9e18044628411017e082c51f88790f7a039e61a81c9141d02fe006835d001a03d4000822f076a0e7430088c508221b3c04381350dce2e3412e8493017e3ba44658f4d0f560ca409140bf81ea231430086d501ce03bc1b3861305d20b2c31580be826b1c440778eb31dd23d3430e83290eaa0b22077c0f5118a180407384a10926080c2a18617118d0036000800d067a33dc39a821b002210ba006c3b500020e740be8087001a1c6438980ef0a8a184c49382771e9a028c1ec813504aa0c1c4ed400d82fa000411783b5073a063c00685490a961c443098926801b063c10d839d1bfa4f5c3708927001a0e8c205933304162b0c1b386170da21ba43ab86d7053f1c743e2417d86c21c4c08fc341023d0006000833d06821c4c1ad811f849612c2050c0a50d0102564138898800302840008095045e0ed41684095800202841b0829f076a021c10d822f0f4e126c30186b1202a148c29288a303ca446c04a86e908be461c08f892f17da05f214fc41b0842007422a40a180020ed4632829f01ea021c086832705e2079412c879f186a0284487429f8002098628d8c3706c900061da800101ea09841b88bbf093a0ed456283850b02129c45288490cce305a130c00101ea043414f832711c2234c48b8947126a0724130429f80020d7c000810d01ea1b5410f83b5045e1ac4433829f0d1500061da80010e6a0bec2258045958a129c2c0866727d201122c0cb0f135e012c2c08afc894f1dbc4db444b800200441da836104361cd43628dfd089500061da836100021d940c3801101e5000604384a7100630d4000927a81e70d8410d83b514f603cc22547658eca1e023c8c9af163e2bf43af8790900726dc61289b08fbf19a4598458d8706238448b8c53121503964ed89fd13be27a44f789ff13f21634396833b0a22039223cc4791301181654b8aab14762a946878ab288f3262419d860481db2b145508af715ea2c0457e8abf01da4a7c19d881108f11f1e38e8bc08f8b3b7c51f4605930226344d8899b13261cb4312850f102d0bfe2ce842327ca302a125c24b0c0a0bfa3e0c1d313da27dc4f7858523c91eae0e48dc518f2347495780731aa1096612c8a3a8f5323140f28c350143074c05040e78822039c09fc1c900e631545c38c79027e150464040eb921e30d40e98c8119c201cc07547a78bb614a42ce82528a5317942508529053616dc2aec9cb03050cfe2ae82fb067e1c3c433400181f600043678073187d) (ReplayFast.packedGroup 6 0x30e5018ad906162ad42ee8b2680e301c45d040b9959a2aac05c8b1e8097030c33789af0ebe012a073c4b10402092a072cf8d23ea09e45e68f6c81b729ec4eb8ab1030e1e22051c9ff15aa2c8c58193a9136502763ee8d3d0d7e0f62046c59d09b9015e2f2816680030edc0004035a622097a002c4eb15c900061d78001000a00c6004833d00ad00160468031006a041c0008009000a0cf404e823907ba0dfc11c82350e2250149c58025090e1b64117874d0dd502760008009045e0dec1ee830105e61baa046c031006a041c1da8005011a086c117852b0d6a3e1c00884ba811b00c401a810700020024002833d08a500d60008009000a00c467b822f006a1964968837b06420c043754035801233dc1118455006a1c3c9b8936d0fe500d6004822319ee086c1da8c3909161d3401a823904e602c437884ff0ca100d600492d106f61ad4888868c806300041498031258216742118c57006a03d45df843d1cd6484457a8429160100d6018800100120ed41c28c57084616749608293000a33dc105822f114a20e401a808d26662f040d98e28811b086c105859d2582088c158831907521394251846b0b6e458430a818f011900d61c28aeb190a2b7a018c0050002002419e8195006204344678b7904da150401a809d014609cc41280db119d028e2a088cf08d6146c96880a306ce3d346d1837b0b720ef430884c90271027600288cf0002043401a88db090e002463284b1047208bc0d580b080eb2cfc59e81b3234100d6632800908aa12e2018c0050a360004018803480af4a1c11c864e800b000400485750009003619e8cf7043610ba002c057000a00041da80e501ea045c1c2800d158e30a4334846313fa2bb48488a5280af015c1af80e480af001400080e5022201d408b8057046217dc2cf80f11ce9015e0008009076a001405680e5045e045c03a8111073a03d40d58f4d029608d411c895500ae02742729257000e039a0a5c0e5022212c208bc00d082219a457640e79df605ec38e8ac714aa2edc0a5811680af06ac02b86e880eb03940888001076a00141ce807502c208c42fb81e501cd05860008009000a0ed405680e5045e417c19e811100ea119c1ce80f50356232c0d384b106f2066c9ed811f022f1c7456388a50f7a19a456889fd1e422c82072c0050002002467b811701c9053e2608b1481cb082c62b80e4822f0004004800519ee0ed4056821b0416002c20580e5958e0a7c006405792661b62006c11f03f9001602b835f000200241da800500ae0e140a7800d01ca041c10f8117091a2ef45d6415f8cd22d2a08bc009070a053c0728107043e0cf411a8209178e0dea072c009076a0dc45df848d01ca4dc498781b50a7903965f78c38801b00040048057076a03d4002800d020e045c072845b04fa09ec026832c801b1674344800c80af0004004833d000a0e140a780570e1e087c9c087f2829f257448b892d11f624d202bc22f0002002467b821b067a0ed461c8057062e123c17086b30dd1015e0008009067a1c441a7800100120ed467b821b045e30e402b80050416053c323848902c209cc13886f102be19540ac41618416053c1588571170a0aac5e98161009a2eb20b0c4c71049053e1c28ac72582012c62b814f03d1026e38e902a800b0004004833d00620434234821f01360d7c00240e78b0e074c6ec409b87021c6c11a8bb0800b000400483b5000a0ac40188111021a11a410f833d0e22100c04d85430b3e039c29686f105de2092091c5d318e1047e8c18b4481cf14ec13e8ee9121900160008031001204440868469043e0ed4073821b01ca0014051933b2565039e00483b50962039611a8239000900c600483b519ee086c0bb855302c100061da8001095e00c40728001045e0c6c0f08669168e2c045908aed0a662cc2072c001045e0c6c0568900806300044f380310222021c117831b01ea03940f0871d0e7a19a45768ae7166100c60008519045e0c6c3998031067a33dc05dc21b086100c6000822f0636078405d820b20a200c205dc71d0e7a039c2088a4115722a745778289012900c60008733023e0d82006cac501861e44333814480030ed4000800d0222048c07a812f010e05f41268351233216642118c571956080c1b1833d0e6a091c1ca81e31c52200401881ef057602ea101cc57070a058c39e921103d319a4580417d845e00340438123000204440be833d08be124405681c882fb03d40be85e50a7213dc6d1829a82fb315c09a80ed146e14dc4208f79027f19a40f44137946e4692091c3b500020034088817d026e048c101813f040d080e0888040826f05f4000800d020e044410186b1202a145c5e9852b043e3a3c15281370d15080e0be8001001a044402085e51b4616e4388897883d32b444fe8b2101722aba0bec33f045d01c656683bf155500361da800d00e20cf439a824719ee05f4048849104161cd40f1c3850e7a09748cc85d518ae2f040bd41e195d62cfc56689f9163e06cc0b6846f1a2905f6000800d00e20cf439a8cf7043605f410583b5010e091c22f825d0baa2b0c056822f18ae05ec0e491990f8d072639a8b8d0e9a02c427f80dc82fb0ed4056842e82c72cfc5668aab0fc62942038c22f001a01c404883850e7a0ed42118c5702fa46642cc816304164ccc7148ba3190a06ce3cc8b3e82c7))))) (q (q (q (ReplayFast.packedGroup 6 0x19bc09a40a1800e044453d8043076a0004398871b0dee02843628dfd05d217d426a8906814716a400040078002001c01ac9eb0011001e0008007067a08f43514007876e010c04e83b5158a00d446f871d113221543a3881104b2059c144800721f605dc5538fb11545027600083b50b51010e0218093867a27940004043876e000400483b50e62010c4bc880f070a16a439e87471022030c33781628087010c008826e811b0cb412a40438002002439883b50b5225e439e86e7101e010c033c71d0e8e204433780c280a3000437b873114be1c6c10d89a4808706cc4d7879d16c2058a01acb39136500c6171909e8057010c1f48bff17f62ee2000c3af0001003632b84b480030edc0004007954a0e344d14001801a00242ba802b06be00ac07a8031000e08bc0068009076a0cf41498001070a01448cc88931132211442a80f1029600d40838057050e08d4230870f005300a410440579862045a01ac293070a224c42280f1020600d41e2879701561c2c6274051876a197c000404587ba4dc2015c031000e0004117800d00120ed419e8cf70436197c8cc802b0b320572015c293070a197c44c8e9519961964081802b050e08741bd87d50db900ae41180a3028a1a84015403180620d7c0188007000208bc0068009076a0cf4022810708a6332c116821f004608d410482a5120a024a022c007045e0e140068031076a000433e804503ca166c8cc85f7046237640e583e510463c5a022c59d027a2d92018c007000208bc0068009076a33dc10d85a10bb1001e003800d0061001e003835f00a208bc00080450286003400483b5000208bc0088662808b0034004800700a208bc32c8001076a0cf41c087110a8a23cc2cf400780a2003400483b5045e000419e836319ee0444022870f00ae019c2588239000e227463287e4800f093407480070dd213e402781e50b0e167c0824007a5fe001c7eb808080cf08d41574057822218bc465845680a3003400483b50002014408681110be6086c2014051800208bc0068009067a0ed467b80d30436015c03384850d4a30e402893b680af00340048cf704362ec400083b5067a0d3c008822c80a309c432640299e6a0dea006c3b5000208bc014833d08be003440d801d0aee000419e845f1036007439a909b07fe18dc00d8262803b1ac480a890516b100360068029067a1cd4000822f003a0114028889d00ae041c665802500ff08d41c040578e6a240a028c22f00521cd40068001003a011419e8247017e041c1af8735067a332c2ea8057004a0c5c028886080af008c11a86bb0411011619e8001070208d4224401d867a117c02b400d80520cf422f8735000208bc67b821b008a003402b88e702c2007423d8cca80af1ac480a89050dd1011617c889d087618dc665832e801b00a467b821b045e1cd419e8001030e015c00680450b32175412e83a9009e3c6418b84b6808b0cf400084970119003639a833d04ba01140068061125a23844a6877d051d015e358807e808b1a140004029845e00a425780e1008a0e1406d8162808b00a439986090a3201141af80e6808b08bc01487330542061c000809d0c12079428c804500ae02ec1b04057868203444eb40458e6640542e280f28053037c07a822f0002011417c873d00ae00a48cc8385012a137c0b140df80ae00a41178001008a0be404a838502c622742cc919901be104c1059333083e039204ac3850e7a2afc5508ba30129039639e8e29190a2e8a06fc3610e324e2c3364045808a03d402b8029070a04e2022c02900ae011411780eb01da01c651b8071158a0502014c045000208bc08880d300520be463289d706c2086c999843b01be13f427a84ab16e6241433d874d0eb214fc18140df98ca1ba435e89288053000411780450222034c205805701be0394272804f027e018c1c1890b11c2245c3be8028827f2b1400089d714f60d842a2820b0af60a7c56689f9163e2c3c25e8b2c81cb08bc022811101be0004072806101522322072c045000208bc08880df13ae0d8437486bd119220f437840df8002055c358821b00ff140c3744057808a000411784f920b209bc02b85e5132a4e5429c836103be01fc06f4057a0b209bc27c80570a720d742f5874d0dde1ac43aa926510c1015e07280571595039682c826f09f2107c1fc84b500af3e343c78158808b0004072889d00ae011488d859b11be49ec209841f03ca08dc6e440e580ae0114562911b11be49ec51b9216808b08bc02b80010b3e01141ae80e5022606546c984ab03ae3bb2072c8df01b72b1438e8747102204fa022c0570b3e0794022854504361c4453d80d18496163202bc22f0002034406d859d00ad036e2ce817c81a308bc00084f920b2036c2f29395225e0d9c25083c30e9a03444d440db8002036c1af817d0a822b2c0bd802301c905f627c85b1034e1ac419482c882f72e4c56586b123ea0b247b640dba0b2275c1b0821b01b502e656689f9163e2cb405c8a0d11d504e656288930e8e04e44524071963e2c3c03885c3165905de56292e1012a05b44ed4167952e0e344c4403d91c2248448b8935007a24ea0b0c375004a08b491183fd00a904e6422885d102203c409c814b93d227b46ee89f68273045c09c803d02da264455341399616377458e411795ea2bdc9e68af881e32afc5608ddd1591) (ReplayFast.packedGroup 6 0xa478d837a8053043c5588649259e017c11a80288597438463e86b30d6a497c3544149821e146c5588f1102921c6c03f8636845718d411542c38e6a255c3d980b103b201340ac42b38566292c5248a5b23c20f141d98a3c8567043c7888d750af60ecc5278a4914b629041499358855f043c0e58d44855b11fc46c42978e7208f44b440c78b2a031c5b3423f8356165463b81db0fde0a5c11280b104720dec9ad8faf04f506ae1a381aa81c30ebc27c80010f16165c3da81f719ca16c4070800681bf2e3c37b80de8243165c27c887119ca27640ef8081024208fc1dd421784f609f4026821706f508de28d8237068a2e3a061c0c327d50a960878ab10e7208f49ba87f30c622032150c3b3047a2ef43f692fd06424b42147c7390c920dfa138c0c10e7209c212ac23d105a095213bc235043209ea139c7390b2e0304138c86f14ee0904438426f84720c7413f40958e6a0252136c59701821cd406c85eb01ba192422f426384722a32130c0250c1a0982115c22d045608e43f94205840a2e4422f80b084c30d24084834e84bf0b949f541b98e720df40dc866481fb08f439d859506f64d6c74e85730bd203f412d424b88821dd406ec65701621de403e80dc822f165c060823d0e721fcc4378119049609741ee8345022e22fa12ec0af060245fa12cc23d04ab1924849424b847a201c9748347127108de28d889d1715087619289570e6a088c10e87f30d8e241410c82d5004a0294a1388c8846710648908483179508b61158349271108ae30680250a9e106489084831f362e92111c905199908764ab873504f20134363421b868e01fa0bdc17b08e105261d98223090a146c21681492381081e0fc8224840b146c2f8847c840744843468201855200920fec485280d07ee2cb862083e31c741098ea083df416427c8485096a01f416981b50ddd078e80a86b10456438438a870f075607c20f0c50d0a89075e34a865283a712140a641cba0be0892036c32b00d906de39f8ace835708d494340bb838e165438c871701764fd20d3c019077506862ca861e82bb347c0ae82fd02b5066e20b8536832b1644418418f8e6a1b0411e81a8830b1a54a08417d878a139a0bdc62d0f5d05de39f889282cf084c24a41638a261e0a0b0c0d50a09057605081a0824f086409341578a3630da08bc631022d052e010891e81d718c407541478a9a22ba0a2c633184d030628e80c0817b136c05e40138e3e004a0a1c719030905063a088f680c7018c43240b58e8a02d209fc743254904f682c877082731c9c3c64135814a24ca051c0a32099032e3a180ca822f0d2c4e4411384260b0a086c7270f9d0416632851b0d55040e338895081e71d7428a861c81e31d2c58c40eda80e35d46c983f911b5039628d80e481c7146c071889e81d70d1c3d840e98a32164c39d926081cf4c549fa40e5934e4702071cb89238103860ef81b4801b048400640df84821ec406dcbc725d1034e273839a81a30e2c55b40c39dba16aa05fc6af0c5a1bac5c28a65115102ee76084e080eb01c403a40b9862a0b3a059caa9053502b60008cc6814300dc01a8001076a028204ec09d0e35028e000905c81431adc2e487ec813b082430640958c22195c1eb876081270bdc8a186208123164c68c408d92da28842c28a2480e32bac58f846f167d019e23f80b080af041c012405383f6051a028cac9157e15f4560404f840a0aca025c71f112d010e0218aa30e562aba021c72d0e5e2c4a020ca4900e62b8201ec57f015500de0008470806b00049ef4031839e4792004c60d273d001e3778f8917a500061d7800113d60edc0048007095e0edc1da8041006a010c08880f50062248438f803c806300040038009008200c401a80430096044407a8737009e1c6433684350af2170401b866f0171013e00081070dee001c39b8a31055a191c3738a948097041c0048007000218b4360836f11ca46dc50286f50ad64272021cac5001200041da80410062010c1c287471022030c025866f00a1012e1da8009000e000431686c106de23948db8435140a00041b091930c8d010e01a9051000d00d60048007006a0edc2574035876e00d40208001001200c402540418012014c0034035876a0024003800113ce00c401a83b7158a019c0284035800e0ed400480010d820dbc5fc88e5140900c679181b707b1001e000803501260ed400087310062001c051873d070a058c04a8385112621142098ef918d1001e1db8007009e04446a2840b076a3194021800100821cf404889d706c2082c3f680510e3a3b7c62e405193f22d0c52881b3165a2b3455581cf062208ca027c3b7076a001c02186a5000e146c000873100821eb46328043021a044c028866d113a09b2020c00701c60002003c001000e002419e8739047a46d450883dd099e02bc18080b2800f2b14021800100e20edc003838510320104449889901ea211442a814b01e2466402b404180e233dc000823d0e621fcc00380430082086c1db833d076a000439885990baa0dcc81b83a9099e00940278405096d001e0038071076e0cf41da80430002044467b881904360fcc3d29037015901c61db83b5011a010c0518071012902361db800702220ed400080430f0e02740318061013e029c1c188e10efa023204ec0070086044404e83b500021e1c05089d70f26)) (q (ReplayFast.packedGroup 6 0x146c6a2805516820dec1068b8e80bf2bbc02f8e731665015639c862d0762038a005c02905b6002a017c41904b1007e39a823d0fe60b8a005c00b0052000438e809d1fe603c407285f7033e007c07a802f112e21dc03380ff00aa1064165805508321dcc11a8345276e0d1420c8773046a082413e82a3009a08a2033c19f0e3a226474a88930ff208c40e682a506b2190c37f8add127a31c2017c01f021203c4005809d1fe607fc11682030d6600bc3b9860d046500be11a896100cd007e078800b013a3fcc0728231033e17dc000871d003e22644528e9510da2ab401780ff010606d42a584b30af62dd20dac71d112e21dc2058a3f0c1a082c11a90b5074a4ba2041c231033e1c7444c8e95155a2294436889710ee15242a2840b0af628fc305863b036a0b4453c402f8e3a067c452886d11323a5444b87e910ee2ac41188149039a0b3c7b3840b0a963c642bd80690c160fa4162401f81e2002c116801f0e2a019c19488ec803f002c078822d068a2ac4014809d1fe60394118819f0bee00042a2857b003e188c3878835043e00bc1bf8165077a020c0da8ce906aa1c144e38a4f14b6073c4118dba836b1c7410981b4803f0d1421e8231033e17dc000871b0e460a84153822503f2007c3468695049e0ef410a42a79bde019c02684fd17ca113c6fa42a18416019c0268329050106d65278a491496294c1a980ca80cf16d40da82a700ce1a2a116c02905c1085638e88a5208221b43ef89f5140d07360cf871d11320b3c74a82130549061e0c3802e81cb002c0788029013a3fcc000822d054203940e6821524be10642408f6d096d03960848ff3050e08d40728d9302aa0deca0b83dc81cb150407242ef86fa368c78d912e8543146c0ff808e845b146c078800b005202747f980010e3a35d45588d450af6102c116870f011e08549268897113222943ef88771d2a1ef44368a3f054a084c1ab8983138d085600081cd24be0a848b087d70101023e63e90e1011e497c10a422d956219247f9889f070208d411c80250c6e476411640f1801608bc04ec00104b603c404e8ab1106a4dd2171c6f726e90b8600083ba801700a400582db80020eec39a8345042f0f4c1bf40a38146085a157c1ab106210d43b9414b8e6a0fb417d410395c22bc45748ae31d1211da066ca7f14d21f9c4e9408789b235145a084ad1daa130a005c00b010e03c408180cd1fe60322081c73f02bd03367f9871d114a21b43ef8103019a364a081c10920be040c92f92f90bf6138c37440f18212000412d86f726ea008c112809c810f00a400080f1010e0324073c1ab0a32164c048814b01cd032638e8206810f1c7426c8d751a8a15ec0e5808702ce229443680c90fbd059e39f8a071522296c0b38af281e3000404e81cb01e1027639c823d0fe609f413d804d05ea1bdc4b4903526c1002e014800b045e0424000825b0dee0274112802326e90276000823d0dee0b6c39c82af068a2a1c1d2809c85b7146c082920b0775002e000800b039608bc078c1ed0a9100e60cf80f1140e00e459d42b38a3a0972005c22f0052002a12dc59304b50abe38e819f1132215474a82310bee140416782a5042637d47448a03166e2c5c56c93cd164d0a965488a7f14ea1304530400b8e7200041dd8345150e0e94075800b1fc21072150c51b238100a61dc8028835f1cd411e86cb0cc9020e5488a7524ea29e2014cf11000200a439a8083054a19a4150880b014606bc0f687431626170c16d42a185421564117408380023c4404182af05661c740f682078cd20b82041c0831e221c74334820705c30b843ef42079e22081a170cb2115da2c4c2748476840f08f440c82168107043c161822f047a085a014c08300520a940878f11040e08c40cf82db035d0a9678882a50fbd0b6e105810f15623c4438e8897275e226443b886910aa49b4062846b0596152c2bd85a68597082c000840b106a08949ba81f90d2228fa103c20b00021c746a283b31016081c205883505261ce404787c48053020c0008f11059600a42fb8231033e06bc15087df05b618341d980da85b7043c5588f11087a3c3c2bd871d21023f141688213089a37ba168ca9114ea0f948f042a19e220a920d7cf110cd20a945904029821e2ac4324851b07661f845c78029045d020e0008f110e3a0a8404182af035e2cec5868b1d23c20f141d98ac8835f0004157819f275e21a41d98001056614740878f1104ba072c0d742b3821e072c2a442a19e220aca041c2d10766020c06d860c835f152c066c57b019319a416d4083821e3c4478785490462067c1508dfd0af61c7484081c5181206bc0648083019a0a02168cf110a360a8416891c085434a6c33482a116610b460b2810f1aea3c441d98d45081615ec000871d05c20b443848353066a18fc5608ab915ba22c443c42e1821e35d4788851b07660a4c000857b0e3a059416893af0e0a21a431282db047a09ec3ea837a85b72bb448c8e7285a32a4453a8a610b962fc2167ca4914b6292c47d8a3c85973c4438e8a4f1492296c2c1873f0b960b2c525884723c10b2e0878ab10c92146c1d987e100522e3c52c866714a5097638c87150e2208f4403822b84ba0f7206dc23501b642d20a7c22b0e3505265a7814f15a9017e6168b4e8053043c55886490fc2017c11a8f11054a146c0a4870f0596) (q (ReplayFast.packedGroup 6 0x2772047c08f0826038a047c00900aa4664000808f064a039407380c90cd22a242b68b470e8200ba064c00900aa023c072832501ce19a48cc8b3116262d2c45390d91176210c43480c881cf1ce411e88330fe60134443829681cb039c0728b0881cf2be457a91990b961c9c1dc89e9039e36ec1d89310811f002402a80e301ce206404740e78002039c343808f800219a404740e7a332493438e802f114a29fc53a88a71521038e004805501c6039640c81e881c72be457a91990e3a024458440cd8afa0242064cb1301de03345a540bd8a1e3aa4055407d817a046437b86611dba10cc03e80c880ab0154004866f01b7104c58340cd8b9623743a8407d80fa142425940c99dba1f6c25b40bd84f61bdc4b48a770cc21ab41fb877e814718cc08540918e4e172c39f92552411023e38e92b901de020e64287010e06295c31f40558cde08bc59b8009160e16240008a8f003e00be38e921106ae321200fc73f0e8a2d44a048ad8801729fc8b18a6e8013002c2cb8001005e005c04c800910e2339411a8121064a08640da827902a24e7a004c00b005e005c04c8597032a007c1d883250476020c004823900a90026192827704fe014c004408389ee04d4377401f801600bc00f82350c1a002c017801f047a06542cb80170126000404c871d273e150c0e58167010609d40a886210c3613942e0840b011e208c9978c70811f281c52d909115e5020e14083290e9a13dc307853880ab17f442f401f8b2e000400f805308ca150c0e5827c80a7065404c80170b2e01340a8861b0c420dec27b80550bf900be005802f00a609b42cb88710356045c117405380a6002c39a859701b217ac0418239010f31dc05840838016165c029873501b217ac017805f00fe1de413f407f82a2058431040678ef21dd43e180b080bf1cd42cb80d90bd64e7c38c851f0a3a117c08c89650161014e005802f00a608ba02ac23b0b66178c44a40538b2e21bc11e80fd01220acc0ba936080730004a0483ba805f08bc11e87391d3a028a014c51b020a482c11d401fa73e14742cb841d0a95002e033800b0072015400f8957043a08d443881550a8200a416a891480530c94140401f8016019c00f8039005e3fcc084802900a60ec4118924d0e3a03c410a88991d2a2ab4592820c80a72e441d88287043208d4177870f04120dec14c83dc809f1dcc324807e808f0814029807d284d00be7f981ff005e14741194039803e3fcc005802900aa019c00f8039008e1c74103803907621cf439a81090a361ecc076942911b6013c21f857b02aa15040a983170662000419280f50e3a224c45287f910da03341ac820b05ae48a401540479fe60ec438e8001249a229443688991d2a224c3fc8325021203d415280c90a3603b4a14857b08d6017c023916d0d2a24f4141864304160b5c91486e880ab007c1174039805e3fcc1d88156805f04243b981190c9206b200fc067001608f41578055003e0c949b28270803f019c084805500161bdc157823d005e007c060936506461de421981ae805f00a4033810900aa08dc00586f701222b14157871d005e226442a8e95047a027407880c10af6021c01c837b0d320ef459b8751162d00be157818f005e02742418145059a12da02ac00b00ce042437b8091055e08f439c8055064a206415993750cc24d9409440558052002c03381090dee0244157823d0e3a015439e889710ee039404180bd011e104462e820b04fa01340d7825906f610cc44d40bd8212060c39c851b285244bc76e837b0eb61992048c739068a049c45f40838e3a140439c80e30bee08c40478411136a4a6a02ac1090dee1c7404183b1055e063c11e8055033e226442a8e950e7206a434a82b30a86021e118857b007249ac1bd4083847a020a033c00b0052019c39a808712ae0c940e683b101222ac4111821d0c9208d431b889f04c1024600581f9010d023e5708ae913c62ae457185c302c5021e03380871562414400f822e80a7192439a851b040a014c4b24087845e023c03380290e6a1c7411e94090fe61cf40c18897010e21dc07280910206104462e820b04fa01343658968811f019c1178735031e1b0432984d917e6164c05e40678016080c55880670a92147c08c80250762036a033c067011e080c00581cd01cd03c65998b4f13fe2c5459180f115a9039e205800b01ce082c926829e81cf0c941318912811f080c558800b00ce073407380290c920ec4047814f004a18340c3421593fa2d2c5988b1315a22c84078c1cf0b06144c0b68244811f146c078808e8407002c03381f9839a039c014820303f108365038b1b0b062f62101cdfd20be107430683b1189203220fccd450191055e0ab80c8839b0c9439c823d0fe609ec4198119009a2ac497e41b5843208d459480da829f08640d640678016019c5589051013a08ba078c70f029d027639c823d0fe60ec41598b8a80cf08bc005871d0e7208f412d87f300ce067c44b8877013a0394078854881cb00a439c823d0fe6002c205905f18ba082c13e9131083a1bdc306920b07ee383c3328be311720b5a04ec06700521ce411e87f304b6002c38e862d03521a5404e80e501e3147412e8119165103960cf889910aa08c42a3871b0af60d1401c8c710e4e27b45ec8b0c813b08f431680838fee1072033c0290e7208f43f9825b0016) (ReplayFast.packedGroup 6 0x2845fc876d075e493438e88991ef219cc51789bf142e28ac5c18a228027024c1db8009012602841d7801281c7002407681130126028419e871d075e33dc1db829301ea004c39d84611d46023405f879b0e8e1fac0718117023309ac1c98989057e26ca08bc1e512be285c51582891b4103b60768a0881c718f4133896d144a287450b858b27590236004847080270a4c38e808d002609ac13380ed017e0e4c0718ea0819f1ce404980a105264ebc45a80c3019d04264e38a4f14b629245228dcb147904165128a2f143a0294510408d92be1c745128a2f011a1fd451040138e3a004c0768393137226ac4b38989039e0f1418487d081db0e4c4b7401392be28945178013011a28843e58a1681b71ce466380db06f9039612183dc81b71ce40fb928f200e1bdc11540cf82922cca028cac900a22b040488adc8127002410880ed00120424049800925e60ee400480db01ca4f7c00b92db08e24adc067921f247a02fc8c640cf801203949ef80db03b62d8c55484f90c9a271498980cf0b823ee434a8727231a3edc31392c32129024e049800923de4bcc39f80e501b61c749ef810525b6040408b921f112621140cd850f0a224c4c0e38a38822f20ac2bd859501564c4a082c00927be039423880db0e3a165c099810507624c4c067921f047646347ff8a38820b165c09982708127044c0048105256e47bc979873f0e3a024c96d810114f9024e00492f308e20394113873f01b6165c08b8133243e024c0678073231a3234313845d0135045e2cb865a81cb002407281098ce6282a072c0ed01c903be14487451d420f8c0f940ed8012044c4b9847081cb03b41d980e4819f11c439c934b019e4faa072c00925e603b406d81091e224f7c1c78a1d0772002450b8335078a1cfc38e92b7020a4ebc0f98747116a46343ff881101ce03bc3218a290e4a0392089c00927bd03b600492f302260d1408b838f07621cfc00489370e3a224c4228875256e036c23880ed231a3d9c8b7840b16d22872076cbf901d9045e00492f3126e4c4c38e85830121044e0d3810980124c4c979873f126e4ebc45a838f0211042e45e87508213130450b4105871e2822081c2930e3a26fc50b8a2f1442275451140ef942e05f44cf40ed8aca2872073c73926963a8c4de40e3858e262206dc00920fd033e76e90ba814b36b41f2856e80271c943938a1e8013000400493770025020e0b693ca80df029423f84f30101019e34c8c70805f1c9c091401380260004004802f0002002439c823d04360ec411284b08027002403380010012004c03784410eea02c433782950d6e1d34164406f801208f41bd83dd05e625c2033c001005d01561f28d78802700040048013005f19a44d883911511004e12a8012803f08f421b909f0d6e255c3a682df0dda035441940138012000438e801f0d0e019c009874128122a1c8e583bd005d004e00f80130d0e1cf4000800910320152033d1c91515015638e8893113221d44228e95054a0e444d585651325004e004859f03da1ce410d823d0a86004c1c0802507ee0a2a017c8991d2a00bc1c8934714fd00be4d587511335007e00080090cde0a52009c34913c900260088013068a002439a82168013004c1d8801f00260d1402a8009000200bc033859519be31dc44a85e709ee1862033c1e908261c743348b132572020a017c22f003f004c1d8805501fa0024000801f0d0e03c49268c5700ce00bc53a8a690afe23f2017d24d0e3a225c449802f10ee1fe44228bc31ece0d5c0674067a49a1c745378a451606225c1099278803f004c54383d1077a015407e800901c6019c00f806f0cae104c38e8893108a1fe4067802f06ae04042bd81bd013617b437d927125c901be38e8893108a1fe462b80cf020201ba067c5372456143c93e401f8cde007a037c3b30bd9019e00092b480270154004806f0026019c19280db0e6a255c5c681c90d8e037432280cf0c72013416484231f3600aa06dc06f00ce0c94009800903d21bac34a80190cd22c4c5a58ad1078a44e483d918080cf08bc009c06f00260c94073401380aa01bc009844100cd004e02a80fd0012000414980e307ce19bc5478b1716a20cd42bf8727002501be02a800901b601bc39a8957171a07243a680b1019e18e402681a1106610fc3268c1480df036c02a8009000203b4523800900aa036c07681e9052600041b180ef0a9a06ac0e38225018e108c62b815f005e1c7444b883711323de4334846312962b4452992b916422bb425184a912620cd44cf8d2902e205bc236806f050a3df2063c001047e031a077c2930cd22c4c56891390afe0cd400940ed8526000407e80f118ae03b4537802d805a29d2076cc3b01de1c740768ac116360cd41e28c4e81db0a4c287857f243a2bcc5208aef01da2ae2078c9c50c9a1ae43a640ed878a03b2077cb09148a2afc5d18b03078a0cd4313826920d21a5408989c515bd036e117800900aa03f433780da81db0cd462040db81c6000438e80db162e4aa4041c57f0105038e3378b068193143c478408f8e7e4d5a02ac08f00320154047812b01c60322072c71d153d038e00086690e3a2cc495c84130b12020a064c08f00aa0024064895710361d34058804d106607a2064c00900aa023c584801903d208f434390c313ca4ee49628b03157e4c445d183310d2a)))) (q (q (ReplayFast.packedGroup 6 0x24587822f0e4e00243a491d3003e478458f899d1e2d001600783b9001200a48e98b43161e2cb4002858300ea01dc117402980a20024012800f00522c3c027842b045e092c5a2873f150627e40648afc809f003c01280290b2e21c410c8235068e03041368263036a4e7c027870f06f6082414e83dc80a30ee40074029801e0ee400491d3165a2c3c2c18b4309de0144117807700aa00a203bc4ef0b061d2400f810c80a300245968b0f0b06474c277805100eb2d141178055a812063c3e6917113f10146007874900a21ce411e809d0fe6106403e4051801243aa014cb2f13f62c445428aff09de4452012c009124500764ab81c8801f003c0048bc480270f94146400f801e002400991d3150600248ed81c7163e06ac2ca8c7701fa2cf400e80c70d2e2bac5a28141167e028c05d8374803b00248ed80fd045d004e004800f003a00a40098a8300122c3c57e850f23b615fc0128051167a03c440c868718ae1f4c813405195fa15fc0ed872b085201445a2873512ae2e342ef81c90162170403d8c571e01014639f8afd0afe143c44c9027109a315c3dd90da804b0024587857f0a1e29445a1822f004a00e4a04818f159a015459f402580120e444a0894506c600945a2401f8012007a01cc7430e8a00e2014c00f003a0024541801723b50076004800f00522a0c58789f900a22bf4080857f003a2cf440c86870fa602aa00ec57f0202143c29a8841109a3de439584291e3a170403a8b450e6a2e349099215003a0ef456681b320d101d62bf850f0e7e23c2028c0091506476c4fc8b0f14a2474c0078597013204845a28aeb0e7e1c9c03987470f7e01440ce80f506ae35d43538b1f07c64782028c1c507ca49c430d40298012003c1b1802900262a0c4a2894114a22c3c4fc8b4315fa0e4428781010afe02ac0128b9d0e862d1401ccacd172e2c7a014c009001e474c5418a51161e27e45a191db0b2e08bc437827300722bac5a2807309d61cfc44984a90052214422e84470abe2c7a022c9870e9d00c63a18030803f0ef4543811e801f0024596800917760024541804500ea01dc00780510a4217bc00f84271a55014600780910e6a1ecc40c843f0b3246643908009161e2cf457e84290e562e0400e8051167d00764ab87350d621d742e0801d18b23c02048c00923b60b6c08782c2801f003c0048b4280eb002403a8a26811b160c274808e80eb011400480750af6160c2c7941d1aea2c3c4d782af1fe501d6004800f16862d14390807515fa0234587812b167a024459f808b1fe20d148bc409180122d1409591f30a421cfc048834519be0ef41d58aeb17ba3c5c2b089f8812300245a2812b23e6047c15892711a55023639080cc811706cc59f86290d4227c203ac0090e42476c0458009168a0244587404580122a0c0048045144d015619a87210f2e0d5c0774045808a003c3908009163e2d0c8ed80550b06507458781ab07c2262c095814b00e9015600491db12ae1d0c0468afd0a2202f44fc8055103602c40ec804d16e2056202ac51110322c3c59e85c30e56436c2148f15109e2144780805515d502f6288874311e1023600491db0e420b6c1d98f11159a20645878335167a170c2898f1d0196213c311862910ae2cfc2eb8a00808b00245138721008a0232049c7251b7501160cf8009163e01142c1941d01d22c3a022c009168a003c5a18009110602444348b0f008a04ac8f9408d8012476a007c675001d022e0998ff2801f003c0048b2c801f003c03bc009144d003e27780770e6a00248e98a8314a244dca04823d159a1d1419a87470eee204434a865d10c6003c0d9940280ef002427791d314a22d1439f866b0eee2cf434a86990e7208f47048b3e80db0aec70b40558816215c43585a680a318a405e404580aa1ee2012c73f0afe143c47887270622494481388a5112e1d1c05e80ab082a103442987e9104203dc1ab8e8b058a07d43b587670f46204c3c280772206419c04583eb0eee04941e281c3088e158a009c71f0e4229b2004c0090126004c00d90bd075e245c050895d14220ed41e2806d11dd004e049815d01260ed404680450026024c004802527be0144050924d04161c741af80bf2522074462b809b1782189c5e140bf875e13e494781bf051d014639c93df075e030a012c093008a0edc0048013011a0cf4050871d075e33dc3c5829301ea041c06f8b8f0dee00943ec840107f610140dc8ea30d22040c9ef93ed18ae099c6f081371745011604983b7011a024c0048045067a331c8494045811a024c19e801300a202fc67b8371180201149dc40bf867a29c2028c093076e024c1da8093011a1ce419e800900a202fc8038380817f024c19e9093008b090c0498cf7075e1ce4050804512b501460048051011a1ce4049833d01420ebc12380bf0eda19cc08140bf867a33dc07586410fc901460048093067a023439c8381048609041da83af05564d2c9ef401381260ed404980a10026347c0ad82fd02e5004e004811300260234028809301420cf41d780da80a3024c1db80a100121c741d78cf70f160a4c067810901ea04143a3805104d6099c1e0401381260edc08980e304160024076809301421c742388013075e1da405f829326661d1c3f5811903ca25b44af89bf143a285c51580fb0512335a009c0130e7600240768093067a) (q (ReplayFast.packedGroup 6 0x841d981eb05fa0b645ca8cfd211237fc3ee85b7230e1c3c05093950bfe168c03183b90d1a01d403e8b5b2432315c01180bb01660f3c05f80bd007602dc18680d11c7502fe6d8830d18f102ce3348a5080c7134c38881a52195008604e85e50ec62e542698711219637fc2db870f272a018c0c180210d1a486403ecaa9045d018e2f28049013a1d8c26987110b6e4e541ea86e301aa0562020c04113d901262f293ef0166012403e80630142047203ec183225d018e05080b3013a17949f780dd04a5012603e8063075e02749ca905700921b245cb82530442033a03ec5e500c615445ca84d30ec61c448658dff0d19018e04e939500c6179455484f300fa1c442db8b5b0142094c05993ef01ba02fc1b540dd8b2e046a03ec07d0da6134a031c0b3013a4e5406e84d309ae018c14d40dda72a094c2f287110b6e028406dc0d92431018e04e85e500fa134c03186d281b304b42cb8130816702cc38881a3219502ce2f280b302fe001417440b38bca1d841d980b3000a0b72059c5e50b76134c04e807d272a135c05980f3090a3792059c5e50bb602ca04ec005045e027406d809d01b208ba06dc0a10bb6179426987110b6e432c07f83d9015e009c07f813d03b6157206cd0570d7a034e3f88026813b08bc2f287610ec61c4435e86bf219602741e140d18382132c2ad892b24ed033e1248042819b0e9c17440cb8c86031e0028a96818b00ac51d40c38c4e026a05fc51b0b7247546a240bd995232b43258c8e8177380c73c864b1cd902b6517800501a102ae27f867a8013001400440a5800a4a0a051c38b012102760ef802681331654013402b80562aaa049c58917b102460028aab000a19cc5094029825e009a00ac0151549009e01480268117001438640878e3a0312011c023044901fe0ee807d8bca134c180876080f71c7444c4037878a00da03cd177151d01de237838880eb00145f48473000228a2038c729079a1ee202fc00506250176390939c805300040144057800a48ca02ac9db02022a82007c00f097d014e0028a75070e2a8a028c05d1edd013e2d185f6809b1c7c0664047800a0f6a021c00523ed00a600292dc804f00148474025800a2fa200ac90b090a009455a93eb155e009c0f18ab70e7e005451d802915561894015804301362a84205851b07e100a60148aa11556010e01380151476009455a81e3156e1cfc24293eb155e18940158413013500a601380151476009455a81e3156e1cfc24293eb155e11442058aab0c4a00ac04d4015804a2ad401381e3156e276c00a8aa7090a4fac55783b10032094455181cf0b96024c2b3857b03fa2a82013c025156a0ecc01383b905f1009e2428025156a4fac5578aab0c4a2adc39283b3152e06341db8a5d066a009c51d802b00522a8428d8b731502170412892a68053005455383b3152e0cd42428025156a4fac5578aab0c4a2adc3928745005601e4841809b10d21434205852f03a900562428025156a4fac5578d5303de4fb40238aa300860edc51d840b002a0ecc52e8aa1152e143c55580290c4a2b6c4394047890a07bc0a640398e12034a01bc7210e8a1a641c4939d113222d47bc87530b4a24c2015c213041e29740008a128053084c7ed40258cde2aaa00ec213066a0a247b3887310f63de43f58b6f0735005600b83b7211d003e09d801480133f2450a4007862e4862002c011000e00140048d1f02b60ebc05080e4801300dc0024007801200140008007003a009408386f70e72003c0118a9a801f001400387390012000400e802502220cf42ea800e804b0014003833d2126001419e80ad06c1003e00480050002001c014801d020e099437b811101420edc07a802b0e720cf402b832f0286097c17293ed067a00241d783b5048e003a003c005076e001a00fd2d31436287400f8a20800f00141da8009004a2bf400280a1168a2c3c003857f0e7e03d4055402b80122d145878afd014a2cb2003c009000a000452880250052028419e83af06c200ac51381f7041606dc1c289f9167a2d145878acd06121a9c0458aeb09f2074c0038b1f0d2a253a012c029000a02840128001075e1e2c08883b50056038494881d0805700245288a2713f22d14587811f165a0c243a881cf218d00a601a8004804b0004004801d944e0e4c4d7400f93f22b3458f8071036605b46be400580122f140078019000a003c0148009064a248c012873512ae2e3404c801d0fda1b1c21f80dd0c7213fc02684230055009600280091246003c0148b0f168a1cfc01c8afd0856143c07c802480730c940048597007208d410c81b504f24e7c0298ee919c900e62cb8017076221c44fc9183159a08ec1cc8b1e805300245878b2d23a6003c01c8aeb00522cfc3a088a510da160c3f383b913f100a60048005005215b45a2403980120014587800f165a00a45a289231506474c19283b913f200e457e923b222900e600487ed167a255c1928223167e18a41d88acd066a032c0238b1e805300240078b0f00122cb42e587270b061d240048b2d077227e40e78dbb0762047a00fc40f235500160048029000a007c0278b4500122c3c57e850f085600e4012404f803e00a439f8009161e2bf4287842b004b4944575401f80120094002800f0052165c00f8b450e6a017c06c85eb00fe17ac1378086803f001401280290b2e) (ReplayFast.packedGroup 6 0x22c8e190f90d2a041c034c0750296194a028c103001604344e981251552276427c8a91038a15ec39f874711321efc42a8199032e01a407a8acb096a102c23583bb01123c0c2d78a6f20e629d2005c9d30046073c0288a61001601e404288830e8e22644e188690f7e215407a80e9110a01a409d807d024a2a4406885c71af240cc09f857b03c229ba068c0230112044c25a815315f502260a580fe810b00443a187411516016c0a5814702261c540a182010d2101e64e98023021a28d453480dd14ce1efc3a3873f15220494045831100f1002e011810d146a0594005873f0e861d045488a8b024a022c188805b14d2037403cc4ed010a2ddc8a18b5c80b7052c0a8400b82ca014453089d30046073c0868a351106225c40f87e90016016c0688a6f02a2018c0a5850d0e32054c07f87970116064c9cc8b55077a0a0c1d6405b8046040c44188b5024a2a442e38031a2ba035a005c10d13a6008c0e787470f7e225c41b816514d203740ce8031004603440058141029a11ac02d400b804629d4005926f0fea01e2018c9d3004602240188a748113274c01181cf021a1d1c3df80dd033a03d45348a351106226442a8897106e21a40448a6f027a466c30380799522049403c413d93a6008c44188690b4a47fc4fa408993a6016c2d289f50af6344a02dc4e9094901464e98023039e043451a88f5072e1d149ce88930e8e207c45a88750f7e2044074805b15220f1426093990fa2001453a830f14ba1ca4748833b1116470c44890fb26520ae404485cd0b9e01440b2816b027a00e40ce8a691d4e017c29885c70282053423582912469016e1cb812500b5054e0a08119001504361d88a610e8a010c0ab87471022274c9ce8869004605540a9810d14ea05642e0858313e90566021815502ae0ec45308745024a1d1c408808b13a64e7401181cf02a6043443480630232002c3db4153876229844e9816d02a5055e02183b114c21d144e9800702da1d1c408815282ab0ec453087450e8e20440b281539322035a031c5b900c505462dd8062829f16f4031414d8b7e018a0a5c48500c505262f08062828f0604031414582fe018a0a1c52700c50506290806280b303a41ca402f8e3e00ba021c13b0116050434a8059008505060a091d315220ec453083c51c250506548872901ad04f62e085c70b96018c2e88a74827719bc02f405b80b604ec15a83de82770ad49948a610e8a04ec74880d682772044069805e826f04745308a911052035e0028a5c810b049405089d301ba073c04280d70a0e31fa093c35100ad038e2cb887080db049c0368c97056e3272036c0e300d904d600080aa8267274c098c387016504be0748a168063160c018412d822e28d2095c33506662a5a094c5ef00c5049e6f18c89057237a2092c973024701d4334805e824303a450e411d800a0474559411f916a3c3208ec0e9070e28ac0008a8a82374c0420982132455041e54881070115046628d8062822b10f476e93ea822716dc03140d1a25e018a03ec0d1145900961dc802703b60ecc00b802500be045c109800517560d4404e829300ae01f430d85c1082649cc37d809a80fb0d44149807d004e15ec2ca8113022a014a08bc0052361045602f80570826143c90e8859014a018c5548ccb0bc61a0a089c3510207040c02f402586a20ecc02f80050cd200945318102821f1c8444c410da27a018a03fc4e91f89017e02f800100fd042e00080ac800f001c03141078d322a2a079c82f01e503b634a869b01d9018e08380628213105c383819a820f00040748a22820b105c04d40d781ae079a081c66f011503f63988075014219a403f40fb8142022a00ac015156503e6566821314c103de0508001145e083c5a240a381463d1a079c0a31f7503c6051879481df1a6434d8a8b01db504403a40eb8e7e2f7a074c38b049a024206ac0d520d1039619987fa81c70ae415e8de281c3280c4ff8699140d037e38f874681bb29a44e980731469036e00b802681a71c743a340a381a60e1c47c8001014623a206ac8110215034e002890881a3000404540af815e0ab2067c9e3039e2ba203fc07f150503364df81cf144902fe9518147163502f60ef84fb03f5023e2c1808e8177171c92540b7879a486a059c00513b502c6002836881570014173409d800a4a2204ac005245901fe002917a80fb001480440038d86000a031c005250101263a189d480730f1401c403b82f64f7a011c00506d900860458001014628b2003c00700422d4c36685e505d6110482b86570045001e01084410bca095c14d82eb0e62001c24880cc8047034c9ca4007807600845a986cd0bca095c27884410e62415c37c807f000e1c642db8b5b0162195c6a280d5240e43d450c400780421cc482b83b30df213c42f28007012a0ba2003c02300421be42f282570e62001a011c0210e620ecc2f292cf004616ea01dc5e527de0284024811500c60124002802109e225dc37c803b0a361672031c049000a17949f780a100421cc45b985bb023a05fc0c54049800a179401082eb0e62012406685ba809300842788153272a415c2f28257000a2d4c366873100761c6432b8006807702840108b530d9a179412b84f10e62415c17486572556036a011c00503150086010809d272a415c055822e8043009c2f2876309a61c448658049013a))) (q (ReplayFast.packedGroup 6 0x12c4088881023a490445a8699078a03a46cb88c300ee1d4c37f872708d617049a28165029a0504014ca210002014a00fc0050766007c1a8802900ad00ae141818500e900a6003801f06a2022c00f812b006200ac5d583b90e8a1c841c38ab714760c440f9811d02ee220c44c8897005220543fc88b510aa3de43f493450362011424c8015018a02ec0c480ca808b00c400f8351025600ac5d583b9070e2adc3908745147607cc44c8f79268a059444b8837023a2a7402280bf020a2a740a08063029e05242358aa701ae2222022c7450e42037c0258e13102220dc34a869b20d201d4141862d0d26017c23584170aa900ae00f80070dbe007c39080310e8a225c3f4804507720e1c51d828900563a2a022c01f0e421d1444b87e9023a0e1c0228283009a0ee4062404d9d160ee451d4045a81e44da018d2eb003f007c1d9811314c100b60a5862d0ca61a4434a82830089007e1db83b914ba001c04591750e8a22647bc8e910506220c45a8397265203ec07c80ed016d006607d809c800f049400f9175000e006454880230e7e220c44c88b51ef200741d98a61098229d40028a5d00e24574097805a803b2a448ba800b0b8200c200cc01f22ea00b43a288991ef2453443b805d116a00640618125013a04b400e805e80730e1c062402d8032001c00f812501ca021404e8057012a01340294019877202d400380190129001e00f80570186007c8ba812501662a440168a61078a00e453484f9024a2a4453083c50086001c06885c10236002a01cc007024a010c54880e70b820342016c1250086001c042802c803b084c00e863f00720472059c01f024a027405987450186007c8ba83c5004a043c4528f79109224c40b280ab0a6e4da428686fd24e2018a059c01f024a0274012873f0186007c8ba88a5070e212400280b3152e03f41d88085154503ae0028baa8187035c05ac01f00ad006600f9175024a0ec41498893108a02d46ee801900a502d600f9175021a02ae080813080b71704061401f800204940748091143a28bc39483c70e3e1cfc1da8a0900b6286c06f88111c261a541db80ab016a285c042801e816b1cfc38f90fb27e60474141868f08d6491202dc3b7000203a41da8a09024a28bc39f8a1d0e3e02441e3872901563c5c3a385c11022016c1d78a1680b70cec0759337016a059402d811c81fb040407e411b8ef6009a07dc13b024a03ea084ca6101cb001497540d38e3a384c37e8a988187050403140858766021204cc00501a5025e537809380020482042c0930186021404c882a810b024c02f8125000a02141a8801124420e1c04b8aa1156e031420b873f01ca03be384809a81cb105c1ac92310ffa212408440c3802202141a880050126030c04b8125156e1cfc550872100be0314452889310921fe408d901081870e1c0424093827603bc04240898b820542042c3af002229bc4e991750016170404285e90252008c3a18092810b00448ba800b0b8229bc03eca910e7e4f8445a8030802304dc008403b823a493406140118a322ff400c805f0cde001401d8ab5018a049455b873f0022022403e40118076001402f866f156a049455b873f0032031403e80c10032048c0088bf9069a30ea01dc03b00020064091805f0cde0044042811d17f20394060834d1876022a072c03b0002017c337808b0113048c3578179103902160428019007600041c38a34810b00ec000805f0cde022c092808900be189c3a0803b00021c74002809b042604f201dc0050076047402f86731426006450485191a26150c07a840b01ca0214505413d95221ca407f41378b26009a07fca9101fe49c400540f7814203dc52d40ef86a2022a073c043146a2a4400388991ef204dc02f800b0766039c61d812281cf298408e930d146627441cf846b01dd034644c8e95146a222c78b8a5d0dfe1c9403a80d101ce047209bc00b078a0ecc530412f82ca05144c88a608227000409741058df61d0c02f872900ae031408240ff878e297205dc7430b8e466c05d92e308d6075a069caf301a6470c54e40fd8a1e14da07cc0e901e328bc000809c81df05940a8406980d231c2041c9db01062a5a06eca9114ea00bc53740d78826017a069caf10d322bca068c05f0c4e474c04d81f301f102267888026810b1824013407d8186047203cc1190a8901668d78c211675014608c81128017043451a800b00a229a406e805901160c44003889905823a54141800514ba01e454880fd0eba1a54275877680f3022c8e1869501dd001e39f8743000e2a4202cc059024a0434548873f0016017c02880dd14d2071420891bb0951016602f810d146a014453489d3024a2a4439f80d3112e20dc3df93af116a03740cc8165000a29748ae8411249211ac2d2815080a3002c028808b024a2aa454881c500be1cfc9d7881f116a001452e83c723860fac34a83051f2d0146005810d146a01440038743204a207c02c877709ca18740e29399077a03f43b040598d2a03f43ae4051821a28d418886db00a205944e988f515221cfc3a3889910423a5403c816900fa041c34e869f01da0a0c160819100d64e6407883c70052201402c407da386035a03cca910e7e226474a889711021b6c51a805b02a201a403c8a8b08d604dc52e88c30cfe0ef4141907880d32a440458695020e1a6c03440799522) (q (ReplayFast.packedGroup 6 0x17c33980030026286c000800880270edc02f871d000e00440468052801f017c339871d000e0044006808d0051003602f8673000a005a005c05f0ce60014007800d07660054009800b002f289400080228027005400683b3000a000c02f871d000e00445708ae9019e004a00ac00f001a0ecc091805f0cde000c07d8af314b600845a88a07082200ac01d400f81f60ec4075400d81f603aa005c05f0822000c38e84e90039002600180a4800b03ec00580fb076600241d9800d000a00ba006c0fb0766000c006805f001e084c0528131082200ec0158122801f0ec4096400d82060ebc07d800b80160edc004400b800e001406d802f000603ec02f871d000e00440138025013a014c098800f0212165c024811902e9000e00680fb013a001c001805f0e3a0044011800b00a6004e2c187f48017002c00180130046073c09840138006002c00380fb00be1c74008802313a62a4453a8583039e1fd2006c00b01f60022001c00b000e004400183b1001a00541a8801300a23b740074015800603ec00580090085004e07d800b00060ec4149805f00f63de400283871756020a006c00b00060ec40038011002641c40068035001f003c0844013800e030455883b501b100360018007004e165c05e89d90c9a416418f82d30019000e00580fb0012001c0018011004e165c060812d0026006c0328061013e029c0549059044a0cb421c806c8027017c0968007004e165c060800b01f600440718005013a014c05f802f002601bc31a8439001e0424154869108d6052c28985d3010d004e109873f000e1c74018811d000e004402985970232174c033808b09f2276405e8c990101002e00580db000d002e07d83b30026005c00583b7000603ec0038011152229d45308023265213042e58583116a22dc404885121c6267a005c0fb0026005c1d98007002a002a00bc3b500850056003801101f601640278015076603ac0018c83022a011c72c4015876e040a009c3b3004a005c1dc80148017002c00984e3015d00561a880fb000e00440028053021204b40118bab0029005e1a88018802b017c19a872701aa007c091400380060ecc07d805f0e3a001c0028027005a0edc00b8014805b001c00183b301f600145d580110526017c1a88025013a014c0118751275e22d200fc71d05121ee4016811c8007001c00280fb0012017c212800f02120ec4096802f003e0464109809d0e7e004402980270e3a224c3fc80310046172c019870506b2189431380f500ea047403c80030af601fc052403380be1c7407d8009013a1cfc0038425001e04241d8812d110622d40088053004e00140178213003e046401880230ea2228417684cd0e8e1efc098803f0e120ce419b8355013646a41f78033079601ac05140318e3a224c3fc8597273e150c07a840b01de0d62017c0fb000e004405f805f0e3a03fa00fc007002203ec0048053013a174c2898425001e04241d8812d000a02fc02f813104261cfc01f871d027e3c5c44b808718e206ec1f183c90fd20fd426281f10d4e0b1433c847500d603ca007c00501f60e5c1ed8bab000e00440048053013a02fc013805f003e165c01785c1001d00be003800501f62eac004809d002202fc08f80fb0012027439f93af00bd007e003801100a61c748be80228013001c0088005017e009c0748001075e04440588a2f142e002400f811900f24e942bd80cd0f922892010c0fb14b6008402f402b80e64fac9a5846b050620ec9244021842603dc548401f800e00445108399137d000e0018012803b001c008873f011e01042544015800e004453a8a910046297409c8a60802700442fd800b82960142003c0070042007c0058721003a03ec015801307620a4c3a383870ffe02ac0654013805603ec00e801f00161c841a880130cee00141c38131013a04b402a873f02ee0c4435387f91d422a740658283002a0214076802f00a500ae005802b000a00e2015c00b003e04c4005872101f60ec414988a510921d1c4088013003a04040228387000a2eac54b9069050603b401b401d824e002e04b800b0142000438f8013003a0a4c3a3881101d202445178a17282615a40158e90803b0ebc005c71f003e002c2e080fb00f9004e07d801d003e001c0098031007a04d44e9403d800e007c00e80130062047438f803d0d32042c083403d807a042c548403da48222d48e180c70e821d1c4089241116a0f141c48e130ea611ac37f85c1268a05940b6815080631c7c08e87410e8e204492088b50062011434c803c808b0d4404e403d8e8203ac080871f114a212401bc0d300bd00c608e8a0713be03841e28931006e0e243a9816508d60222009c01f00620004099801d0e3e04740039241116a004c04c80310002007408e8045003e1c7c00383b1248222d404287410096470c01e800b14ea03742e0872700d100f61d880850e82040401e80051545012e58d8a91257a0322022c001023a1a6404e4031823a00c434c80ac8063001c00e871f023a0ec4920888d0e820214452884901721b9422c867508c6436451040138026007604980568027047438f80f90d3200c40099241116a470c063401381f21c7c08e83b1010a490445a80131b2e001405f4013823a0ebc00f871f248222d400e83b10e82007c06f87bf022e004c0984031823a03e438f874101be) (ReplayFast.packedGroup 1 0xfb00be19cc078800b000a000c0038011000200340078ae1019e1c9c2c187c88003017c3398005002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38806 : (runProg 6 (evenMask 217) (s38806,get4 s38806 0) p38806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h60 h64 h66 h75 h79 h94 h96 h100 h114 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s38806 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3582,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z5053,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z6835,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,Z7606,Z2459,Z2459⟩⟩,⟨⟨(R Z295 u66 66),Z3806,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5404 u114 114),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1902,Z6942,Z1902,Z1902⟩,⟨(R Z2744 u54 54),Z7837,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z459,Z4312,Z459,Z459⟩,⟨(R u71 Z1175 71),(R (R Z5781 u60 60) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2077 u100 100),Z7154,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z2942 57)⟩,⟨⟨Z644,(R (R Z4811 u60 60) u124 124),Z644,Z644⟩,⟨(R (R Z1391 u75 75) u92 92),Z6639,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨Z2246,Z7344,Z2246,Z2246⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z913 u66 66) u114 114),(R (R Z5163 u60 60) u124 124),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨(R (R Z1763 u66 66) u114 114),Z6865,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7655,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z3868,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1058,(R (R Z5471 u60 60) u124 124),Z1058,Z1058⟩,⟨Z1937,Z7001,Z1937,Z1937⟩,Z2836⟩,⟨⟨Z499,(R (R Z4584 u60 60) u124 124),Z499,Z499⟩,⟨Z1215,(R (R Z5830 u60 60) u124 124),Z1215,Z1215⟩,⟨(R u121 Z2121 121),(R Z7198 u75 75),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u94 Z681 94),Z4879,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1472 u30 30),Z6735,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7399,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3707,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,(R (R Z5266 u60 60) u124 124),Z958,Z958⟩,⟨Z1817,Z6890,Z1817,Z1817⟩,⟨Z2613,Z7714,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z341 7),Z3976,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5557 u60 60) u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z7047 u75 75),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2862⟩,⟨⟨(R u28 Z556 28),(R (R (R Z4685 u60 60) u114 114) u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 Z1270 121),(R Z5859 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,(R Z7257 u75 75),Z2177,Z2177⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z723 7),Z4926,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 Z1555 32),Z6768,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2401,Z7458,Z2401,Z2401⟩,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3754,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u52 Z980 52),(R (R Z5338 u60 60) u124 124),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R Z6912 u75 75),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R Z2663 u116 116),Z7787,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4116 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R (R Z5723 u60 60) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z7078,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2888⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z4737,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z6185 u75 75),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2212,(R Z7287 u75 75),Z2212,Z2212⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z4978,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R Z1605 u79 79),Z6798,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2428,Z7504,Z2428,Z2428⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R (R Z5071 u60 60) u124 124),Z859,Z859⟩,⟨Z1706,Z6850,Z1706,Z1706⟩,⟨(R (R Z2475 u46 46) u64 64),Z7615,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z3824,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1032,(R (R Z5410 u60 60) u124 124),Z1032,Z1032⟩,⟨Z1909,Z6952,Z1909,Z1909⟩,Z2764⟩,⟨⟨Z470,(R (R Z4363 u60 60) u124 124),Z470,Z470⟩,⟨(R u32 Z1193 32),(R (R Z5788 u60 60) u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2081 u100 100),Z7163,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z2946 57)⟩,⟨⟨Z650,(R (R Z4824 u60 60) u124 124),Z650,Z650⟩,⟨(R u28 Z1396 28),Z6717,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u36 Z2253 36),Z7364,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R (R Z5185 u60 60) u124 124),Z917,Z917⟩,⟨(R u36 Z1773 36),Z6870,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u57 Z2518 57),Z7663,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z326 71),Z3876,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1067,(R Z5495 u114 114),Z1067,Z1067⟩,⟨(R (R Z1950 u46 46) u54 54),Z7009,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2849⟩,⟨⟨Z517,(R (R Z4614 u60 60) u124 124),Z517,Z517⟩,⟨Z1227,Z5836,Z1227,Z1227⟩,⟨(R u121 Z2128 121),(R Z7207 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u94 Z690 94),Z4884,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1485,Z6744,Z1485,Z1485⟩,⟨(R Z2318 u46 46),Z7417,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3428⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3713,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z968,(R (R Z5283 u60 60) u124 124),Z968,Z968⟩,⟨(R u36 Z1822 36),Z6895,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u52 Z2623 52),Z7769,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 Z361 71),Z4010,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 Z1104 94),(R (R Z5570 u60 60) u124 124),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1993 7),Z7055,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2866⟩,⟨⟨(R u28 Z562 28),(R (R Z4702 u60 60) u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u121 Z1277 121),(R (R Z5866 u60 60) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7261 u75 75),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3211⟩,⟨⟨(R u32 Z770 32),Z4941,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1562 32),Z6775,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2405,Z7464,Z2405,Z2405⟩,Z3489⟩⟩,⟨⟨⟨Z247,Z3759,Z247,Z247⟩,⟨(R u28 Z987 28),(R (R Z5371 u60 60) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6921,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z7798,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4183 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1146 7),(R (R Z5736 u60 60) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2041 36),Z7092,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨Z603,Z4750,Z603,Z603⟩,⟨(R u28 Z1346 28),Z6277,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2223,Z7296,Z2223,Z2223⟩,Z3318⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5019 u60 60) u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6812,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2433,Z7515,Z2433,Z2433⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z879,Z5098,Z879,Z879⟩,⟨(R u36 Z1724 36),Z6856,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2485,Z7622,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z308 7),Z3830,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1046,(R (R Z5417 u60 60) u124 124),Z1046,Z1046⟩,⟨Z1920,Z6965,Z1920,Z1920⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z482,Z4396,Z482,Z482⟩,⟨(R u32 Z1197 32),(R Z5806 u114 114),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2089 57),(R Z7177 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2956 121)⟩,⟨⟨Z654,(R Z4862 u114 114),Z654,Z654⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6723,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2269,Z7379,Z2269,Z2269⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z942,(R Z5202 u114 114),Z942,Z942⟩,⟨Z1802,Z6878,Z1802,Z1802⟩,⟨(R u121 Z2548 121),Z7677,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3880,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1074,Z5502,Z1074,Z1074⟩,⟨Z1963,Z7023,Z1963,Z1963⟩,Z2853⟩,⟨⟨Z547,Z4619,Z547,Z547⟩,⟨Z1235,(R (R Z5845 u60 60) u124 124),Z1235,Z1235⟩,⟨Z2145,(R Z7221 u75 75),Z2145,Z2145⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z707 7),(R (R Z4896 u60 60) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z6756 u75 75),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2332,Z7436,Z2332,Z2332⟩,Z3445⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3719,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u28 Z972 28),(R (R (R Z5301 u60 60) u114 114) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z6900,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨Z2655,Z7773,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4042 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1114,(R (R Z5579 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z7061,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2873⟩,⟨⟨Z583,(R (R Z4714 u60 60) u124 124),Z583,Z583⟩,⟨Z1288,(R (R Z5872 u60 60) u124 124),Z1288,Z1288⟩,⟨Z2193,(R Z7267 u75 75),Z2193,Z2193⟩,(R Z3234 u64 64)⟩,⟨⟨(R u32 Z775 32),Z4948,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1590,Z6786,Z1590,Z1590⟩,⟨Z2412,Z7471,Z2412,Z2412⟩,Z3500⟩⟩,⟨⟨⟨Z265,Z3764,Z265,Z265⟩,⟨Z997,Z5381,Z997,Z997⟩,⟨Z1885,Z6928,Z1885,Z1885⟩,⟨(R u52 Z2679 52),Z7808,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u65 Z431 65),Z4274,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),(R (R Z5750 u60 60) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2054,Z7114,Z2054,Z2054⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z618,Z4785,Z618,Z618⟩,⟨(R u28 Z1350 28),Z6427,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R Z2237 u75 75),Z7303,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3325⟩,⟨⟨(R u1 Z823 1),(R Z5036 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z6822,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2441,Z7552,Z2441,Z2441⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3611,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z891,Z5114,Z891,Z891⟩,⟨Z1743,Z6860,Z1743,Z1743⟩,⟨(R (R Z2501 u110 110) u128 128),Z7637,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z3841,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1050,(R Z5458 u114 114),Z1050,Z1050⟩,⟨Z1924,Z6976,Z1924,Z1924⟩,Z2827⟩,⟨⟨(R Z490 u66 66),Z4420,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u32 Z1202 32),Z5815,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2112 121),(R Z7185 u75 75),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2963 121)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4869,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1461,Z6730,Z1461,Z1461⟩,⟨(R (R Z2289 u100 100) u124 124),Z7387,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3677,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z948,Z5218,Z948,Z948⟩,⟨(R Z1813 u100 100),Z6886,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u52 Z2563 52),Z7701,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨(R u7 Z337 7),Z3884,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,(R (R Z5540 u60 60) u124 124),Z1079,Z1079⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7037 u75 75),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2857⟩,⟨⟨(R u28 Z552 28),(R (R Z4666 u60 60) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u57 Z1245 57),Z5851,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2162 u46 46),(R Z7234 u75 75),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z716 7),(R (R Z4903 u60 60) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z6760 u75 75),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7454,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3451⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3737,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z976,(R (R Z5310 u60 60) u124 124),Z976,Z976⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z6905 u75 75),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2659,Z7779,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z369 71),Z4082,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,(R (R Z5584 u60 60) u124 124),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z7071,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2877⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R Z4724 u60 60) u124 124),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R Z1313 u30 30),Z6043,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2198,(R Z7275 u75 75),Z2198,Z2198⟩,Z3256⟩,⟨⟨Z795,Z4962,Z795,Z795⟩,⟨(R (R Z1600 u79 79) u96 96),Z6790,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2420,Z7483,Z2420,Z2420⟩,Z3506⟩⟩,⟨⟨⟨Z270,Z3782,Z270,Z270⟩,⟨(R Z1017 u92 92),(R (R Z5395 u60 60) u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1897,Z6938,Z1897,Z1897⟩,⟨Z2735,Z7816,Z2735,Z2735⟩⟩,⟨⟨Z452,(R (R Z4307 u60 60) u124 124),Z452,Z452⟩,⟨(R u71 Z1169 71),(R (R Z5772 u60 60) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2070,Z7141,Z2070,Z2070⟩,(R u57 Z2937 57)⟩,⟨⟨Z625,(R (R Z4797 u60 60) u124 124),Z625,Z625⟩,⟨Z1385,Z6585,Z1385,Z1385⟩,⟨(R Z2241 u75 75),Z7326,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3341⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5045 u60 60) u114 114) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z6831,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2451 u79 79),Z7572,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R Z5054 u60 60) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),Z6838,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,Z7609,Z2461,Z2461⟩⟩,⟨⟨(R Z296 u66 66),Z3818,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1023,(R (R (R Z5406 u60 60) u114 114) u124 124),Z1023,Z1023⟩,⟨Z1903,Z6943,Z1903,Z1903⟩,⟨Z2757,Z7839,Z2757,Z2757⟩⟩,⟨⟨Z461,Z4330,Z461,Z461⟩,⟨Z1177,(R (R Z5784 u60 60) u124 124),Z1177,Z1177⟩,⟨(R Z2078 u100 100),Z7155,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u57 Z2943 57)⟩,⟨⟨(R Z646 u79 79),Z4812,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R Z1392 u75 75) u92 92),Z6713,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R u36 Z2247 36),Z7347,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z914 u66 66) u114 114),(R (R Z5170 u60 60) u124 124),(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,⟨(R (R (R Z1764 u66 66) u100 100) u114 114),Z6866,(R (R (R Z1764 u66 66) u100 100) u114 114),(R (R (R Z1764 u66 66) u100 100) u114 114)⟩,⟨Z2507,Z7656,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z321 71),Z3873,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1060,(R (R Z5479 u60 60) u124 124),Z1060,Z1060⟩,⟨(R (R Z1945 u46 46) u54 54),Z7003,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2839⟩,⟨⟨Z503,Z4590,Z503,Z503⟩,⟨Z1220,(R (R Z5833 u60 60) u124 124),Z1220,Z1220⟩,⟨(R u121 Z2123 121),(R Z7199 u75 75),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3018⟩,⟨⟨(R u94 Z684 94),(R (R Z4881 u60 60) u124 124),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u94 Z1474 94),Z6739,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2295,Z7405,Z2295,Z2295⟩,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3708,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z961,(R Z5271 u114 114),Z961,Z961⟩,⟨(R u36 Z1819 36),Z6892,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 Z2619 52),Z7719,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z342 7),Z3986,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5562,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R Z7048 u75 75),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2863⟩,⟨⟨(R u28 Z558 28),(R (R (R Z4686 u60 60) u114 114) u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1271 121),(R (R (R Z5860 u60 60) u114 114) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7258 u75 75),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z725 7),Z4927,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u32 Z1556 32),Z6770,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2402,Z7461,Z2402,Z2402⟩,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3756,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z982,Z5339,Z982,Z982⟩,⟨(R u52 (R u36 Z1835 36) 52),(R Z6913 u75 75),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R Z2664 u116 116),Z7788,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4156,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R (R Z5730 u60 60) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z7079,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u52 Z2897 52)⟩,⟨⟨(R Z598 u92 92),(R Z4745 u114 114),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1341,Z6233,Z1341,Z1341⟩,⟨Z2214,Z7293,Z2214,Z2214⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z806 u79 79),(R (R Z5010 u60 60) u124 124),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6800,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2429,Z7505,Z2429,Z2429⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R (R Z5086 u60 60) u124 124),Z864,Z864⟩,⟨Z1712,Z6851,Z1712,Z1712⟩,⟨(R (R Z2477 u46 46) u64 64),Z7618,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3825,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1038,(R (R Z5413 u60 60) u124 124),Z1038,Z1038⟩,⟨Z1911,Z6953,Z1911,Z1911⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z473,(R (R Z4364 u60 60) u124 124),Z473,Z473⟩,⟨Z1194,(R (R Z5794 u60 60) u124 124),Z1194,Z1194⟩,⟨(R Z2082 u100 100),Z7167,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z651 u79 79),Z4825,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6719,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2255,Z7366,Z2255,Z2255⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z938,(R (R Z5188 u60 60) u124 124),Z938,Z938⟩,⟨Z1777,Z6871,Z1777,Z1777⟩,⟨(R u57 Z2521 57),Z7667,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z328 71),Z3877,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1070,(R (R (R Z5497 u60 60) u114 114) u124 124),Z1070,Z1070⟩,⟨Z1951,Z7012,Z1951,Z1951⟩,Z2850⟩,⟨⟨Z518,(R (R Z4615 u60 60) u124 124),Z518,Z518⟩,⟨(R Z1229 u96 96),(R (R Z5837 u60 60) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2131,(R Z7209 u75 75),Z2131,Z2131⟩,(R u57 Z3032 57)⟩,⟨⟨(R u94 Z692 94),(R (R Z4887 u60 60) u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1487,(R Z6748 u75 75),Z1487,Z1487⟩,⟨(R Z2319 u46 46),Z7419,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3430⟩⟩,⟨⟨⟨Z162,Z3715,Z162,Z162⟩,⟨Z969,(R (R Z5290 u60 60) u124 124),Z969,Z969⟩,⟨(R u36 Z1823 36),Z6896,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2632,Z7770,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z362 71),Z4020,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1107 94),(R Z5573 u114 114),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1995 7),Z7056,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2868⟩,⟨⟨(R u28 Z563 28),(R (R Z4703 u60 60) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 Z1279 121),(R (R Z5868 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7262 u75 75),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3231⟩,⟨⟨Z771,Z4944,Z771,Z771⟩,⟨(R u32 Z1563 32),Z6778,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2407,Z7468,Z2407,Z2407⟩,Z3491⟩⟩,⟨⟨⟨Z261,Z3760,Z261,Z261⟩,⟨(R u52 (R u28 Z988 28) 52),Z5374,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1871,Z6923,Z1871,Z1871⟩,⟨(R u52 (R u36 Z2672 36) 52),Z7799,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4184 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5741 u60 60) u114 114) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2042 36),Z7101,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨Z605,Z4761,Z605,Z605⟩,⟨(R u28 Z1347 28),Z6313,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2226,Z7298,Z2226,Z2226⟩,Z3319⟩,⟨⟨Z811,Z5020,Z811,Z811⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6818,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2435,Z7531,Z2435,Z2435⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3608,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R (R Z5100 u60 60) u124 124),Z882,Z882⟩,⟨(R u36 Z1726 36),Z6857,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2487,Z7627,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z309 7),Z3833,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1047,(R Z5425 u114 114),Z1047,Z1047⟩,⟨Z1921,Z6967,Z1921,Z1921⟩,(R Z2771 u125 125)⟩,⟨⟨Z485,Z4408,Z485,Z485⟩,⟨Z1198,(R (R Z5809 u60 60) u124 124),Z1198,Z1198⟩,⟨(R u57 Z2095 57),(R Z7179 u75 75),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2957 121)⟩,⟨⟨Z657,(R (R Z4866 u60 60) u124 124),Z657,Z657⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6725,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2272,Z7383,Z2272,Z2272⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,Z5204,Z943,Z943⟩,⟨Z1803,Z6882,Z1803,Z1803⟩,⟨(R u121 Z2550 121),Z7682,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,⟨Z1075,(R (R Z5504 u60 60) u124 124),Z1075,Z1075⟩,⟨(R (R Z1971 u110 110) u118 118),Z7027,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2854⟩,⟨⟨Z548,(R (R Z4642 u60 60) u124 124),Z548,Z548⟩,⟨(R u57 Z1239 57),(R (R Z5848 u60 60) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2157 u46 46),(R Z7224 u75 75),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z710 7),(R (R Z4899 u60 60) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z6757 u75 75),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2334,Z7438,Z2334,Z2334⟩,Z3446⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3722,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z973,(R (R Z5305 u60 60) u124 124),Z973,Z973⟩,⟨(R u36 Z1827 36),(R Z6901 u75 75),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2656,Z7776,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4044 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u94 Z1116 94),Z5580,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2010 71),Z7062,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2874⟩,⟨⟨Z585,(R (R Z4716 u60 60) u124 124),Z585,Z585⟩,⟨(R u28 Z1290 28),Z6005,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2194,(R Z7272 u75 75),Z2194,Z2194⟩,(R Z3235 u64 64)⟩,⟨⟨(R u32 Z777 32),(R (R Z4950 u60 60) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1592,Z6787,Z1592,Z1592⟩,⟨Z2413,Z7474,Z2413,Z2413⟩,Z3501⟩⟩,⟨⟨⟨Z267,Z3775,Z267,Z267⟩,⟨Z999,(R Z5384 u114 114),Z999,Z999⟩,⟨Z1893,Z6934,Z1893,Z1893⟩,⟨(R u52 (R u36 Z2682 36) 52),Z7809,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩⟩,⟨⟨(R Z436 u75 75),Z4284,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u71 Z1163 71),(R (R Z5752 u60 60) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2058,Z7124,Z2058,Z2058⟩,(R u57 Z2933 57)⟩,⟨⟨Z620,Z4789,Z620,Z620⟩,⟨(R u28 Z1351 28),Z6469,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R Z2238 u75 75),Z7304,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3326⟩,⟨⟨(R u1 Z827 1),Z5037,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1668 1),Z6823,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2444,Z7553,Z2444,Z2444⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z892,(R (R Z5146 u60 60) u124 124),Z892,Z892⟩,⟨(R (R Z1760 u66 66) u100 100),Z6862,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7652,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z3854,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1053,Z5460,Z1053,Z1053⟩,⟨Z1925,Z6983,Z1925,Z1925⟩,Z2830⟩,⟨⟨(R Z491 u66 66),(R (R Z4548 u60 60) u124 124),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1205,(R (R Z5816 u60 60) u124 124),Z1205,Z1205⟩,⟨(R u121 Z2115 121),(R Z7193 u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4874 u60 60) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1469 u30 30),(R Z6731 u75 75),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2291 u124 124),Z7388,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3679,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z950,(R (R Z5220 u60 60) u124 124),Z950,Z950⟩,⟨(R Z1814 u100 100),Z6887,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u52 Z2564 52),Z7705,(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨(R u7 Z338 7),Z3885,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,Z5541,Z1082,Z1082⟩,⟨Z1977,(R Z7038 u75 75),Z1977,Z1977⟩,Z2858⟩,⟨⟨Z553,(R (R Z4668 u60 60) u124 124),Z553,Z553⟩,⟨(R u57 Z1248 57),(R (R Z5852 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,(R Z7239 u75 75),Z2164,Z2164⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z719 7),Z4906,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z6761 u75 75),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7455,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3738,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 Z977 52),(R (R Z5312 u60 60) u124 124),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u36 Z1831 36),(R Z6906 u75 75),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2660 u116 116),Z7781,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4108,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),Z5585,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z7073,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2878⟩,⟨⟨(R Z594 u75 75),(R (R Z4730 u60 60) u124 124),(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R u94 Z1319 94),Z6047,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2207,(R Z7278 u75 75),Z2207,Z2207⟩,Z3257⟩,⟨⟨Z797,(R (R Z4964 u60 60) u124 124),Z797,Z797⟩,⟨(R (R Z1602 u79 79) u96 96),Z6794,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2423,Z7485,Z2423,Z2423⟩,Z3517⟩⟩,⟨⟨⟨Z288,Z3783,Z288,Z288⟩,⟨(R (R Z1018 u92 92) u116 116),Z5396,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1898,Z6939,Z1898,Z1898⟩,⟨(R Z2740 u54 54),Z7823,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z453,(R (R Z4308 u60 60) u124 124),Z453,Z453⟩,⟨(R u71 Z1171 71),Z5773,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2071,Z7142,Z2071,Z2071⟩,(R u57 Z2939 57)⟩,⟨⟨Z631,Z4798,Z631,Z631⟩,⟨(R (R Z1388 u75 75) u92 92),Z6589,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2242,Z7328,Z2242,Z2242⟩,Z3351⟩,⟨⟨(R u65 Z845 65),(R Z5046 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z6832,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2452 u79 79),Z7582,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3586,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z5055,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),Z6848,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,Z7612,Z2463,Z2463⟩⟩,⟨⟨Z297,Z3821,Z297,Z297⟩,⟨Z1025,(R Z5407 u114 114),Z1025,Z1025⟩,⟨Z1905,Z6950,Z1905,Z1905⟩,⟨Z2758,Z7845,Z2758,Z2758⟩⟩,⟨⟨Z462,(R (R Z4361 u60 60) u124 124),Z462,Z462⟩,⟨Z1182,Z5785,Z1182,Z1182⟩,⟨(R Z2079 u100 100),Z7158,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u57 Z2944 57)⟩,⟨⟨(R Z647 u79 79),Z4816,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R Z1393 u75 75),(R Z6714 u75 75),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2249,Z7349,Z2249,Z2249⟩,Z3372⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3644,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R (R Z915 u66 66) u114 114),(R (R Z5176 u60 60) u124 124),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨Z1765,Z6868,Z1765,Z1765⟩,⟨(R u57 Z2509 57),Z7659,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3874,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1062,(R (R Z5486 u60 60) u124 124),Z1062,Z1062⟩,⟨(R (R Z1948 u46 46) u54 54),Z7005,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2847⟩,⟨⟨Z514,(R Z4600 u114 114),Z514,Z514⟩,⟨Z1221,Z5834,Z1221,Z1221⟩,⟨(R u121 Z2125 121),(R Z7203 u75 75),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u94 Z686 94),Z4882,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u94 Z1475 94),Z6742,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2310,Z7407,Z2310,Z2310⟩,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3710,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z964,(R (R Z5275 u60 60) u124 124),Z964,Z964⟩,⟨(R u36 Z1820 36),Z6893,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u52 Z2620 52),Z7723,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z343 7),Z3992,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5564 u60 60) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z7049 u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2864⟩,⟨⟨(R u28 Z560 28),(R (R (R Z4687 u60 60) u114 114) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1274 121),(R (R (R Z5862 u60 60) u114 114) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7259 u75 75),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z758,(R Z4931 u114 114),Z758,Z758⟩,⟨(R u32 Z1557 32),Z6772,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2403,Z7462,Z2403,Z2403⟩,Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3757,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z984 28),(R Z5367 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1836 36),Z6919,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2665,Z7790,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z398 1),Z4176,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),(R Z5732 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z7089,Z2030,Z2030⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z599,Z4746,Z599,Z599⟩,⟨(R u28 Z1342 28),Z6269,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2217,Z7294,Z2217,Z2217⟩,(R Z3263 u125 125)⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5013,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6803,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2430,Z7506,Z2430,Z2430⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z5088,Z875,Z875⟩,⟨(R u36 Z1714 36),Z6852,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7619,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z3827,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1041,Z5414,Z1041,Z1041⟩,⟨Z1914,Z6955,Z1914,Z1914⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z476,Z4368,Z476,Z476⟩,⟨Z1195,(R (R Z5800 u60 60) u124 124),Z1195,Z1195⟩,⟨Z2083,Z7169,Z2083,Z2083⟩,(R u57 Z2948 57)⟩,⟨⟨Z652,(R (R Z4857 u60 60) u124 124),Z652,Z652⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6720,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u36 Z2257 36),Z7367,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,(R (R Z5190 u60 60) u124 124),Z940,Z940⟩,⟨Z1782,Z6873,Z1782,Z1782⟩,⟨(R u121 Z2544 121),Z7673,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3878,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1072,(R Z5498 u114 114),Z1072,Z1072⟩,⟨Z1954,Z7015,Z1954,Z1954⟩,Z2851⟩,⟨⟨Z519,(R (R Z4616 u60 60) u124 124),Z519,Z519⟩,⟨(R Z1232 u96 96),(R (R (R Z5841 u60 60) u114 114) u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2136,(R Z7211 u75 75),Z2136,Z2136⟩,(R u57 Z3033 57)⟩,⟨⟨(R u94 Z695 94),Z4888,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R Z1499 u125 125),(R Z6749 u75 75),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2320 u46 46),Z7428,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3441⟩⟩,⟨⟨⟨Z184,Z3716,Z184,Z184⟩,⟨Z970,Z5294,Z970,Z970⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6897,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2651,Z7771,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z363 71),Z4024,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1110 94),(R (R (R Z5575 u60 60) u114 114) u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1996 7),Z7059,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2869⟩,⟨⟨(R u28 Z565 28),(R (R Z4704 u60 60) u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u121 Z1280 121),(R (R Z5869 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,(R Z7265 u75 75),Z2189,Z2189⟩,(R Z3232 u64 64)⟩,⟨⟨(R u32 Z772 32),Z4945,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1566,Z6784,Z1566,Z1566⟩,⟨Z2409,Z7469,Z2409,Z2409⟩,Z3495⟩⟩,⟨⟨⟨Z262,Z3762,Z262,Z262⟩,⟨(R u52 Z989 52),(R Z5376 u114 114),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1873,Z6925,Z1873,Z1873⟩,⟨(R u52 (R u36 Z2676 36) 52),Z7800,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4246 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1149 7),(R (R Z5745 u60 60) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,Z7103,Z2044,Z2044⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨Z609,(R (R Z4766 u60 60) u124 124),Z609,Z609⟩,⟨(R u28 Z1348 28),Z6333,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨Z2232,Z7300,Z2232,Z2232⟩,Z3321⟩,⟨⟨(R u1 Z814 1),(R (R Z5027 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z6820,Z1659,Z1659⟩,⟨Z2438,Z7533,Z2438,Z2438⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3609,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z885,Z5101,Z885,Z885⟩,⟨(R u36 Z1727 36),Z6858,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2489,Z7634,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z312 7),Z3837,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1048,Z5426,Z1048,Z1048⟩,⟨Z1922,Z6973,Z1922,Z1922⟩,Z2825⟩,⟨⟨(R Z487 u66 66),(R (R Z4414 u60 60) u124 124),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u32 Z1200 32),(R (R Z5812 u60 60) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2100 57),(R Z7182 u75 75),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2961 121)⟩,⟨⟨Z663,Z4867,Z663,Z663⟩,⟨(R (R u28 Z1418 28) u60 60),Z6726,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨Z2275,Z7384,Z2275,Z2275⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z945,(R (R Z5206 u60 60) u124 124),Z945,Z945⟩,⟨Z1805,(R Z6884 u75 75),Z1805,Z1805⟩,⟨(R u121 Z2551 121),Z7698,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3882,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,(R (R Z5506 u60 60) u124 124),Z1076,Z1076⟩,⟨(R (R Z1974 u110 110) u118 118),Z7031,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2855⟩,⟨⟨(R u28 Z549 28),(R (R Z4644 u60 60) u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u57 Z1242 57),Z5849,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2159 u46 46),(R Z7227 u75 75),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z713 7),Z4900,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z6758 u75 75),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2336,Z7440,Z2336,Z2336⟩,Z3447⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3733,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R u52 Z974 52),(R (R Z5308 u60 60) u124 124),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z6902 u75 75),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2657,Z7777,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z367 71),Z4048,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u94 Z1119 94),(R (R Z5582 u60 60) u124 124),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2012 71),Z7064,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2875⟩,⟨⟨Z587,(R (R Z4721 u60 60) u124 124),Z587,Z587⟩,⟨(R u28 Z1291 28),Z6007,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2195,(R Z7273 u75 75),Z2195,Z2195⟩,Z3254⟩,⟨⟨(R u32 Z778 32),Z4951,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1594,Z6788,Z1594,Z1594⟩,⟨Z2415,Z7475,Z2415,Z2415⟩,Z3503⟩⟩,⟨⟨⟨Z268,Z3778,Z268,Z268⟩,⟨Z1002,(R (R Z5388 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1894,Z6935,Z1894,Z1894⟩,⟨(R u52 (R u36 Z2685 36) 52),Z7812,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨Z440,(R (R Z4305 u60 60) u124 124),Z440,Z440⟩,⟨(R u71 Z1165 71),(R (R Z5759 u60 60) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2059,Z7137,Z2059,Z2059⟩,(R u57 Z2935 57)⟩,⟨⟨Z621,Z4791,Z621,Z621⟩,⟨Z1358,Z6471,Z1358,Z1358⟩,⟨(R Z2239 u75 75),Z7314,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3328⟩,⟨⟨(R u1 Z830 1),Z5038,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u1 Z1672 1),Z6826,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2449 u79 79),Z7558,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3614,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z901,(R (R Z5155 u60 60) u124 124),Z901,Z901⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),Z6863,(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7653,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z3861,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,(R (R Z5462 u60 60) u124 124),Z1054,Z1054⟩,⟨Z1928,Z6985,Z1928,Z1928⟩,Z2833⟩,⟨⟨(R Z492 u66 66),Z4560,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1209,(R (R Z5821 u60 60) u124 124),Z1209,Z1209⟩,⟨(R u121 Z2117 121),(R Z7194 u75 75),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4875,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1470 u30 30),Z6732,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7392,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3696,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,(R (R Z5233 u60 60) u124 124),Z952,Z952⟩,⟨(R Z1815 u100 100),Z6888,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u52 Z2576 52),Z7707,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 Z339 7),Z3886,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,(R Z5545 u114 114),Z1088,Z1088⟩,⟨(R u7 Z1981 7),(R Z7044 u75 75),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2859⟩,⟨⟨(R u28 Z554 28),Z4670,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1265 121),(R (R (R Z5855 u60 60) u114 114) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2166,(R Z7242 u75 75),Z2166,Z2166⟩,(R Z3069 u124 124)⟩,⟨⟨(R u7 Z720 7),Z4914,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,Z6765,Z1553,Z1553⟩,⟨(R (R Z2346 u110 110) u125 125),Z7456,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3739,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z978 28),(R (R Z5325 u60 60) u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u52 (R u36 Z1832 36) 52),(R Z6909 u75 75),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R Z2661 u116 116),Z7782,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z386,(R (R Z4113 u60 60) u124 124),Z386,Z386⟩,⟨(R u7 Z1135 7),(R (R Z5586 u60 60) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z7075,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u52 Z2884 52)⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R (R Z4732 u60 60) u124 124),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R u94 Z1320 94),Z6059,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2209,(R Z7279 u75 75),Z2209,Z2209⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z799,Z4969,Z799,Z799⟩,⟨(R (R Z1603 u79 79) u96 96),Z6795,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2425,Z7495,Z2425,Z2425⟩,Z3519⟩⟩,⟨⟨⟨Z289,Z3801,Z289,Z289⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5397 u114 114),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1899,Z6940,Z1899,Z1899⟩,⟨(R Z2741 u54 54),Z7827,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z456,Z4310,Z456,Z456⟩,⟨(R u71 Z1172 71),(R (R (R Z5777 u60 60) u114 114) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2072,Z7146,Z2072,Z2072⟩,(R u57 Z2940 57)⟩,⟨⟨Z632,Z4799,Z632,Z632⟩,⟨(R Z1389 u92 92),Z6597,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2243,Z7337,Z2243,Z2243⟩,Z3352⟩,⟨⟨(R u65 Z847 65),(R (R Z5049 u60 60) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),Z6833,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2453 u79 79),Z7598,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R Z5056 u60 60) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),Z6849,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,Z7614,Z2472,Z2472⟩⟩,⟨⟨(R Z298 u66 66),Z3823,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1028,Z5408,Z1028,Z1028⟩,⟨Z1908,Z6951,Z1908,Z1908⟩,⟨Z2761,Z7850,Z2761,Z2761⟩⟩,⟨⟨Z469,(R (R Z4362 u60 60) u124 124),Z469,Z469⟩,⟨(R u32 Z1191 32),(R (R Z5786 u60 60) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2080,Z7159,Z2080,Z2080⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z649 u79 79),Z4822,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6716,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u36 Z2251 36),Z7362,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z916 u66 66) u114 114),(R (R (R Z5181 u60 60) u114 114) u124 124),(R (R Z916 u66 66) u114 114),(R (R Z916 u66 66) u114 114)⟩,⟨(R u36 Z1768 36),Z6869,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u57 Z2512 57),Z7660,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3875,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1064,(R (R Z5492 u60 60) u124 124),Z1064,Z1064⟩,⟨(R (R Z1949 u46 46) u54 54),Z7006,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2848⟩,⟨⟨Z515,Z4612,Z515,Z515⟩,⟨Z1224,(R (R Z5835 u60 60) u124 124),Z1224,Z1224⟩,⟨(R u121 Z2126 121),(R Z7204 u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3030 57)⟩,⟨⟨Z689,(R Z4883 u114 114),Z689,Z689⟩,⟨(R u94 Z1476 94),Z6743,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2316 u46 46),Z7408,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3427⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,⟨Z966,Z5276,Z966,Z966⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6894,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 Z2622 52),Z7727,(R u52 Z2622 52),(R u52 Z2622 52)⟩⟩,⟨⟨(R u7 Z344 7),Z3996,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1103,Z5565,Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z7053,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2865⟩,⟨⟨Z561,(R (R (R Z4688 u60 60) u114 114) u124 124),Z561,Z561⟩,⟨(R u121 Z1276 121),(R (R Z5864 u60 60) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2186 u122 122),(R Z7260 u75 75),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u32 Z768 32),(R (R Z4935 u60 60) u124 124),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 Z1560 32),Z6773,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2404,Z7463,Z2404,Z2404⟩,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3758,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 (R u28 Z985 28) 52),Z5369,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6920,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u52 Z2667 52),Z7791,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4182 u60 60) u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1145 7),Z5734,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2032,Z7091,Z2032,Z2032⟩,Z2914⟩,⟨⟨Z602,(R (R Z4749 u60 60) u124 124),Z602,Z602⟩,⟨(R u28 Z1344 28),Z6271,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2220,Z7295,Z2220,Z2220⟩,Z3317⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5015 u114 114),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u32 Z1614 32),Z6809,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2432,Z7513,Z2432,Z2432⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z877,Z5092,Z877,Z877⟩,⟨(R u36 Z1723 36),Z6855,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7620,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z3829,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,(R (R Z5415 u60 60) u124 124),Z1044,Z1044⟩,⟨Z1919,Z6963,Z1919,Z1919⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z479,Z4392,Z479,Z479⟩,⟨(R u32 Z1196 32),(R (R (R Z5805 u60 60) u114 114) u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2086 57),(R Z7173 u75 75),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2955 121)⟩,⟨⟨Z653,Z4861,Z653,Z653⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6722,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u36 Z2260 36),Z7377,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,(R (R Z5192 u60 60) u124 124),Z941,Z941⟩,⟨Z1791,Z6874,Z1791,Z1791⟩,⟨(R u121 Z2547 121),Z7674,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3879,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1073,(R (R Z5501 u60 60) u124 124),Z1073,Z1073⟩,⟨Z1957,Z7022,Z1957,Z1957⟩,Z2852⟩,⟨⟨Z546,Z4618,Z546,Z546⟩,⟨(R Z1233 u96 96),(R Z5842 u114 114),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2138,(R Z7220 u75 75),Z2138,Z2138⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4892 u60 60) u114 114) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z6755 u75 75),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2321,Z7430,Z2321,Z2321⟩,Z3443⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3718,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z971,(R (R Z5296 u60 60) u124 124),Z971,Z971⟩,⟨(R u36 Z1825 36),Z6898,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2652,Z7772,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4041 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 Z1113 94),(R Z5576 u114 114),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1997 7),Z7060,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2872⟩,⟨⟨(R u28 Z566 28),Z4712,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1282,(R (R Z5871 u60 60) u124 124),Z1282,Z1282⟩,⟨Z2190,(R Z7266 u75 75),Z2190,Z2190⟩,(R Z3233 u64 64)⟩,⟨⟨(R u32 Z774 32),(R Z4946 u114 114),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1579,Z6785,Z1579,Z1579⟩,⟨Z2411,Z7470,Z2411,Z2411⟩,Z3498⟩⟩,⟨⟨⟨Z263,Z3763,Z263,Z263⟩,⟨(R u52 (R u28 Z990 28) 52),(R (R Z5380 u60 60) u124 124),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1879,Z6926,Z1879,Z1879⟩,⟨(R u52 (R u36 Z2678 36) 52),Z7804,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4248 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),(R (R Z5748 u60 60) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2047 36),Z7112,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z615,(R (R Z4782 u60 60) u124 124),Z615,Z615⟩,⟨(R u28 Z1349 28),Z6425,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2236,Z7301,Z2236,Z2236⟩,Z3322⟩,⟨⟨(R u1 Z817 1),(R (R Z5034 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),Z6821,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2439,Z7549,Z2439,Z2439⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3610,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z888,(R (R Z5113 u60 60) u124 124),Z888,Z888⟩,⟨Z1729,Z6859,Z1729,Z1729⟩,⟨Z2498,Z7636,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z314 7),Z3840,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1049,(R (R Z5429 u60 60) u124 124),Z1049,Z1049⟩,⟨Z1923,Z6975,Z1923,Z1923⟩,Z2826⟩,⟨⟨(R Z488 u66 66),(R (R Z4416 u60 60) u124 124),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1201,(R (R Z5814 u60 60) u124 124),Z1201,Z1201⟩,⟨Z2105,(R Z7184 u75 75),Z2105,Z2105⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4868,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1447,Z6727,Z1447,Z1447⟩,⟨Z2281,Z7385,Z2281,Z2281⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z947,(R Z5216 u114 114),Z947,Z947⟩,⟨Z1808,Z6885,Z1808,Z1808⟩,⟨(R Z2556 u114 114),Z7699,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u7 Z336 7),Z3883,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,(R (R Z5508 u60 60) u124 124),Z1077,Z1077⟩,⟨(R (R Z1975 u110 110) u118 118),Z7033,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2856⟩,⟨⟨Z551,Z4646,Z551,Z551⟩,⟨(R u57 Z1244 57),(R (R Z5850 u60 60) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2161 u46 46),(R Z7232 u75 75),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z714 7),(R (R Z4901 u60 60) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z6759 u75 75),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7453,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3449⟩⟩,⟨⟨⟨Z194,Z3735,Z194,Z194⟩,⟨(R u28 Z975 28),Z5309,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1829 36),(R Z6903 u75 75),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2658,Z7778,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z368 71),Z4058,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1125 u118 118),Z5583,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2013 71),Z7070,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2876⟩,⟨⟨Z590,(R (R Z4722 u60 60) u124 124),Z590,Z590⟩,⟨(R u28 Z1302 28),Z6041,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2196,(R Z7274 u75 75),Z2196,Z2196⟩,Z3255⟩,⟨⟨Z780,Z4955,Z780,Z780⟩,⟨Z1597,Z6789,Z1597,Z1597⟩,⟨Z2418,Z7478,Z2418,Z2418⟩,Z3505⟩⟩,⟨⟨⟨Z269,Z3780,Z269,Z269⟩,⟨Z1008,(R Z5391 u114 114),Z1008,Z1008⟩,⟨Z1895,Z6937,Z1895,Z1895⟩,⟨Z2719,Z7814,Z2719,Z2719⟩⟩,⟨⟨Z450,(R (R Z4306 u60 60) u124 124),Z450,Z450⟩,⟨(R u71 Z1167 71),(R (R Z5766 u60 60) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2064,Z7139,Z2064,Z2064⟩,(R u57 Z2936 57)⟩,⟨⟨Z623,(R Z4793 u114 114),Z623,Z623⟩,⟨Z1378,Z6515,Z1378,Z1378⟩,⟨(R Z2240 u75 75),Z7316,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3335⟩,⟨⟨(R u65 Z840 65),(R (R Z5040 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z6830,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2450 u79 79),Z7561,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z911 u66 66),Z5160,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z6864,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R Z2505 u128 128),Z7654,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z3866,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1056,Z5468,Z1056,Z1056⟩,⟨Z1931,Z6986,Z1931,Z1931⟩,Z2834⟩,⟨⟨Z496,(R (R Z4582 u60 60) u124 124),Z496,Z496⟩,⟨Z1212,(R (R (R Z5826 u60 60) u114 114) u124 124),Z1212,Z1212⟩,⟨(R u121 Z2119 121),(R Z7196 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z679,Z4876,Z679,Z679⟩,⟨(R Z1471 u30 30),Z6733,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7394,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3418⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3701,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,Z5234,Z954,Z954⟩,⟨(R Z1816 u100 100),Z6889,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2585 u54 54),Z7713,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z340 7),Z3974,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5549 u60 60) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z7046 u75 75),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2860⟩,⟨⟨Z555,(R Z4680 u114 114),Z555,Z555⟩,⟨(R u121 Z1268 121),(R (R (R Z5858 u60 60) u114 114) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2171,(R Z7244 u75 75),Z2171,Z2171⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z722 7),(R (R Z4919 u60 60) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 Z1554 32),Z6767,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2347 u125 125),Z7457,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3752,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 (R u28 Z979 28) 52),Z5330,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R u36 Z1833 36),(R Z6911 u75 75),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2662 u116 116),Z7783,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z387,(R (R Z4114 u60 60) u124 124),Z387,Z387⟩,⟨(R u7 Z1137 7),(R (R Z5715 u60 60) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z7076,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u52 Z2885 52)⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z4733,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u94 Z1331 94),Z6067,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2210,(R Z7283 u75 75),Z2210,Z2210⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z802,(R (R Z4977 u60 60) u124 124),Z802,Z802⟩,⟨(R (R Z1604 u79 79) u96 96),Z6797,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2426,Z7503,Z2426,Z2426⟩,Z3521⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3803,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z5401 u60 60) u124 124),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1900,Z6941,Z1900,Z1900⟩,⟨(R Z2743 u54 54),Z7833,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z457,Z4311,Z457,Z457⟩,⟨(R u71 Z1174 71),(R Z5778 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2076,Z7148,Z2076,Z2076⟩,(R u57 Z2941 57)⟩,⟨⟨Z635,Z4803,Z635,Z635⟩,⟨(R (R Z1390 u75 75) u92 92),Z6615,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u36 Z2244 36),Z7339,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3353⟩,⟨⟨(R u65 Z849 65),(R (R Z5052 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z6834,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z7599,Z2454,Z2454⟩,Z3570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38806 ok38806)
