import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s40378 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375445) (lf 7453367386077380771848) (lf 90117)) (node (lf 8338730055520019054755) (lf 810733705034629148) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7822338331541218279556) (lf 9150422830154240180278) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941351) (lf 134699301928968) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1138699) (lf 112160387719244) (lf 936825693676109836) (lf 1138699)) (node (lf 1351106279510458380) (lf 116558433828948) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121510062301381) (lf 8855464078357723643962) (lf 121510062301381) (lf 121510062301381)) (node (lf 974899) (lf 134700241453078) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 98964502642699) (lf 747680007421476886) (lf 10403094675)) (node (lf 101716973625493) (lf 963856090620674076) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107603027) (lf 1008918475173527628) (lf 6107603027) (lf 6107603027)) (node (lf 69826438225983) (lf 1103492970789290026) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738724379) (lf 116557293273172) (lf 828753594659766310) (lf 50031738724379)) (node (lf 105016045559963) (lf 1008900882987483180) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 126452293746778) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 1103512764549021776) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1138823) (lf 3277151) (lf 6124985642184786214924) (lf 1138823)) (node (lf 15369281669) (lf 1008900884732313644) (lf 15369281669) (lf 15369281669)) (node (lf 5973352521) (lf 1008906378532306998) (lf 5973352521) (lf 5973352521)) (node (lf 1876169) (lf 1130496974353940492) (lf 1876169) (lf 1876169))) (node (node (lf 95118293082253) (lf 819740903148535836) (lf 8781559983183671934988) (lf 95118293082253)) (node (lf 4228259887) (lf 10201415770) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 7896161336625625464904) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 1130517866014703642) (lf 2056371) (lf 2056371))) (node (node (lf 99516071190675) (lf 963872583899070522) (lf 8781650060673777647638) (lf 99516071190675)) (node (lf 105015777091735) (lf 9150666010240467468316) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330671253) (lf 116556688998484) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326211) (lf 134704133701680) (lf 3326211) (lf 3326211))) (node (node (lf 156132597514260) (lf 126450683035659) (lf 93464394334250) (lf 156132597514260)) (node (lf 12685058205) (lf 8855274923874838855732) (lf 12685058205) (lf 12685058205)) (node (lf 123160269340878) (lf 1080987063388291168) (lf 123160269340878) (lf 123160269340878)) (node (lf 3473717) (lf 7231754255613330292744) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3506539) (lf 675616915825278988) (lf 1409392645)) (node (lf 12416508041) (lf 1116991673835913268) (lf 12416508041) (lf 12416508041)) (node (lf 58829979639883) (lf 1116992771199942710) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 1103466581033435156) (lf 15906676909) (lf 15906676909))) (node (node (lf 385055) (lf 954857684640038923) (lf 7231871355800711905300) (lf 385055)) (node (lf 1369121227842879504) (lf 131951596798058) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53331750395977) (lf 109959619231816) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800631) (lf 1103496268921569316) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230220957885309074) (lf 1035937874518523976) (lf 828746997589999642) (lf 7822230220957885309074)) (node (lf 66524279136309) (lf 7379535393577343860780) (lf 66524279136309) (lf 66524279136309)) (node (lf 122060220809366) (lf 1117009264277127252) (lf 122060220809366) (lf 122060220809366)) (node (lf 3211535) (lf 138001058037816) (lf 3211535) (lf 3211535))) (node (node (lf 8117414155484147122316) (lf 1117015860944044043) (lf 8191210153817619808312) (lf 8117414155484147122316)) (node (lf 1597507) (lf 954862085505450036) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 9150666050922397696102) (lf 7181492323) (lf 7181492323)) (node (lf 3162431) (lf 7674521149379438624776) (lf 3162431) (lf 3162431)))) (node (node (node (lf 7231862348606289805445) (lf 3473785) (lf 738667310608580620) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 918844285347528776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 8855392020763685584954) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436235950) (lf 1130517865612050452) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3288473613) (lf 837768496066019380) (lf 855765298966937620) (lf 3288473613)) (node (lf 12148170915) (lf 9150422815860589019164) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579145) (lf 1080973870188331080) (lf 132505178579145) (lf 132505178579145)) (node (lf 136905708437688) (lf 1130511269750145062) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 963853893275631750) (lf 1117004865827602443) (lf 7674611236765148987428) (lf 963853893275631750)) (node (lf 16711622837) (lf 9150539918246993887276) (lf 16711622837) (lf 16711622837)) (node (lf 12691900403601495457864) (lf 9150621006130030886998) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3195163) (lf 1103496271069052996) (lf 3195163) (lf 3195163))) (node (node (lf 123155772539024) (lf 126452293746699) (lf 8191291228506517274698) (lf 123155772539024)) (node (lf 55530236715013) (lf 8855464075059188760628) (lf 55530236715013) (lf 55530236715013)) (node (lf 15906676933) (lf 1103473177297993736) (lf 15906676933) (lf 15906676933)) (node (lf 3342663) (lf 6789167505832317108232) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3490133) (lf 8781532959386884407304) (lf 155659)) (node (lf 55528894275589) (lf 954848893110747164) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670172896167501956) (lf 900819987072614454) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892581) (lf 1103512759717183496) (lf 1892581) (lf 1892581))) (node (node (lf 614411) (lf 10201686106) (lf 7453313345080875483148) (lf 614411)) (node (lf 130303739125901) (lf 116558433960020) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 9150620990736868098106) (lf 130306155323533) (lf 130306155323533)) (node (lf 1666396739890462770) (lf 1130534358420930582) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013723795) (lf 954863185889493046) (lf 765694405930991638) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 9150593952646429409308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916739) (lf 1117004865827848268) (lf 14295916739) (lf 14295916739)) (node (lf 991345) (lf 138000118513706) (lf 991345) (lf 991345))) (node (node (lf 85231410240267290920763402) (lf 1035945571099918422) (lf 7674674288259443916838) (lf 85231410240267290920763402)) (node (lf 9224227824150620029098) (lf 1035922479409578028) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909938767) (lf 1117024657037197402) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440941) (lf 134706147213400) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1204363) (lf 3375461) (lf 7010429357724455305228) (lf 1204363)) (node (lf 1324114368627269666) (lf 1116987275789402156) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 44535120437257) (lf 8412724203990356328502) (lf 44535120437257) (lf 44535120437257)) (node (lf 2040009) (lf 1130504670935449612) (lf 2040009) (lf 2040009))) (node (node (lf 112711552966797) (lf 963856091224653852) (lf 7231799298206673846292) (lf 112711552966797)) (node (lf 7449468971) (lf 1035951069798908000) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 8855392028460266979400) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 1130534358689366042) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117110136283283) (lf 102263641948218) (lf 7453223280784909303834) (lf 117110136283283)) (node (lf 100617327796375) (lf 8264952087519248678956) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 9150593983432754987092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 134705073340464) (lf 3178761) (lf 3178761))) (node (node (lf 10537361557) (lf 131950724382810) (lf 7453340383171314171946) (lf 10537361557)) (node (lf 69823216705567) (lf 8265042163909842763828) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510338137) (lf 1080987064327864416) (lf 6510338137) (lf 6510338137)) (node (lf 3178809) (lf 5534689829625983565832) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 693631311650439180) (lf 4630683653)) (node (lf 1515685) (lf 963870386016665654) (lf 1515685) (lf 1515685)) (node (lf 99740291233317385855918090) (lf 1116992771602710582) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929895) (lf 1130494775867523092) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187979) (lf 1035922479140667403) (lf 7231889370199221420052) (lf 1187979)) (node (lf 1369155862660497424) (lf 131951596912752) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 62128917192777) (lf 9150593976835685220424) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130791) (lf 1130525563267301412) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 1117002668079775816) (lf 7453313352777456877594) (lf 1237015)) (node (lf 171531867463732) (lf 837764095804915756) (lf 171531867463732) (lf 171531867463732)) (node (lf 1108007568553951382) (lf 117654858448982) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326223) (lf 1130534360702631992) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 123154631475296) (lf 882806687940509752) (lf 4228112407)) (node (lf 680003) (lf 1008905279020679220) (lf 680003) (lf 680003)) (node (lf 15369789603) (lf 131949851967594) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 6272586614173472079880) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122313) (lf 3383707) (lf 6789149493632830849036) (lf 1122313)) (node (lf 102815948431523) (lf 1008916277895102536) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920104460) (lf 963872581952913466) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407076245678) (lf 1130488178931875862) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5436219409) (lf 963869285364187188) (lf 8781532965983954173972) (lf 5436219409)) (node (lf 12282388627) (lf 9150485866255372320796) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579089) (lf 9150539935839179931724) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056381) (lf 134701315194918) (lf 2056381) (lf 2056381))) (node (node (lf 10268893333) (lf 963886877550231636) (lf 7674674287159932289060) (lf 10268893333)) (node (lf 1515673) (lf 8486466138791496826924) (lf 1515673) (lf 1515673)) (node (lf 50033349713947) (lf 1080981566769725526) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473693) (lf 1130525565414785092) (lf 3473693) (lf 3473693))) (node (node (lf 3422855203) (lf 136348770959466) (lf 1071978764487606360) (lf 3422855203)) (node (lf 97926681115941660810297348) (lf 8855473082258443518004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927779) (lf 134699301601288) (lf 7449927779) (lf 7449927779)) (node (lf 3244363) (lf 828737101985349640) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548883) (lf 3277145) (lf 8191291192222633558024) (lf 548883)) (node (lf 15369281699) (lf 1035913686403563548) (lf 15369281699) (lf 15369281699)) (node (lf 1468229558850879554) (lf 8265060179407863906358) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 16711999689) (lf 1103464381473275916) (lf 16711999689) (lf 16711999689))) (node (node (lf 1663115) (lf 131951596986480) (lf 7453340366678639755276) (lf 1663115)) (node (lf 1062952877763674276) (lf 117657945456726) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8117504253868195217548) (lf 102263037968442) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007251) (lf 134700509560858) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 1035927978913873974) (lf 8191210135125922136086) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 1026906485403975708) (lf 34638441930775) (lf 34638441930775)) (node (lf 1744981) (lf 1117004866230616140) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 1130534359763107882) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897410068490) (lf 1080981567373705302) (lf 8191210143922015158310) (lf 85232590957989897410068490)) (node (lf 1548475) (lf 1080958476085968940) (lf 1548475) (lf 1548475)) (node (lf 105784551419033653416149022) (lf 1026943867457142880) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 5460866824533992112136) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3506533) (lf 666609716570521612) (lf 1597587)) (node (lf 12282290339) (lf 954862087250280500) (lf 12282290339) (lf 12282290339)) (node (lf 14027399365) (lf 1008906380545622070) (lf 14027399365) (lf 14027399365)) (node (lf 1630363545429098538) (lf 1130514566540247052) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7527046286980976582794) (lf 85771235967004) (lf 7010456383720266088468) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 123155503890528) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 8265105225299742343240) (lf 14027448523) (lf 14027448523)) (node (lf 2007221) (lf 1130496975964553252) (lf 2007221) (lf 2007221))) (node (node (lf 117108257235077) (lf 1116994971229945914) (lf 7453232287984164061210) (lf 117108257235077)) (node (lf 135801968320663) (lf 9150395803058917769260) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376071255) (lf 9150611997831264501844) (lf 6376071255) (lf 6376071255)) (node (lf 3293449) (lf 1103486374658949176) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 9329164378) (lf 999892582073565226) (lf 86322065875085)) (node (lf 12819325111) (lf 7822338320538517733428) (lf 12819325111) (lf 12819325111)) (node (lf 15101321437) (lf 1117018059967381604) (lf 15101321437) (lf 15101321437)) (node (lf 3309881) (lf 7674512142180183867400) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11074084997) (lf 3424627) (lf 7674539165976971395084) (lf 11074084997)) (node (lf 1400875) (lf 100065759707190) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 8855337977568157040698) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438324327) (lf 137998641790996) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433739) (lf 94567328989228) (lf 882786895388868628) (lf 1433739)) (node (lf 3959857203) (lf 8486276978811053899804) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298454544) (lf 1035937872572366920) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781943) (lf 1130496976098770982) (lf 16577781943) (lf 16577781943))) (node (node (lf 1252047979033059346) (lf 112159514902604) (lf 855768597501820954) (lf 1252047979033059346)) (node (lf 1515703) (lf 7896107278036934131756) (lf 1515703) (lf 1515703)) (node (lf 53332287348809) (lf 8412724221582542372950) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326229) (lf 1103496270666399806) (lf 3326229) (lf 3326229))) (node (node (lf 1286297) (lf 1080989264223535204) (lf 8191291218610912624696) (lf 1286297)) (node (lf 14161633475) (lf 98964502954036) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1130480481410842632) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 693629115311538184) (lf 3195205) (lf 3195205)))) (node (node (node (lf 145140366778372) (lf 117656804573195) (lf 6789167508031340363788) (lf 145140366778372)) (node (lf 837765199746654346) (lf 1117002668952191048) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121510062301387) (lf 1008908577555562554) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129856716849) (lf 134700241125398) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187977) (lf 1035926877187244043) (lf 999880487445659668) (lf 1187977)) (node (lf 29140480991253) (lf 8265096193911231774748) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855446076609906966728) (lf 9150548943038434689100) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1941725) (lf 1130534359494672422) (lf 1941725) (lf 1941725))) (node (node (lf 12416393367) (lf 1026937269984591883) (lf 8191237164420267802660) (lf 12416393367)) (node (lf 1531963) (lf 1008900880974168108) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 1117015860944044122) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227941) (lf 1130517869235929162) (lf 3227941) (lf 3227941))) (node (node (lf 11476967587) (lf 1117024657037197323) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182403) (lf 1116991671688314932) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449927719) (lf 1103486371437723656) (lf 7449927719) (lf 7449927719)) (node (lf 3440973) (lf 7010591485112017682440) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 8781650052977196253192) (lf 1138821)) (node (lf 11611185285) (lf 819749700382408748) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 954863185017077814) (lf 1646665) (lf 1646665)) (node (lf 16175112393) (lf 1130493675819008012) (lf 16175112393) (lf 16175112393))) (node (node (lf 81000833945388945089052676) (lf 136349643530360) (lf 8781532961585907662860) (lf 81000833945388945089052676)) (node (lf 1062952877763625100) (lf 1080981568514555990) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898083468) (lf 8265060189303468556360) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023635) (lf 1130507970409906202) (lf 2023635) (lf 2023635))) (node (node (lf 10182836931262867980292) (lf 1116992771199516683) (lf 936831191771381782) (lf 10182836931262867980292)) (node (lf 34638307581975) (lf 1035913684658733084) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522515988) (lf 9150548947436481200212) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3252619) (lf 138001460478000) (lf 3252619) (lf 3252619))) (node (node (lf 837755303000948874) (lf 117656200593419) (lf 8191291208715307974694) (lf 837755303000948874)) (node (lf 1548469) (lf 1080958477025542188) (lf 1548469) (lf 1548469)) (node (lf 123710025162959) (lf 1035951066711900256) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326257) (lf 6124949611188743929864) (lf 3326257) (lf 3326257)))) (node (node (node (lf 872488965) (lf 3359083) (lf 6051207673089068548108) (lf 872488965)) (node (lf 8486322024707295297670) (lf 1026919681288339508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362699776136) (lf 1035927976967716918) (lf 114362699776136) (lf 114362699776136)) (node (lf 16175177957) (lf 1130525561656688652) (lf 16175177957) (lf 16175177957))) (node (node (lf 647185) (lf 85771236130844) (lf 7453223277486374420500) (lf 647185)) (node (lf 16040452263) (lf 125354527146084) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 963880279876485192) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 1130507971080994852) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136348821) (lf 963880280480464968) (lf 7010528444612839030810) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 8486322023603420708908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376054807) (lf 1117009263874359380) (lf 6376054807) (lf 6376054807)) (node (lf 3244301) (lf 1130514569493037112) (lf 3244301) (lf 3244301))) (node (node (lf 12684861581) (lf 123154631311456) (lf 107758045659184) (lf 12684861581)) (node (lf 1564861) (lf 9150503893848021368884) (lf 1564861) (lf 1564861)) (node (lf 1859683) (lf 1117018060370149476) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 6272568599774962565128) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 6789140486433576091660) (lf 13221601413)) (node (lf 58827831877675) (lf 102264782798906) (lf 58827831877675) (lf 58827831877675)) (node (lf 113263322349706) (lf 9150503897146556252218) (lf 113263322349706) (lf 113263322349706)) (node (lf 110620845065368920025317422) (lf 1130507970007253012) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695919) (lf 1116987274916986924) (lf 7231952420594004721684) (lf 1695919)) (node (lf 3959840803) (lf 9150395794262824747036) (lf 3959840803) (lf 3959840803)) (node (lf 132505178595533) (lf 1080973869248757832) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121147481) (lf 1130504672680280102) (lf 8121147481) (lf 8121147481))) (node (node (lf 118207768879251) (lf 112157300195339) (lf 6272640672762163413028) (lf 118207768879251)) (node (lf 16711622839) (lf 900814491930394668) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769429) (lf 9150593984532266614870) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 1103503967247908926) (lf 3277079) (lf 3277079))) (node (node (lf 1253521) (lf 126450951569419) (lf 936853182003937342) (lf 1253521)) (node (lf 55530236715075) (lf 8855446060660679245876) (lf 55530236715075) (lf 55530236715075)) (node (lf 1603336999258325028) (lf 1130485978969063432) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211591) (lf 6789149491433807593480) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10268844169) (lf 98966248185908) (lf 7674611223571009454092) (lf 10268844169)) (node (lf 26941055131685) (lf 1080976070956417100) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 102263037837370) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177937) (lf 1130507970141470742) (lf 16175177937) (lf 16175177937))) (node (node (lf 1543675923) (lf 1116991672695062580) (lf 6272631657866327261206) (lf 1543675923)) (node (lf 1387137825643986964) (lf 8265105201110486532124) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8855446076609906933904) (lf 8486511192379956658252) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523800671) (lf 1130504672948715562) (lf 8523800671) (lf 8523800671))) (node (node (lf 12416393353) (lf 1080980468130512980) (lf 765703199339659302) (lf 12416393353)) (node (lf 1414164371814629418) (lf 8412724198492798189612) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832804045) (lf 125352782102618) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 1130534361910591562) (lf 3260711) (lf 3260711))) (node (node (lf 12013854883) (lf 131950724497520) (lf 12013854883) (lf 12013854883)) (node (lf 125908377247941) (lf 1116991672091082804) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 1103492968507588616) (lf 16577847527) (lf 16577847527)) (node (lf 3211601) (lf 828737104132898824) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 7674728314962298044424) (lf 155653)) (node (lf 1351717) (lf 819740904289386524) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 837769594705231926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846502) (lf 137997836812296) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 106507) (lf 116558434197588) (lf 76971719917580) (lf 106507)) (node (lf 1351104630041640972) (lf 1008922874964869204) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323589) (lf 9150611983537613340730) (lf 130306155323589) (lf 130306155323589)) (node (lf 811091) (lf 137998776336406) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 837769595577647158) (lf 765694403246637078) (lf 12013707411)) (node (lf 103915996881045) (lf 8412724189696705167388) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107619411) (lf 9150611993433217990732) (lf 6107619411) (lf 6107619411)) (node (lf 1040505) (lf 1130514568553513002) (lf 1040505) (lf 1040505))) (node (node (lf 50029859659795) (lf 117656804606038) (lf 7010591501604692099110) (lf 50029859659795)) (node (lf 105015911276715) (lf 8855464070661142249516) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 131948912394330) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 1130534362313244752) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204359) (lf 3318163) (lf 6272559594774731063308) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1035922482496585772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416009) (lf 1035927976699183158) (lf 5436416009) (lf 5436416009)) (node (lf 16712081609) (lf 134699570036748) (lf 16712081609) (lf 16712081609))) (node (node (lf 112711552868493) (lf 819740903416971292) (lf 936825694213242892) (lf 112711552868493)) (node (lf 7449485359) (lf 136349643374682) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 8265096218100487585864) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 137999044771866) (lf 1859795) (lf 1859795))) (node (node (lf 117108257235091) (lf 102263910252602) (lf 6272631660065350516762) (lf 117108257235091)) (node (lf 101717107859607) (lf 1080949680932519964) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364932) (lf 8412724220483030745172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3350935) (lf 138002668585008) (lf 3350935) (lf 3350935))) (node (node (lf 156132597514252) (lf 7114276875) (lf 7010591503803715354666) (lf 156132597514252)) (node (lf 12684992669) (lf 9150422829054728552500) (lf 12684992669) (lf 12684992669)) (node (lf 14967029966) (lf 1117015860944126048) (lf 14967029966) (lf 14967029966)) (node (lf 3506485) (lf 7453115184498247565320) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3539307) (lf 6051225687487578062860) (lf 2483134469)) (node (lf 1515687) (lf 98966248079412) (lf 1515687) (lf 1515687)) (node (lf 58829979607107) (lf 100064014712886) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 1130488178797658132) (lf 15906480301) (lf 15906480301))) (node (node (lf 647199) (lf 963864887317676076) (lf 7453232284685629177876) (lf 647199)) (node (lf 1369155862660497452) (lf 136349643374698) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 62127843418185) (lf 8412724213885960978504) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798679) (lf 1130517866685792292) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822230218758660702340) (lf 1035937872303685643) (lf 84668301312026) (lf 7822230218758660702340)) (node (lf 171527639580724) (lf 7896044227642150830124) (lf 171527639580724) (lf 171527639580724)) (node (lf 1108007568553951382) (lf 1008923970718351446) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244303) (lf 1103503966845255736) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 1117015862219309152) (lf 8781505964177399201848) (lf 2080595991)) (node (lf 565315) (lf 8265105214304626065460) (lf 565315) (lf 565315)) (node (lf 6913024067) (lf 1080990362862747750) (lf 6913024067) (lf 6913024067)) (node (lf 3211583) (lf 675614716802023432) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1122439) (lf 3187075) (lf 8191093036038052151308) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 954873082366558280) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388872717) (lf 9150539925943575281722) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080995317645164718) (lf 134700107235348) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5435957261) (lf 918833285130780683) (lf 7453367392674450538516) (lf 5435957261)) (node (lf 12148170899) (lf 7527172387765978988572) (lf 12148170899) (lf 12148170899)) (node (lf 114912724066449) (lf 1117002667207360584) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056379) (lf 1130514568285077542) (lf 2056379) (lf 2056379))) (node (node (lf 7896026202252887867526) (lf 1117004867103031372) (lf 765702102512386084) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 954857687458938924) (lf 12416622745) (lf 12416622745)) (node (lf 12691900407449987498056) (lf 1035945570495938646) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3244315) (lf 1130517868833275972) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 131948912394251) (lf 999910174259609674) (lf 1335331)) (node (lf 55531042086981) (lf 9150611980239078457396) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 1130494775062216712) (lf 15369543845) (lf 15369543845)) (node (lf 3457353) (lf 7231889363602151653384) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286731) (lf 3539285) (lf 7674755336560062316552) (lf 286731)) (node (lf 10773132750418740527108) (lf 963856092365504540) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5839069251) (lf 8265042165009354391606) (lf 5839069251) (lf 5839069251)) (node (lf 16712081639) (lf 1130534357481406472) (lf 16712081639) (lf 16712081639))) (node (node (lf 1155211) (lf 123155503964256) (lf 7674674273965792755724) (lf 1155211)) (node (lf 103915460010125) (lf 1080980469002928212) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 1035930177333149754) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023669) (lf 1130493676758532122) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 963870385144250422) (lf 82469278056470) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 1008892086894460956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 112158642618444) (lf 14295916691) (lf 14295916691)) (node (lf 991329) (lf 1103503965905731626) (lf 991329) (lf 991329))) (node (node (lf 85232590831888008332066826) (lf 1035945568885194763) (lf 828753596807315494) (lf 85232590831888008332066826)) (node (lf 9224227824150620029082) (lf 8855473077860397006892) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 131949851967578) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 138004682096728) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3391845) (lf 7231790286609372577804) (lf 1335435)) (node (lf 1324114369164197927) (lf 94568201568300) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 48933166948361) (lf 8486511180285328752694) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117024664420122824) (lf 1103486371706159116) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 6346382602072256233604) (lf 85771235835932) (lf 675621313871790100) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 123155503726688) (lf 4228243495) (lf 4228243495)) (node (lf 778319) (lf 9150539933640156676168) (lf 778319) (lf 778319)) (node (lf 2040053) (lf 1103473179177041956) (lf 2040053) (lf 2040053))) (node (node (lf 99516339658901) (lf 102263910383674) (lf 738675007189975066) (lf 99516339658901)) (node (lf 105015642742935) (lf 8412526040109193527340) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653250196) (lf 1008922873220038740) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3211529) (lf 138003608223792) (lf 3211529) (lf 3211529))) (node (node (lf 10537361549) (lf 136348502523994) (lf 8781532978078582079530) (lf 10537361549)) (node (lf 11732412989545260630046) (lf 900818888634728500) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510338129) (lf 1117015861346893920) (lf 6510338129) (lf 6510338129)) (node (lf 3211577) (lf 6124985639985762959368) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 6789095450437302304780) (lf 4630814725)) (node (lf 1351817) (lf 1026920780799967286) (lf 1351817) (lf 1351817)) (node (lf 99740291233317385788735498) (lf 900822186095870010) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574827) (lf 1103475377126588436) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187975) (lf 1035922481624170540) (lf 7453250299084138692628) (lf 1187975)) (node (lf 1369155862660481040) (lf 136349643423864) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 101553310987325458780586000) (lf 1008916276150272072) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130775) (lf 1103512761596231716) (lf 16712130775) (lf 16712130775))) (node (node (lf 47832447049751) (lf 109960223506504) (lf 7674674281662374150170) (lf 47832447049751)) (node (lf 12416639157) (lf 9150422824656682041388) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348821) (lf 1080981565830021206) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178773) (lf 1103489673596534846) (lf 3178773) (lf 3178773))) (node (node (lf 6375596055) (lf 1035953265466703883) (lf 7674755362948341383224) (lf 6375596055)) (node (lf 13624713411) (lf 1035926877187555380) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 136347898544234) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 6789095448238279049224) (lf 3350935) (lf 3350935)))) (node (node (node (lf 145136608681988) (lf 10201653259) (lf 7453232280287582666764) (lf 145136608681988)) (node (lf 6862972516324592599178) (lf 1026930676404617288) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495237412451287052) (lf 8855401027962940342330) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974385) (lf 1130493676490096662) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 98962086723595) (lf 7674755343157132083220) (lf 9731940489)) (node (lf 12550824099) (lf 900805695837372444) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353737) (lf 954875279644983372) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007277) (lf 137999850078246) (lf 2007277) (lf 2007277))) (node (node (lf 84122774184073) (lf 116557561413716) (lf 828752497295687716) (lf 84122774184073)) (node (lf 2039993) (lf 963864885371519020) (lf 2039993) (lf 2039993)) (node (lf 1558297154224275530) (lf 1117010363788755030) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490077) (lf 1103512763743715396) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 9060728938) (lf 2886000675) (lf 2886000675)) (node (lf 112713432342723) (lf 9150620987438333214772) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808365607) (lf 137997836484616) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260747) (lf 882780298319101960) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548899) (lf 3342681) (lf 8781587002582412951560) (lf 548899)) (node (lf 125905692565667) (lf 1080949682677350428) (lf 125905692565667) (lf 125905692565667)) (node (lf 1468229559387750466) (lf 918834387998048310) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 2040039) (lf 1130485979237498892) (lf 2040039) (lf 2040039))) (node (node (lf 1155085) (lf 131951596797963) (lf 855760900920426508) (lf 1155085)) (node (lf 1062944631225090188) (lf 1008923974476496982) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707800064226900869260) (lf 9150666026733141884986) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007219) (lf 137999044444186) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 100064618692662) (lf 8781505945485701529622) (lf 1220629)) (node (lf 31339772698647) (lf 1035913683316555804) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972369477) (lf 8265105231896812109908) (lf 48933972369477) (lf 48933972369477)) (node (lf 3195139) (lf 134702522892336) (lf 3195139) (lf 3195139))) (node (node (lf 102814874558611) (lf 1117010364392734806) (lf 8781505954281794551846) (lf 102814874558611)) (node (lf 12685107381) (lf 1116987273641803820) (lf 12685107381) (lf 12685107381)) (node (lf 105785658228184424664121374) (lf 8855464099248444571744) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211569) (lf 5534653800828964536328) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3539301) (lf 8191020978444014092300) (lf 1597603)) (node (lf 12282355879) (lf 963869286505037876) (lf 12282355879) (lf 12282355879)) (node (lf 114912455598217) (lf 8855464076158700388406) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630363545428901930) (lf 1103496267310956556) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7527046286980775231620) (lf 1116978478555529244) (lf 7231817312605183361044) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 1035953268822163556) (lf 12819226795) (lf 12819226795)) (node (lf 14966989007) (lf 963880278534307912) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 134701180649508) (lf 2023543) (lf 2023543))) (node (node (lf 117110136316053) (lf 1116994970222805003) (lf 8191102050933888303130) (lf 117110136316053)) (node (lf 7010591510958326464662) (lf 810742499382820908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775720983) (lf 1026937271729553492) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326217) (lf 1130507972423172152) (lf 3326217) (lf 3326217))) (node (node (lf 10537312397) (lf 1035951068658057312) (lf 101160975794224) (lf 10537312397)) (node (lf 12819325103) (lf 8265060178308352278580) (lf 12819325103) (lf 12819325103)) (node (lf 15101321425) (lf 125352782151780) (lf 15101321425) (lf 15101321425)) (node (lf 3326265) (lf 666607517547266056) (lf 3326265) (lf 3326265)))) (node (node (node (lf 13221568645) (lf 3473779) (lf 693631314334793740) (lf 13221568645)) (node (lf 32438747504683) (lf 954865385785163834) (lf 32438747504683) (lf 32438747504683)) (node (lf 927853687049044106) (lf 9150485882748046737466) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076833839) (lf 1103483073708097556) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695883) (lf 1080958476085461003) (lf 909808493555744788) (lf 1695883)) (node (lf 3557187619) (lf 9150359765465805717532) (lf 3557187619) (lf 3557187619)) (node (lf 101553901350691461164236816) (lf 8855473093253559795784) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16577650871) (lf 134701314867238) (lf 16577650871) (lf 16577650871))) (node (node (lf 1252047979033116695) (lf 1008918476045942860) (lf 8781559990880253329434) (lf 1252047979033116695)) (node (lf 12416639129) (lf 8265042159511796252716) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769431) (lf 8486511197877514797142) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162391) (lf 1130517868430622782) (lf 3162391) (lf 3162391))) (node (node (lf 15100780697) (lf 1117018059967332363) (lf 999900278654959672) (lf 15100780697)) (node (lf 15235375299) (lf 8412724202890844700724) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542276) (lf 1103463281693196296) (lf 195719848542276) (lf 195719848542276)) (node (lf 3227973) (lf 6272631650169745866760) (lf 3227973) (lf 3227973)))) (node (node (node (lf 145140366835721) (lf 85772108652572) (lf 7010528436916257636364) (lf 145140366835721)) (node (lf 837764100167843978) (lf 109961364357192) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323595) (lf 1035930175722438714) (lf 130306155323595) (lf 130306155323595)) (node (lf 7583965233) (lf 137998776008726) (lf 7583965233) (lf 7583965233))) (node (node (lf 14026940553) (lf 98963160465419) (lf 1071938082557329428) (lf 14026940553)) (node (lf 31339638464533) (lf 8855392004271011168284) (lf 31339638464533) (lf 31339638464533)) (node (lf 8265082710607389065360) (lf 963882478899740748) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1941693) (lf 134701583302698) (lf 1941693) (lf 1941693))) (node (node (lf 101715094462601) (lf 1035944469373550603) (lf 8781532974780047196196) (lf 101715094462601)) (node (lf 34638576115739) (lf 1035922479141044268) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305045) (lf 123153758814298) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 134703731114058) (lf 3162407) (lf 3162407))) (node (node (lf 12013838499) (lf 1117024658312331376) (lf 12013838499) (lf 12013838499)) (node (lf 117111747322053) (lf 98964503085108) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012121219110) (lf 1130507969201946632) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457357) (lf 7231952413996934955016) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 5534689831825006821388) (lf 1204357)) (node (lf 15369347237) (lf 900814493675225132) (lf 15369347237) (lf 15369347237)) (node (lf 5436416069) (lf 8265105215404137693238) (lf 5436416069) (lf 5436416069)) (node (lf 1974501) (lf 1103473177566429196) (lf 1974501) (lf 1974501))) (node (node (lf 81000834017446539126980612) (lf 10201653374) (lf 7674755338759085572108) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1117010365533585494) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 8855355999663247949896) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 1130511268944838682) (lf 2023603) (lf 2023603))) (node (node (lf 10182981046450943836164) (lf 1116992772475125814) (lf 8191291199919214952470) (lf 10182981046450943836164)) (node (lf 93696104730989123407855654) (lf 1080949679992946716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531270608053633044) (lf 963886876946251860) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3285391) (lf 134703328297008) (lf 3285391) (lf 3285391))) (node (node (lf 102264984453258) (lf 117657073336406) (lf 999890383050309670) (lf 102264984453258)) (node (lf 1548461) (lf 1116987274044571692) (lf 1548461) (lf 1548461)) (node (lf 123160269340878) (lf 8855473106447699329120) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375413) (lf 6272523563778688778248) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3391851) (lf 6272568601973985820684) (lf 1409359877)) (node (lf 12416508069) (lf 1035926880543096884) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 8855473083357955145782) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 1130534357749841932) (lf 16175177933) (lf 16175177933))) (node (node (lf 253963) (lf 837764098019508268) (lf 6272640663966070390804) (lf 253963)) (node (lf 16040583343) (lf 1080990364607578214) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 1008916274136957000) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 1103489671851704356) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283269) (lf 1008916276754251848) (lf 7453250302382673575962) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 819749697295401004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631447) (lf 116556689129556) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293453) (lf 1103496270263746616) (lf 3293453) (lf 3293453))) (node (node (lf 14832345229) (lf 1080987063388209163) (lf 111056580591664) (lf 14832345229)) (node (lf 1564857) (lf 918833288486420532) (lf 1564857) (lf 1564857)) (node (lf 6913040483) (lf 1080990361923174502) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 675614714117668872) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 7231862344203410636812) (lf 11074183301)) (node (lf 32438747488291) (lf 1080966175351767098) (lf 32438747488291) (lf 32438747488291)) (node (lf 1679437) (lf 918836587021303866) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332567638062) (lf 1103489670777962516) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 927837190414745734) (lf 94566456066059) (lf 7674674278363839266836) (lf 927837190414745734)) (node (lf 3959840787) (lf 810733703289798684) (lf 3959840787) (lf 3959840787)) (node (lf 123709085573321) (lf 1117002666804592712) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147449) (lf 1103486373450989606) (lf 8121147449) (lf 8121147449))) (node (node (lf 118209782161559) (lf 112159515033676) (lf 6789149506826970382372) (lf 118209782161559)) (node (lf 136901614297241) (lf 7822338316140471222316) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426865737) (lf 1008923972731666518) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293463) (lf 1130525565012131902) (lf 3293463) (lf 3293463))) (node (node (lf 15100747921) (lf 1080990361923141643) (lf 936856480538820676) (lf 15100747921)) (node (lf 46734412161093) (lf 9150593965840568942644) (lf 46734412161093) (lf 46734412161093)) (node (lf 195719848296484) (lf 1130488177992351752) (lf 195719848296484) (lf 195719848296484)) (node (lf 3227975) (lf 7674593206973476683784) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13490069641) (lf 100065759813686) (lf 765688908372852748) (lf 13490069641)) (node (lf 26941055131661) (lf 1117004867975446604) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 8855446063959214129210) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124990160) (lf 1130511268676403222) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1812111379) (lf 1116991671687872523) (lf 738672805482364950) (lf 1812111379)) (node (lf 1387139475112755220) (lf 963856089278496796) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8855446076609772716176) (lf 1008918473831350348) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8523735135) (lf 1130507971483648042) (lf 8523735135) (lf 8523735135))) (node (node (lf 828746454143238280) (lf 1117009264881107028) (lf 6789167522324991524902) (lf 828746454143238280)) (node (lf 1414164371814629402) (lf 1008900881645305900) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832803997) (lf 126450951569498) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 134704133767248) (lf 3309863) (lf 3309863))) (node (node (lf 15235080355) (lf 136348502573176) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 8264979114614571089974) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 1130514566271811592) (lf 16040911015) (lf 16040911015)) (node (lf 3244369) (lf 8191183105831576469512) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 882780299661443080) (lf 286725)) (node (lf 55528894275619) (lf 837755302798901276) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670170696942895236) (lf 7822320307239519846454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175128805) (lf 1103503963624030216) (lf 16175128805) (lf 16175128805))) (node (node (lf 221195) (lf 116558434230356) (lf 7010591487311040937996) (lf 221195)) (node (lf 1351106279510409228) (lf 1026937273474383956) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724033677) (lf 1035930175990972474) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 1103503964563554326) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 900819990092513334) (lf 7010528442413815775254) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 8486511165991677591580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107586627) (lf 1026932873683042380) (lf 6107586627) (lf 6107586627)) (node (lf 1040497) (lf 1103496269324222506) (lf 1040497) (lf 1040497))) (node (node (lf 50031738740763) (lf 1008923973335646294) (lf 7231952430489609371686) (lf 50031738740763)) (node (lf 105015911276699) (lf 9150611975841031946284) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 136347495776346) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309867) (lf 134705073340504) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335431) (lf 3342687) (lf 666609713886167052) (lf 1335431)) (node (lf 56628540203047) (lf 94568201404460) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286921) (lf 100062672404534) (lf 5973286921) (lf 5973286921)) (node (lf 2040049) (lf 137998104920076) (lf 2040049) (lf 2040049))) (node (node (lf 95118293049477) (lf 837755301926486044) (lf 999876089399148556) (lf 95118293049477)) (node (lf 3154468903) (lf 10201579610) (lf 3154468903) (lf 3154468903)) (node (lf 647243) (lf 8412670170690432434248) (lf 647243) (lf 647243)) (node (lf 1859763) (lf 1103503964831989786) (lf 1859763) (lf 1859763))) (node (node (lf 99516339626131) (lf 1008908580441292858) (lf 738675004505620506) (lf 99516339626131)) (node (lf 105015642841255) (lf 1116978477951549468) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098999269653364884) (lf 1008922871877861460) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3449251) (lf 16442392624) (lf 3449251) (lf 3449251))) (node (node (lf 1279038238836817932) (lf 9329000538) (lf 828755795830571050) (lf 1279038238836817932)) (node (lf 1564735) (lf 837768495193604148) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 123153758896224) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 7674476113383164837896) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 6125012663782550487052) (lf 4630618117)) (node (lf 1368201) (lf 918834389742878774) (lf 1368201) (lf 1368201)) (node (lf 99739700883462732043010058) (lf 9150666024534118629430) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080994217999302828) (lf 1103472078591655956) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 647215) (lf 94567060422700) (lf 747678907909849108) (lf 647215)) (node (lf 11216124826914795126800) (lf 10201579626) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 44535388905489) (lf 1008916274808094792) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986798647) (lf 134701180977188) (lf 7986798647) (lf 7986798647))) (node (node (lf 7822230220957683957892) (lf 1080973870792310856) (lf 7010591495007622332442) (lf 7822230220957683957892)) (node (lf 1405189058262908980) (lf 837764094731173932) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 135254360342678) (lf 1026938369496268886) (lf 135254360342678) (lf 135254360342678)) (node (lf 3260687) (lf 1130525564609478712) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 123154363039840) (lf 7453367412465659838520) (lf 4228112411)) (node (lf 5033730115) (lf 9150548929844295155764) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 1117019159881777254) (lf 6913024035) (lf 6913024035)) (node (lf 3244351) (lf 8191029983444245594120) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1237127) (lf 3219847) (lf 8781388846397831544844) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 963880281621315656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495239061920104516) (lf 954865384040333370) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131957436039342) (lf 137998642118676) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 3288473609) (lf 918833289358835764) (lf 7674728321559367811092) (lf 3288473609)) (node (lf 12550856883) (lf 7822320292945868685340) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353741) (lf 7896161338824648720460) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056429) (lf 1103496269055787046) (lf 2056429) (lf 2056429))) (node (node (lf 963870386017198214) (lf 112158642372619) (lf 936838887815643172) (lf 963870386017198214)) (node (lf 16711622837) (lf 963864884297777196) (lf 16711622837) (lf 16711622837)) (node (lf 52232909905947) (lf 1117010363385987158) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 134703328460868) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 131950724382826) (lf 999913472794493008) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 1026919679543509044) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 1103475376321282056) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162443) (lf 7674611221371986198536) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548875) (lf 3178841) (lf 909801897425715208) (lf 548875)) (node (lf 11611185315) (lf 85772108251164) (lf 11611185315) (lf 11611185315)) (node (lf 6912925769) (lf 9150485880549023481910) (lf 6912925769) (lf 6912925769)) (node (lf 16175128777) (lf 1103463281961631756) (lf 16175128777) (lf 16175128777))) (node (node (lf 1269899) (lf 123155503997024) (lf 828739303156154380) (lf 1269899)) (node (lf 130303739076749) (lf 1117009266021957716) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1080966172667363386) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056437) (lf 1130494776270176282) (lf 2056437) (lf 2056437))) (node (node (lf 12013756563) (lf 100064886997046) (lf 828744800714293270) (lf 12013756563)) (node (lf 1499191) (lf 8855464061865049227292) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 9150666036628746534988) (lf 14430134467) (lf 14430134467)) (node (lf 925793) (lf 1130525563669954602) (lf 925793) (lf 925793))) (node (node (lf 85232590957989897477251082) (lf 117654858416139) (lf 8191183122324250886182) (lf 85232590957989897477251082)) (node (lf 9224227824150619963546) (lf 9150620983040286703660) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451407) (lf 136347898544218) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506477) (lf 1103512765488545886) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597579) (lf 3424613) (lf 7453151215494289850380) (lf 1597579)) (node (lf 10847144912193109418018) (lf 837768496938434612) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933703852041) (lf 8855446061760190873654) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076604459) (lf 1130507969470382092) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7526974222789667537028) (lf 1008892087766876188) (lf 693635709696950292) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 1080987066072694880) (lf 7449468967) (lf 7449468967)) (node (lf 909391) (lf 954873080621727816) (lf 909391) (lf 909391)) (node (lf 2007269) (lf 1130494776941264932) (lf 2007269) (lf 2007269))) (node (node (lf 117108525703317) (lf 1080966172666970123) (lf 6272640667264605274138) (lf 117108525703317)) (node (lf 135802505322663) (lf 8486313016404165951532) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 8486529211176512684116) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 134706147213360) (lf 3227913) (lf 3227913))) (node (node (lf 12684861595) (lf 136347495645195) (lf 909820589123387434) (lf 12684861595)) (node (lf 11732696719070832476190) (lf 9150485879449511854132) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6510288977) (lf 9150621013826612281444) (lf 6510288977) (lf 6510288977)) (node (lf 3227961) (lf 6789068426640514777096) (lf 3227961) (lf 3227961)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 7010456379322219577356) (lf 9463472261)) (node (lf 1515657) (lf 100065759543350) (lf 1515657) (lf 1515657)) (node (lf 113813212455107) (lf 8265042167208377647162) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826572574823) (lf 1130496974890811412) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433745) (lf 94567060553772) (lf 765693306419363860) (lf 1433745)) (node (lf 1466419) (lf 7379472334386467536924) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 9150611991234194735176) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130743) (lf 1130534359360454692) (lf 16712130743) (lf 16712130743))) (node (node (lf 1252030385236402194) (lf 109959619084299) (lf 828746999737548826) (lf 1252030385236402194)) (node (lf 101717107974297) (lf 837764097147093036) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106603593) (lf 1117010363385856086) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195157) (lf 1130511271360757822) (lf 3195157) (lf 3195157))) (node (node (lf 6375858207) (lf 125351439925259) (lf 909828285704781880) (lf 6375858207)) (node (lf 14161584323) (lf 1080962874132348980) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 1117024657439916144) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 7010456377123196321800) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989885118226436) (lf 100064618266635) (lf 7674593209172499939340) (lf 1188989885118226436)) (node (lf 837765199746654370) (lf 109961364193352) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1495239061920055308) (lf 9150548933142830039098) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7584211025) (lf 1130494776001740822) (lf 7584211025) (lf 7584211025))) (node (node (lf 1187981) (lf 1008905281906409524) (lf 909808494495481876) (lf 1187981)) (node (lf 12550824083) (lf 9150503880653881835548) (lf 12550824083) (lf 12550824083)) (node (lf 123709085524113) (lf 963882476483821644) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007261) (lf 1103503965637296166) (lf 2007261) (lf 2007261))) (node (node (lf 101715094462613) (lf 1008922873824018516) (lf 7674728330355460833316) (lf 101715094462613)) (node (lf 16711622809) (lf 9150548925446248644652) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154224275482) (lf 1026943867054456922) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522845) (lf 1130534361507938372) (lf 3522845) (lf 3522845))) (node (node (lf 3422871587) (lf 8456585227) (lf 3422871587) (lf 3422871587)) (node (lf 117111478853827) (lf 1035926878798266420) (lf 117111478853827) (lf 117111478853827)) (node (lf 7986864231) (lf 1103483072902791176) (lf 7986864231) (lf 7986864231)) (node (lf 3293515) (lf 936823494652854280) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 9518817198302440800260) (lf 3359067) (lf 999873890375893000) (lf 9518817198302440800260)) (node (lf 125906229436579) (lf 1116978479696379932) (lf 125906229436579) (lf 125906229436579)) (node (lf 1468229559387799624) (lf 8265096208204882935862) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 1892553) (lf 1130488178260787212) (lf 1892553) (lf 1892553))) (node (node (lf 42334217805837) (lf 131951597019248) (lf 7674728317161321299980) (lf 42334217805837)) (node (lf 1062952877763674252) (lf 1035945572240769110) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898132620) (lf 1080966173606936634) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056439) (lf 1103483074110750746) (lf 2056439) (lf 2056439))) (node (node (lf 46731190509573) (lf 100062672109579) (lf 7674728322658879438870) (lf 46731190509573)) (node (lf 34638307680295) (lf 8855473069064303984668) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972254741) (lf 963886875604074580) (lf 48933972254741) (lf 48933972254741)) (node (lf 3219847) (lf 138001057775664) (lf 3219847) (lf 3219847))) (node (node (lf 85772310036618) (lf 1117010363385823243) (lf 882796792335859750) (lf 85772310036618)) (node (lf 12685107373) (lf 94566456573996) (lf 12685107373) (lf 12685107373)) (node (lf 105785658228184424395685918) (lf 9150612004428334268512) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244337) (lf 5682227753418909384712) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 8781316788803793485836) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 98966247784500) (lf 15503581351) (lf 15503581351)) (node (lf 13490495625) (lf 9150611981338590085174) (lf 13490495625) (lf 13490495625)) (node (lf 1630361895557480490) (lf 1130517865075179532) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 139275) (lf 1116978477548142603) (lf 693635712381304852) (lf 139275)) (node (lf 16040452267) (lf 1080989265095950436) (lf 16040452267) (lf 16040452267)) (node (lf 16040730831) (lf 8855401035659521736776) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 137999715532836) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516339626117) (lf 1116994971498381370) (lf 765696602269892634) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 8264961094718503436332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986683991) (lf 8855473099850629562452) (lf 7986683991) (lf 7986683991)) (node (lf 3178765) (lf 1103489673193881656) (lf 3178765) (lf 3178765))) (node (node (lf 12684861589) (lf 1035951066443415563) (lf 1071957873766367280) (lf 12684861589)) (node (lf 12819292335) (lf 918833287144243252) (lf 12819292335) (lf 12819292335)) (node (lf 15101305041) (lf 9150666049822886068324) (lf 15101305041) (lf 15101305041)) (node (lf 3359035) (lf 8191020976244990836744) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3506547) (lf 8191048000041778364428) (lf 10000375941)) (node (lf 58827026571307) (lf 963872585039921210) (lf 58827026571307) (lf 58827026571307)) (node (lf 113263389532298) (lf 900822188511789114) (lf 113263389532298) (lf 113263389532298)) (node (lf 69826438324303) (lf 1130504671472320532) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433735) (lf 1080958477897957420) (lf 81369766428692) (lf 1433735)) (node (lf 3557187603) (lf 774704906270769180) (lf 3557187603) (lf 3557187603)) (node (lf 114912858317001) (lf 9150620998433449492552) (lf 114912858317001) (lf 114912858317001)) (node (lf 1117028512710705334) (lf 137999849750566) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10256777044239291965458) (lf 1026932871938015243) (lf 936833390794637338) (lf 10256777044239291965458)) (node (lf 16711622839) (lf 8486403088396713525292) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882121) (lf 1008923971389489238) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211543) (lf 134702925807678) (lf 3211543) (lf 3211543))) (node (node (lf 1286289) (lf 1117018061242564708) (lf 1071957873766629432) (lf 1286289)) (node (lf 1017928978064244931) (lf 8486511179185817124916) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 195719848542244) (lf 1130484879457419272) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342661) (lf 738665108900970504) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10268778629) (lf 94568201642028) (lf 7231889365801174908940) (lf 10268778629)) (node (lf 837765199679471754) (lf 1008918476918358092) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724082829) (lf 102261695660090) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194349) (lf 1103483073842315286) (lf 16175194349) (lf 16175194349))) (node (node (lf 1712273) (lf 1080962874132037643) (lf 6272586621870053474326) (lf 1712273)) (node (lf 1387139475112869924) (lf 9150539909450900865052) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8855378520966094717072) (lf 1008918473160212556) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1810621) (lf 138000118186026) (lf 1810621) (lf 1810621))) (node (node (lf 10268876937) (lf 116555346771979) (lf 936838888352776228) (lf 10268876937)) (node (lf 34638576050203) (lf 94565114265644) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 1080989262411497562) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 138002265997386) (lf 3211559) (lf 3211559))) (node (node (lf 15235063971) (lf 131950456062064) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 9150666023434607001652) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911075) (lf 1103489669972656136) (lf 16040911075) (lf 16040911075)) (node (lf 3490125) (lf 7453313342881852227592) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 5682263784414951669772) (lf 1335429)) (node (lf 12148056197) (lf 954857689203769388) (lf 12148056197) (lf 12148056197)) (node (lf 5973286981) (lf 8855401025763917086774) (lf 5973286981) (lf 5973286981)) (node (lf 16711983305) (lf 1130494775330652172) (lf 16711983305) (lf 16711983305))) (node (node (lf 81000834017453136398098442) (lf 10201579531) (lf 909804096448970764) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 117657945751638) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 9150503904843137646664) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 1130514567479771162) (lf 2056419) (lf 2056419))) (node (node (lf 10182981059645083369476) (lf 100064887291958) (lf 999881586957287446) (lf 10182981059645083369476)) (node (lf 93696104703966975552176150) (lf 1116978477548781596) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1531272257522401300) (lf 1008922871206723668) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293443) (lf 138001863180336) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 123154631229530) (lf 855777391849898026) (lf 1286173)) (node (lf 1548445) (lf 8264961099116549947444) (lf 1548445) (lf 1548445)) (node (lf 15034212566) (lf 9150621011627589025888) (lf 15034212566) (lf 15034212566)) (node (lf 3391797) (lf 630578717843881992) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3441003) (lf 675616913140924428) (lf 2483101701)) (node (lf 11208532105) (lf 98966247915572) (lf 11208532105) (lf 11208532105)) (node (lf 58829979623499) (lf 1035927978309894198) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177901) (lf 1103464382010146836) (lf 16175177901) (lf 16175177901))) (node (node (lf 385035) (lf 900814488306286603) (lf 747678905225494548) (lf 385035)) (node (lf 1071961176664260774) (lf 1117019161626607718) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1071978771065200842) (lf 1080973869248626760) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8523800679) (lf 1103492970386636836) (lf 8523800679) (lf 8523800679))) (node (node (lf 6641530511650192507012) (lf 1008916277022687304) (lf 765696604954247194) (lf 6641530511650192507012)) (node (lf 9076653868811560468630) (lf 9150404810258172526636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068439) (lf 9150666041026793046100) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326221) (lf 1130517868027969592) (lf 3326221) (lf 3326221))) (node (node (lf 103914386137229) (lf 1080987065200279648) (lf 114355115524144) (lf 103914386137229)) (node (lf 1548473) (lf 8265096207105371308084) (lf 1548473) (lf 1548473)) (node (lf 7181475939) (lf 1117019159479009382) (lf 7181475939) (lf 7181475939)) (node (lf 3506491) (lf 6789077433839769534472) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 7453223273088327909388) (lf 13221666949)) (node (lf 58827831894059) (lf 1116994972370796602) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921925) (lf 954865381624414266) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361578709332299202606) (lf 1130514567077117972) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187857) (lf 94567329153068) (lf 828743701202665492) (lf 1187857)) (node (lf 12282405043) (lf 8486322014807327686684) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353743) (lf 109959619362888) (lf 132506252353743) (lf 132506252353743)) (node (lf 8120901689) (lf 1130507971215212582) (lf 8120901689) (lf 8120901689))) (node (node (lf 118209782145171) (lf 1080976068271767563) (lf 7231871364596804927524) (lf 118209782145171)) (node (lf 1515701) (lf 918828890439909420) (lf 1515701) (lf 1515701)) (node (lf 66526963769417) (lf 1026938371241181270) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 1130534361105285182) (lf 3326231) (lf 3326231))) (node (node (lf 1843353) (lf 1117019159478976523) (lf 8191291225207982391364) (lf 1843353)) (node (lf 55530505183301) (lf 1008905281033994292) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789637) (lf 1103472077786349576) (lf 15369789637) (lf 15369789637)) (node (lf 3260743) (lf 747672310840082440) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13490135177) (lf 102264783069242) (lf 8781415867995595816972) (lf 13490135177)) (node (lf 24741897609229) (lf 112160387612748) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 9150593969139103825978) (lf 121509793849485) (lf 121509793849485)) (node (lf 974947) (lf 1130514567211335702) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 1116991672963498036) (lf 738672808166719510) (lf 1812127763)) (node (lf 99517816152213) (lf 8855401011470265925660) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 8855446073854818779212) (lf 1728595) (lf 1728595)) (node (lf 8523735103) (lf 1103489672254357546) (lf 8523735103) (lf 8523735103))) (node (node (lf 1269787) (lf 1117009263874179083) (lf 7010528451209908797478) (lf 1269787)) (node (lf 1414164371814563866) (lf 8855446056262632734764) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832738461) (lf 1080990361923141722) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 138002668650576) (lf 3326247) (lf 3326247))) (node (node (lf 12013887651) (lf 136347898544139) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 8486340043499488362550) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 1103496267042521096) (lf 16577781927) (lf 16577781927)) (node (lf 3293521) (lf 8781478916191355863048) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 548869) (lf 3473749) (lf 8191237149027105013768) (lf 548869)) (node (lf 55528894341157) (lf 900805697582202908) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 7896107283534492270646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711999717) (lf 1130525561388253192) (lf 16711999717) (lf 16711999717))) (node (node (lf 352267) (lf 117657945825366) (lf 7231952416195958210572) (lf 352267)) (node (lf 95119232770189) (lf 1035944472729141332) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 8855473085556978401338) (lf 121510062301325) (lf 121510062301325)) (node (lf 679987) (lf 1130525562327777302) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 954863185621057590) (lf 7453250300183650320406) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 8855446047466539712540) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 1035940072937799756) (lf 14430150867) (lf 14430150867)) (node (lf 1040481) (lf 1130517867088445482) (lf 1040481) (lf 1040481))) (node (node (lf 50031738707987) (lf 1008923973604081750) (lf 7453313359374526644262) (lf 50031738707987)) (node (lf 105015911211163) (lf 1026915281496997932) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 8456585306) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375405) (lf 138003608223832) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597575) (lf 3514795) (lf 6789068428839538032652) (lf 1597575)) (node (lf 1324087980348203042) (lf 1080958478770372652) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 48933703852101) (lf 100064014581814) (lf 48933703852101) (lf 48933703852101)) (node (lf 1974473) (lf 1103483073171226636) (lf 1974473) (lf 1974473))) (node (node (lf 112711552835717) (lf 918820095219302428) (lf 1071933684510818316) (lf 112711552835717)) (node (lf 4228243499) (lf 1026943870544150624) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 954873079279550536) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 1130525562596212762) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670547) (lf 1035930175722176523) (lf 6789140494130157486106) (lf 117108525670547)) (node (lf 105015642841239) (lf 7379508371979579588652) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098995421161226388) (lf 8855446078252865290324) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3383707) (lf 16845045808) (lf 3383707) (lf 3383707))) (node (node (lf 156132597465100) (lf 131948912263179) (lf 8781478934883053535274) (lf 156132597465100)) (node (lf 69823216705591) (lf 7822320306140008218676) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018385) (lf 9150666047623862812768) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408183) (lf 630578720528236552) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 6272586616372495335436) (lf 2483200005)) (node (lf 12416491657) (lf 954863186761908278) (lf 12416491657) (lf 12416491657)) (node (lf 99740291179273090748661770) (lf 1080963974583681078) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 1103473178103300116) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105864873607178) (lf 1008900883859898412) (lf 8781397857995132813332) (lf 9961593105864873607178)) (node (lf 11216124826914795126800) (lf 1117024659184746608) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192781) (lf 8855446071655795523656) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 1103503965503078436) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957885309060) (lf 1080973871060746312) (lf 7231952423892539605018) (lf 7822230220957885309060)) (node (lf 171531867463734) (lf 8486340038001930223660) (lf 171531867463734) (lf 171531867463734)) (node (lf 135254830145686) (lf 1035945568885227606) (lf 135254830145686) (lf 135254830145686)) (node (lf 3293455) (lf 1103512762938409016) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 123153758814219) (lf 7674728341350577111096) (lf 6375596059)) (node (lf 614467) (lf 963869284760207412) (lf 614467) (lf 614467)) (node (lf 15369789635) (lf 1117024657037197418) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 8781325793804024987656) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1368199) (lf 3416479) (lf 6272640659568023879692) (lf 1368199)) (node (lf 102816082665643) (lf 109961364062280) (lf 102816082665643) (lf 102816082665643)) (node (lf 12248998395249496195084) (lf 963872580879171642) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1080995317645164718) (lf 1130534358286712852) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5435957257) (lf 954862082686615563) (lf 882786896731209748) (lf 5435957257)) (node (lf 12282388643) (lf 8412616103305648078876) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556881) (lf 8265096220299510841420) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056413) (lf 1130517866820010022) (lf 2056413) (lf 2056413))) (node (node (lf 963870385950048390) (lf 112159515197516) (lf 90165859450916) (lf 963870385950048390)) (node (lf 136901614280857) (lf 8265105209906579554348) (lf 136901614280857) (lf 136901614280857)) (node (lf 52232909840411) (lf 9150666042126304673878) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 138001863344196) (lf 3440925) (lf 3440925))) (node (node (lf 2885984291) (lf 136347495776267) (lf 8781650092559614853200) (lf 2885984291)) (node (lf 97926681079912863791333380) (lf 1035926877456089140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1130496974085505032) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 765686709349597192) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286739) (lf 3227993) (lf 936823495189987336) (lf 286739)) (node (lf 12148056227) (lf 1026906487148806172) (lf 12148056227) (lf 12148056227)) (node (lf 1468220762757857346) (lf 900819989488533558) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 1974503) (lf 1130484879725854732) (lf 1974503) (lf 1974503))) (node (node (lf 1400971) (lf 126454038577163) (lf 8781478918390379118604) (lf 1400971)) (node (lf 846771849111306380) (lf 116558434123860) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854109071898132676) (lf 1116994970223198266) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007267) (lf 1130496975293464602) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 1008906381418037302) (lf 8781478923887937257494) (lf 14161240211)) (node (lf 34638441930791) (lf 9150611967044938924060) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 1080976069211586636) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 1103512761998884906) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957988797898440714) (lf 117657073172566) (lf 8781478932684030279718) (lf 85232590957988797898440714)) (node (lf 9224218816401005428890) (lf 1035922480751755308) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451359) (lf 8486529217773582450784) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522861) (lf 1130534363252768862) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3457381) (lf 7674512144379207122956) (lf 1335443)) (node (lf 11745419427) (lf 900818891721736244) (lf 11745419427) (lf 11745419427)) (node (lf 12101460473106039078920) (lf 9150593966940080570422) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1630363545429098570) (lf 1103489670241091596) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7527046280383705464964) (lf 1035913683047514123) (lf 6789095454835348815892) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 1117015863091724384) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 963880277460566088) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 1103475378200330276) (lf 2007253) (lf 2007253))) (node (node (lf 99516071190661) (lf 1080966174479351866) (lf 6789149501329412243482) (lf 99516071190661)) (node (lf 135802505322647) (lf 810742498040643628) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401683) (lf 8855464092651374805076) (lf 5973401683) (lf 5973401683)) (node (lf 3260681) (lf 138004682096688) (lf 3260681) (lf 3260681))) (node (node (lf 14832345243) (lf 136348770959450) (lf 8191264189316566958122) (lf 14832345243)) (node (lf 11732696719070564040734) (lf 900818889976905780) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025212113) (lf 1035953267077333092) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277113) (lf 7231790284410349322248) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10000343173) (lf 3391859) (lf 7453178237092054122508) (lf 10000343173)) (node (lf 101166211170440) (lf 1116992773347541046) (lf 101166211170440) (lf 101166211170440)) (node (lf 113263389532354) (lf 8486403096093294919738) (lf 113263389532354) (lf 113263389532354)) (node (lf 69826572574799) (lf 134700106907668) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1695889) (lf 94565113888779) (lf 828743699055116308) (lf 1695889)) (node (lf 3691421747) (lf 774704903854850076) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461298487312) (lf 1026930674659786824) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577781975) (lf 1103475378334548006) (lf 16577781975) (lf 16577781975))) (node (node (lf 1252047977422446610) (lf 109960491941960) (lf 8191183115727181119514) (lf 1252047977422446610)) (node (lf 136901614297269) (lf 7822320301741961707564) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426882133) (lf 117656200626262) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227925) (lf 1130514569895690302) (lf 3227925) (lf 3227925))) (node (node (lf 10537345169) (lf 1080989262411497483) (lf 936849883469054008) (lf 10537345169)) (node (lf 15235326147) (lf 1116991671688183860) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 1103458883646619656) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178821) (lf 7674539163777948139528) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1188989885118226436) (lf 109960223064075) (lf 747674509863337996) (lf 1188989885118226436)) (node (lf 783720904639398026) (lf 1080973871933161544) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082885) (lf 963872583295090746) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584210993) (lf 1130496975025029142) (lf 7584210993) (lf 7584210993))) (node (node (lf 14026940557) (lf 1026919677798285323) (lf 936830092259754004) (lf 14026940557)) (node (lf 1482805) (lf 918820094346887196) (lf 1482805) (lf 1482805)) (node (lf 132506252353681) (lf 8265105227498765598796) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007229) (lf 1130525563401519142) (lf 2007229) (lf 2007229))) (node (node (lf 10268893321) (lf 1008922874092453972) (lf 882795692824231972) (lf 10268893321)) (node (lf 16711622809) (lf 963864886713696300) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154224209946) (lf 1080987063388209242) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178789) (lf 1103496271471706186) (lf 3178789) (lf 3178789))) (node (node (lf 11208532131) (lf 9329164394) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 1080962874132480052) (lf 117111747289283) (lf 117111747289283)) (node (lf 65428391780391) (lf 1130504670667014152) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375437) (lf 74772696662024) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1071931485487562760) (lf 1106053)) (node (lf 12148121765) (lf 85772108546076) (lf 12148121765) (lf 12148121765)) (node (lf 1468229559387799618) (lf 9150539923744552026166) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 16712081637) (lf 1103472078054785036) (lf 16712081637) (lf 16712081637))) (node (node (lf 80999653353768227677749252) (lf 136349643497592) (lf 882782498684698636) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 117657945587798) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 1116994970625966138) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 1130504671874973722) (lf 2023651) (lf 2023651))) (node (node (lf 46732801187861) (lf 1080963975456096310) (lf 882787996242837526) (lf 46732801187861)) (node (lf 34638307680279) (lf 9150620974244193681436) (lf 34638307680279) (lf 34638307680279)) (node (lf 1531272257522516036) (lf 8855401042256591503444) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227907) (lf 134702925594672) (lf 3227907) (lf 3227907))) (node (node (lf 102265051635850) (lf 1117010364661170262) (lf 936839987864404006) (lf 102265051635850)) (node (lf 12685107357) (lf 9150666019036560490540) (lf 12685107357) (lf 12685107357)) (node (lf 105785658223678075989245982) (lf 1026943868799320160) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309873) (lf 6051162634893771505672) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3408231) (lf 5682272791614206427148) (lf 1089541)) (node (lf 15503646887) (lf 1008905282778824756) (lf 15503646887) (lf 15503646887)) (node (lf 14027399305) (lf 1026920779055136822) (lf 14027399305) (lf 14027399305)) (node (lf 13355938164155175485482) (lf 134699570364428) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 253969) (lf 1116978478823964700) (lf 6789140490831622602772) (lf 253969)) (node (lf 12819226791) (lf 1117018062114979940) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 9150548940839411433544) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 1103483074781839396) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670533) (lf 102263910547514) (lf 6789167515727921758234) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 8412535047308448284716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401623) (lf 1035944470984310868) (lf 5973401623) (lf 5973401623)) (node (lf 3195149) (lf 1103492971728814136) (lf 3195149) (lf 3195149))) (node (node (lf 14832345237) (lf 123152416636939) (lf 936856480001851440) (lf 14832345237)) (node (lf 105015844192430) (lf 8855355988668131672116) (lf 105015844192430) (lf 105015844192430)) (node (lf 123709958095056) (lf 1080989263351119972) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391803) (lf 8781316786604770230280) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3539315) (lf 6272631652368769122316) (lf 11074117765)) (node (lf 32438613270563) (lf 102264782667834) (lf 32438613270563) (lf 32438613270563)) (node (lf 112163810721930) (lf 7822338323837052616762) (lf 112163810721930) (lf 112163810721930)) (node (lf 69826438291535) (lf 1103486372243030036) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695879) (lf 1116987273641295883) (lf 7010591491709087449108) (lf 1695879)) (node (lf 3959873587) (lf 8855247889082935050268) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573325) (lf 1035937873914544200) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 1103483074916057126) (lf 2039929) (lf 2039929))) (node (node (lf 100615582834835) (lf 1035940071326973963) (lf 999883785980543002) (lf 100615582834835)) (node (lf 12416639129) (lf 9150485875051465343020) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332425) (lf 8855446079352376918102) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 138001460691006) (lf 3227927) (lf 3227927))) (node (node (lf 1843357) (lf 125352782102539) (lf 8191264200311683235902) (lf 1843357)) (node (lf 1613893) (lf 1008905279691817012) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 1103464381204840456) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162439) (lf 738665111585325064) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13490004101) (lf 94568201674796) (lf 7453250294686092181516) (lf 13490004101)) (node (lf 1417261) (lf 112160387448908) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 1080966172667232314) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194321) (lf 1130504671606538262) (lf 16175194321) (lf 16175194321))) (node (node (lf 1204243) (lf 1080962875944468532) (lf 8191048005539336503318) (lf 1204243)) (node (lf 1387139475112869908) (lf 954848891365916700) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 8855446076609906966672) (lf 8412724216084984234060) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1126034063100707004) (lf 1103483075184492586) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 12416393365) (lf 1080980466318344203) (lf 999889283538681892) (lf 12416393365)) (node (lf 32439015923739) (lf 94566456442924) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304989) (lf 1117018059967332442) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 1130525565817438282) (lf 3227943) (lf 3227943))) (node (node (lf 11476983971) (lf 131949851967499) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853765) (lf 1080962875072053300) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007335) (lf 1130511267736879112) (lf 15504007335) (lf 15504007335)) (node (lf 3178833) (lf 7674674271766769500168) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 6051198665889813790732) (lf 1597573)) (node (lf 15369412773) (lf 963864888458526764) (lf 15369412773) (lf 15369412773)) (node (lf 4899512329) (lf 963870384271835190) (lf 4899512329) (lf 4899512329)) (node (lf 2040037) (lf 1103475376589717516) (lf 2040037) (lf 2040037))) (node (node (lf 95117487743109) (lf 10201686142) (lf 8191264172823892541452) (lf 95117487743109)) (node (lf 3288719399) (lf 123155503644762) (lf 3288719399) (lf 3288719399)) (node (lf 663631) (lf 918844283602698312) (lf 663631) (lf 663631)) (node (lf 2056403) (lf 1103496268250480666) (lf 2056403) (lf 2056403))) (node (node (lf 83418980840616371454885892) (lf 954865384912748602) (lf 1071939182068957206) (lf 83418980840616371454885892)) (node (lf 105015777091751) (lf 85770363551772) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 1080980466318393428) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 138002265882672) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 125351037190155) (lf 909820588183650346) (lf 15944730714125)) (node (lf 12685058221) (lf 819754095341912116) (lf 12685058221) (lf 12685058221)) (node (lf 15034212558) (lf 1035951068054077536) (lf 15034212558) (lf 15034212558)) (node (lf 3424565) (lf 6789032397843495747592) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3457387) (lf 7674521151578461880332) (lf 4630585349)) (node (lf 1368229) (lf 1080962876816883764) (lf 1368229) (lf 1368229)) (node (lf 50033081278531) (lf 1080963973644107830) (lf 50033081278531) (lf 50033081278531)) (node (lf 15906676941) (lf 1130485979774369812) (lf 15906676941) (lf 15906676941))) (node (node (lf 647179) (lf 918828887084204043) (lf 6789149498030877360148) (lf 647179)) (node (lf 62125695672337) (lf 126454038773862) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 1117002666804461640) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 1130514568150859812) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822122132367603810436) (lf 1026930672914726923) (lf 8781415875692177211418) (lf 7822122132367603810436)) (node (lf 1515577) (lf 819749698637578284) (lf 1515577) (lf 1515577)) (node (lf 135254830145746) (lf 1080980467258097748) (lf 135254830145746) (lf 135254830145746)) (node (lf 3162383) (lf 134702523154488) (lf 3162383) (lf 3162383))) (node (node (lf 121506572181645) (lf 1117015861950873696) (lf 122052099637296) (lf 121506572181645)) (node (lf 12752224440) (lf 9150539922645040398388) (lf 12752224440) (lf 12752224440)) (node (lf 6778806339) (lf 126452293779558) (lf 6778806339) (lf 6778806339)) (node (lf 3522875) (lf 7231799291609604079624) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 7674584201973245181964) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 102264782962746) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 954865382698156090) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957436235982) (lf 1103496267847827476) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1140957193) (lf 819754097288069172) (lf 8781478922788425629716) (lf 1140957193)) (node (lf 12550840499) (lf 819740902544556060) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556937) (lf 9150666034429723279432) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988264353848) (lf 1103489671985922086) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 819738705199775878) (lf 1080976070084001868) (lf 7010528450110397169700) (lf 819738705199775878)) (node (lf 12416622745) (lf 8265096202707324796972) (lf 12416622745) (lf 12416622745)) (node (lf 12691792317210438565960) (lf 8855473100950141190230) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162395) (lf 1130514570298343492) (lf 3162395) (lf 3162395))) (node (node (lf 1843345) (lf 1117019160754192486) (lf 999906875724726340) (lf 1843345)) (node (lf 55531042054213) (lf 1026919678201331764) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 1130493675550572552) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 765686706665242632) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7379382255801213173892) (lf 109961364430920) (lf 909804095509233676) (lf 7379382255801213173892)) (node (lf 26941055082509) (lf 963886878691082324) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 1008908579568877626) (lf 130305886871693) (lf 130305886871693)) (node (lf 974931) (lf 1130517865746268182) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 98965107228724) (lf 6789149499130388987926) (lf 10134659219)) (node (lf 103916265447573) (lf 9150548916650155622428) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 9150593979034708475980) (lf 5839167571) (lf 5839167571)) (node (lf 8523604031) (lf 1130511270018580522) (lf 8523604031) (lf 8523604031))) (node (node (lf 32437673631771) (lf 1117009265149542484) (lf 7453250308979743342630) (lf 32437673631771)) (node (lf 1414162721943142426) (lf 9150593961442522431532) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008927826794610844) (lf 1117019159478976602) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3162411) (lf 1130525566220091472) (lf 3162411) (lf 3162411))) (node (node (lf 15235113123) (lf 136348771008632) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167502018) (lf 837769593363054646) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526567) (lf 1130517864806744072) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342673) (lf 855758701897170952) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p40378 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71c96252c984da4a647888f2f04f2039476692c78496382a962c3c5031611143b288470fd5214606388510e8d4b0e37192c1811a065a95fc6a10d2a0194033833925414af607f815ea573053411392b18eb2211c3bc528d81ca2d960a6806b16871d4c567c8630e512316432874c84db4a6478886e304da2d145ba825d118a2b3c043869f0d2a2d0c5b283b51e5e4a947c1920d1f1e12ac95580e51c1605bc29f816496cb2d0c94c92b11e212d0e74492991e221b8c1368b4516ea097456780870d3e1a5479792a51f0648347c785490a722d92136cacf25323c4404386e304da2d345ca825d251a0adc1da8ef11e5e2cfc9528f83241a0eec7c78f4916860c4c74452b390d22132946d2991e2209b494c8f110dc62d345ca825d010e2b3c79792a51f061a7c34a920d1f1e12ac955928d1d12152429c8b6ea5331b8c40ac08f256509b61368acf010e4a647c792b10536205479752b1810e2b3c37183b7061a0cac77881eb054a089c3b987110f223cbc94682c0a533021c1368acf0dc612ac5a183b7061a0cac77881eb054a089c3bb87190e86031c946c0dd00ca3cbc95280e101ca3e0c71d8e0b011601340b7807f01b613540574b438956034406c829b255a3cbc75492ab0ace4a940708b431ef148ce23a8454968711547c184751c751be607b80fd253109b637c8f8f159e09b414d82b31e5e3c440438815a54a1dbe9068f8284db1be47c78e89159e4a3440a86e30d421a541db830d06a23d2419c823104da3c443b78ea901fa05345a183c1078e3de48fcc09124652d0e3aa87150e261d4c388873501fa021c5a18037002a079c766805b00ae08f47338e3b1c16037c0cf809696871d4c3aa87110e2a1ea438992b104462d0c8fc8ecd040a0052958c2ef068547e61118b4304123b325a1c70306891dbe7a486e90dc61a84346808d0336006c07b81011cce0c1c111814d1d9a1d4c17987110f520d0a37cce89159e4a3437486e30d421a34255858b0df202242b38ea9011a066c95c801b005e03dc0808f111cce2d0c1db830d06a205547a483070ea6088c3888ecd0ede079c179804704152d0e04686e3032e2b3c14d8f2f255603840d58e3a90a3089c392c71f0ef51be62c2858b0b024a3440a86e30d3e1a547bc8091257215247888b6716862dac2de862f107a1c9442886f925623aa237cc56506ee1be48fc483b90ce20ea95dc77b018e1c7c3a352ad8dc64ab295cc6e325670acc13852afa41a3e3a567cf2f0dc62b3c1db830d018202ec05b82c10f221e4c38887150ee61f5c39b92b301a609c49578f111f1e12cc25b8f831ef24adc778832b1d12070c7548197035206ac7338e3b08be010404d52b781824ad60f58226a5670c3406180c125663aa40e181c71d123e3c19585a3241a3bc42968f83044e3e2c0098421081d4ace04692b3255e167c7c74acf81a2036415b82b3255e3bc47978f111f1e07ac2cf80c1017602dc95982c11d521e44388877f03ae097c0c2817f159d4ace37192b183ae065a957c6e30396071c7448ea9255b041c0cd52ab8582031c954c791254f218c39f52a581d20b043c887110e7e127c06352a380aa02aa950c6e301aa0eda94fc6e3253b03341db528d8c3e4a3494e861b172d4a76946929b8e0a2e6a94cd2911d514a5e5cd8705172d4a56373869f0d1a0fd42915293843e493a948c6e3251f02340cd528d8e064a345ac86190e122e62946cb770dc62d3446e8f8b0dce1a7c34685550ab628ac5b78b630a4a49dc091819915aa4a2e0c08ea8a5131abc1f985790a454a1e35786e0a50b07e40fd86a8a507056c19c5281830206823cec8670f3949fe35882dd060d49f636686ab06aa1b8293dc1f5006949e61cb812b0d560b7c1b38306a4ef1abc283857b025a149293ac5010a312e1e42886888ecf1d9c402c85f100920565c38703170a1c143128b828e4f1c9c40a856a8adb15b41bd9273903a209c3de5271900249be4348814a4db1a2440c885f10a149ae3b3879f90be1e7a934c5030ad9499e01780310b9d49961ce86f6a4c70acc1355261856209ba27dc5790c7e0fe424744f189e2033c27d525f8a9a497627f8516a4b7006c0188400a4b3425c13f91b883e707cc0f89242a4af0e2c9219255811e07c4159826ea4a715d40f0525185fa040c09e524f8d620d741cc8304a49b05a4925c0ff02794926002829f0452491e16292458ee6218c3c8438f8dc60e541c752438dc60e3a3e0c8630f8149061cd86f6a47f033c0f0523d80c603c40ba807ea4771f7491cc8470eb148de1c982df060948d606980d7006907d60f981f50d5148ce25b8458a4631b2c2ce522f8976036a916c575092948ae078816f03c148a6906920ea44f05a4912c0ff027d488e2ba8498a44316cc90fc4b309f148763718c90a437103c90cc4cb242f1f5c90ac8630fed151e2a386990a81484e2da86f6a42316bc37b520f9bf6159c703445181220f2c228520d8b66482e259859ea413018c079843300fd114623784b108a1481e2be83a30ded48162be86f6a40707dc135482b90ce20aa900c69f0d22190c8ffc5750ded47f6353869906ae08dc19c51fb887a15c28fcc5bd0d1147de26d84ed01b547d60878194a3e747cc693854f1aad47ce2a985591a2d47c6284850b006947be0fb82b1047147b62c185030ad547ae26184c919fd) (ReplayFast.packedGroup 6 0x38c25180c7063e2e4474981c716d63caa5c8c08d25592dae04184a30ef61c7c3ef87750e2a1f9c53b84b71e3e18b422f8a79878e111a53bc4a30b4614b479384210be2105218fc30d1ce64bdc0e5929125863cac07b92c50a5a054211ec18f0dce1b9437182b7063e4b3453c823d076e0cac11b8b6b1c4a39cc97b81cb25863cac0e881d7241a167c79184b71e3e1254316845f14ed2dae05b82a9010e019c5b5827b26360b043c887930e221c543bf87371722483407a92eb01b64b0c0d484b1033a025c002804104c218b472e4b918dca19ec5c886711cfe070c11f8ea11d864b0c0ce930a97232e2c98e8b9096d71b9470981c30396385471c92c3241a074433d8e350ce22aec5648651158108f60c78a790552021c18f92cd056e019c37183b7061a0cac11b92e5263e384c5b582791c3208f46e89313094612bc71a920d1c712dae70982a9010e1a7c34a931b261e38d490680f51c72036c2588e310a9218b429c8b6aa63f09ec946849b094612bc98d80db01ea077c2cf8f7ea6372374468865111954b9615480871c4a4c6c9068f2309464b9298ec65117314c6e15480871e5612bc972d2e5263300e406f92e2a51b021c13d80e1251929e618f92cd2532063c77a8e2114f2038404182a3056e1b8c98b83b7061a0cac737928d262609fc6f3823d1d6129e618f92cd2532388477a82b7031e1b9c37286e3076e0cac73792f503964b0c78681d103ae48342cf867b1e0e12dc33884951e06117c53c5317894612bc783920d1e194c5607b80fd25223a3a989c0e5018e1cfc3a187110e321ca43ab931180d6000c0a6530f81d2128c978530d858e031a985c0e100864c2604b82c1260f1cdc982c8650f254c0e04893018962036a97cd2f9018d4bfe42c8756a5fb1d5c97dc8590e854be63a292f3a472053218fc23f063d4bc60638671058f1d1c16392ef8e3e1e5a975d2e91d4e072c73452e98386071c74352cb800e1042946c2a3255539de04280871d1d2cb607480e51bfd0c7e15b808b2542019c0c786e90dca1b8c350869f0d1a0a4496583b7061a0c7c195830501da036c96e92a302224a349748b2d25de0bcc77c8e771e2a3a5c15492eaa5df1a8434f81111ca238fc72182a325d7070c9754b2d96662cbc11b865116594bae042849b01161a7c34e80fd255603a407292ef25da3cf49758deea5df022c34f869d1baa3984975c04d096202bc91a848507a94ba674592f325d54a3637486e505224a8c04592f925e24a3433d84d9015e4bbc7358e8b01fa4ba2977c2791d1e39bc77c92ef1c994be697992f504f24bde74981c31ce54bd674781c31cdd4bce73581c31d154a3637486e505224a8c350868d060a4bc49468e8b25d7021497552f19d263ad47398f151ca24bbe07e92eca547022c0d992a2a5db0bcc1a1814d25ce1ea2946c08b04f23a3c7378ef901fa4bb40558037009a4a346f352ed8366074472682f3147a28fc3258a42a5d7126c37486e50522022c350869f1d6a39ac7458eb101fa4ba405780ab08b606cc0889235078211340a68ebf0eaa18b438a87e7088d4ba601b804d251a377a973c8630ea54b961228deaa5c701ac06392a7a54e1ca2968c53902a91d964238764a5970adc3718231076d4a8637192ca831f1ba437286e3031e4b4404592a10df20adc14892cb83ee09d237cd2a11d9a3bc40f2818f04ee1ba437286e30df202dc0608f2f05220acc1db8f49861a4b5237ccf2f25423b3477881e525a2022c0c782770dd21b9437186a10d3e1a5414f8291056609d4012802f25223aa404292cb257203a40728f831c160eec90683b71e920ce437c92e18a7e0582965c6e305664b440458275004a4b2c24d80daa5730a7c9554acf959e1dca37cc16f1d121be418981c325714b7e0e1814ca5b30adc19c52a1a5a24b7475492a1061a063c797824b1c1603941438f11053a021c04592cb04ee0ed41dd92bf25b2036c388849b0ee64aac95a81c31de20cac74452dd83564b0a96cc0e525af1e4416052a1a5a2063c797824b1c1603941438f11053a09dc37192a1076e0eec15b8f491de207ac16087910f2a1c4438c87730e5a089c1898e8925b2057c07f92d6a5b700ec03552d982d24b5e035803b1ccd4b561609245044d4b4e4318772a5a34b340c752cf90ca1d82966c6e90dca1b8c14a8299011e0acc13652cb831e1ba437286e3019203340768295053209b60f88274831f4a64788826d1e5e09ec71d80ed25323c44797826d04f638ec04582791d9a015c05581ab1d5206740c752c989563de47c792c7893a1dba0c7d2c907761a84374868d04da4a647888f2f04f638ec04582791d9a015c05581b3060e02bc14e8087031e486c7bc85671f1e48347c192c50a5a3e2c24e83c70842103c3eb87110e5201cc96352c583ae167290dc45b08f611d47b68f83093e0f0c20d87eb1f1e12dc2cf85a30b4a14b490d4a6790c61f5a3f5c49f038e031c39f87430e221c643fb87db0996160c207418f9e5e09ec71d81b31cce03ec14e808b04f23b3402b8087031e3de423d84751eda3e0c24f841b0fd63e3c0e3818b018e1d8443287408fd712dc22c859f0066074c111862114cd063e797827b1c7606cc73380fb08b6021c9628f83093a4b2c3f5871b0eca063c12c8aa183a22a82965c087078e1112962c45b241a12147c78f6d0956)) (q (ReplayFast.packedGroup 6 0x2ba9a2c17f047a4ca46f392cd26664cc62128f08a6531b8c04782b304e24cc4966417f88920194371817f011e0acc1388275259a0074511c0eb265105fe224823d0d2a1a743018b91031e0c7c15186e90dca39dc7688e8f095a288c079932702fe092c1488eb103ca08a43b987110f224d04710934381c209fc162534181160134055417f85461ba4372824b05223ac40f282290eee1c643a1933f02fe2c4c3258b1882ff05fc0c080c7057e2dca99fc6e31916192c6424b158dc635f4643818116294c9e0329327265305bc03f53278dd21b9c026804f0381288e0c78449047a1a5434e8603063e1b9433d8f070ce2334c2108f08889308f434a869d0c06063c18f82a30dca106422492cd2532288c7108ed101c212b498f8de7086e19ec783867126514c7e01c933b00de08a439480130e221f5c2084a239722112496692991cee106411e86950d3a180c0c7831f05464cfc5119327263e0244258845509c24d0413d8b8b97122e3c3258b8aa68338746e8871b095a4cea511c0e501c237449068a22a67f0b1c07480e11c69112620c823d0d2a1a743018b91063e063c22493311cee4ccc99f8b2d058d4cfe98f9233896248ca98fc2a3095a4c7c0728ddb1bf648a43168d7aa67b1c640c29334a63f4cf438d877b26761c7c6fd87df263d4cf63718e8d1dc618b41e38c851af610440c287238fc2031c3918748a6771dcc3bd87110e3e1ca43ef8b38a66708f4998808b0d2a1a743018b91031e0c7c1518ed11bce12b4072933301de4cec06c92331e060f1c20887d70fbe1c4438f87290ef601bc0028228a6772e447478e7700ca1b8c1db80db061a12cc1158f0d26731ddc0e393378e324cd63a180c6a6671b9433d932ea663022c37182b304e20edc1438321049d4cbe59682a30dc639dc7478f071bce12b43388d7d190e0614965c0c70e7e1d0c38887190e521f6c59cd2cb00dd1126045823d0d2a1a743018b91031e0c7c37280eb00fa112499384370cf62ce4994532d90b21f6a990cb910dc60edc18682c90f221c4439f8773018e08ac990532b850e09c2994c07d15752ce620c806505461b8c34f86950ce23c1c25682b3167209d429f802f02c14c9e20c8437058d4c963bd88230fbd0b1e04386950d3a180c15186e50cf64c74163871b0ee61ddc38887190f221d0c99186711d423dfc25681c7018d4c8e3718dbb190e096416242c7810e0a8c3718ee71d1a3bbc2518671038e36ec64380c704b20b1a98ec08705461b8c98e84a30ce236ec6be8c8704b20b143c887110e7e1dcc063871b26430614746531d9dce1c6c2569320889303ac0458419047a063c18f82a3017203a4224931d086e3b9c38d93218ef61c7c3ef8411082a0f1c2968f71096e168a98ed20d167301943718f071dce0acc1db80db061a12dc1158f710ef60f1c38f87df08211126074808b05461b8c5118b39089210dc7838ee7056608a4985c1e304e9288e0748a23167310dc7bf4a2381d20a8c224871b086e3b9a38dc1eb0451112607480b90ef61c7c3ef8419082210541e185311efa10cc7b3431f847a063c76a82ad095a0c7c38d80dd167201949858ef503d61124026931d1e4605bc03f841914463cac2f882290ef61c7c3ef841514ef14c47934a23855a29dc3ef871f0ef6288a53bc4ad14ee12dc78f85f1263f0f1c208531d809a01940b792c5886e01fa224ced526163bd40f58b911d26037405a82ad1bd6039c79183bb241a093c795805708921c543ba8a228893022c25687810fce4b149198f1f0c5a159c130844904ee4c6e22d80aea467022c9194b398e3602dc18f818f047a3b541568e7326163bd40f592dd1672089c749877901fa4bca97bc259190d3c561e38539082d1c6e18f808b047a3b540c792f726163bd498d80d9263a1c6c78a531d83d60ab45118b911d2612b415687770ef61c6438f87430fbe031c0e38f2b241a29dc791531b847a3b540c7831f26163bd40f5808b25ee12b415686e30d421a7434a83b706a20c3495f80ed0672089c06d8b910eee3a4c38c8743018e071c79584b70c063c7c2f8862d190a06146bd530b811612b476a82ad0dc61a8434a82b304e20a1c1db827506a20c3400e802503c603b419c824f044e05bc3bd807f0e3e106421a87df1e3a0f0c2f88410a5ef1b8c04280871d263bd494882b325cb00bc13a4f159ce612b415680c70e861c643bb8b3916d71b8c11392b503c63bd4159827496730c4c1dd8f148e374b7497b431f831e12b411e8ed5055a1b8c9668e252532020c77a831f0e362ce406383b701b22dac73992f703964b0c79592ad83ae167a5b5c1eb055a2e4474981c70be23cac114920d16d63c8a59cc1eb055a1d0c38c8777144717c4114471b863e4b3494c8ef51c4a08f476a818f01be37ac1dd871b04963c547128eb504fa17c459c83131ce605bc511471b8d3a1a54301431f847a063c9568f231daa4b3494c8ef503d60ab418682270ef21c6c3ac87770e321d0c3ba87150fce389404184ad0d421a5418f80c701be37ac972824d06714b965c88e9300ca4b3494c8ef51c4a020c34f8695241a03d479584af018e037c6f5816f258a0ed406d802925c14b1625784b11e3e18b41e3856708950c7e18f8b911d26071c9068f2aa55b3b5496692991dea07ac156830d044e1de438d87590eee1c643a18e250106) (q (ReplayFast.packedGroup 6 0xddc2244b75831e028411e825705662d1c737862d01b20c7c61f92c325ba075c9668e130b3e09ec7438b950b1e2dd261fc0b7031e028411e825705662d1c737862d25c212a4044831f05461b9473492eb241a19ec9238e7e968f08f405082570566036434a86a106724b8418f818f0dca48a40e181cb168e0c4c7a292f525d618b4906867b1d4219c461f4f45a586075c0e8859f1e1a18b45264b479d2e2d1c7a25229847a028412b82b30d2a063c254831f0d3e48a477c862d251a38a496e8e9725da48347a285671e82150c2998d48a5db063c11e80a104ae0acc77c862d25c212a4044831f05461b9433d8f3d01d2491e3389246a45308f4050825705661a54350833925c2063c254843b01120c7c151831326264bb46f3862d251a4ad46128dd10eee4b7438c8ddb0e8648a459680c6a5db095c15980d10d2a1a8419c929f257e12a421d86e90dca1a74125829104020fac97d923d25da18b49468b3b1c3309e470c523d809e48f297dc24b01120a8c30a8627086e4bdc3168eb11c423c1c13f930ea5db4c5475892ed1c990fae350869f0d3a4b7402692a3268202bc08881d1006a01fc1f583d4a5ef310c61f864d18714b860c784a90112028418f82a3047a1a8434a8e6d0c9e3b4431683bb06724a7c12b80d9165e2e245db824b1bc52ede07280c725564c6439f82771c3a1c44951872925b639225c4c1c303963a347778b47a55a4b0a597ced91da21ba437286a10d1a0a44756824f060a09e459782f3144a05d4724464f8566095e37186a10d2a0eec19c83b681430c7c11e818f0dce1b9437186a10d3e1a5434680650142095c04782b304e209d499483b7259a0074017820d01d60c8492780db0c9e05bc21b84350c4e0584291853f028612dc24785eb0be23ab476c8ee71dc23924338845d05e62eda2f5c5f11dc5095e0508b91031e0c7c151823d0dca39dc5a385eb17162e247718091095a2dcc12b86490ca2313c33d92330962114470e84551dc209ec022845b058a4c1c04d52b390ca1cda627c6e31b16325412c81852619095e11e831f16e6063c959825696e703a40708ee72466387212bc18f047a12b418f82a30dca095c16287910e22313c5ba8d83259a48cc33d42578dca1b8c13d8e1d246619ec6c18c8d04ae2dca959c6710c9a3b9c91992cd1c3a09ec5ca524783d6360c5b9cb730e223e1e3c882c89b0b0c3495a45eb9722028411e818f0bd62e2e2f88e8c8bd7063c5a3831f047a2e245c88e770cde18b42f5866f0c5a12a41518b8b189e1c443c882c2989f1cfc3bf826104c6079c0c28ead018e092c0728de2971719bc31684a905461b8c13c8ead0496378c07282c90f221c444228b730cb6095c3818c8d0c4a323a5c4c18f0be202825b9c73f0efe031c0c282648bdf1c0c64745eb9b0e360c31287031b090dde2f585ef03d618b415186e90dca09843bf87110f220b0c3268b951b0e4874148821b0ad20ddc1018db316d317545aac689256620a25a3c0a1031e08f4568c5f11da1288e07780570155193e9668065009a288a224c08703d61c6c1308775058f21943c0417fa5f61dda050cb91031e0c7c11e86e50dc61a7434a8603089205fc163808b014209dc13c82bf15a219ec31280ef24662d5431682591d7e313c02b824b015e37ec242841f1ebd0afe13c8277010e0a8c338933f057e09646df8d7b168e193c077923316d2031c0c2858f241a3a9a5b4c08b010e1d043a187150e321f9c3bb871b1dc63ab41e3844700ae4c6a5a3c0871dce3a8438d84ad267a1dda568c6e325ee36ea050c2c702fe021c11e86950d3a180c5c8818f063e0a8c37280a11d1a07ac38d87730eea1c4438a87910f0209843168e9d246619ec75080e90ce24c8a050c6e90dca05fc1288ad105220b1c0438449047a1a5434e8603031e0c7c1518b470cf62dcc5b480a10ce24cfc77381eb0e3612b41258775165a1c5495c8781030a098432ac64b1b0102860458b9105461b8c58a8dbb1afa321c6e180a1264e02a432a8b2d08aa03649904b69810e1b8c7b884ad1dc603a433892b91afa06146434b478dd21b940bf825115a20a441638087089208f434a869d0c062e440c7831f054603bc91984ad16d22dcc77181eb0e361dd438a878104c2097c5c48b15264e2d1a5c4c64b1b02092c0c28dfb01ca4ae25b9c62d0cde36ea5b4c6e90dca094414882a30cd618941258b470c5a2d566df87031b792d1e7718dfb0e3603949234ad1858e05fc0438449047a1a5434e860317220c7c0c786e50dc62dcc5a38b89171e2e2c31686550cf603bc9198ee31d3a06140c092b915a203949939228858f112418f818f16aa12b41634b5580ca1a7c34a80dd01d203940708e351ba248340b7807f00364b82163d2cd02fe021c11e86950d3a180c5c8818f063e0a8c16380cd019e4c7c0ef827b0b3e4cca163d2cd02fe112411e86950d3a180c5c8831f031e1b945aa867b058e2e2c13d8e151c6a19c42118b15264e37425aac3bb17220a8c34f86950d1a4834999827b16e62e3c5aa86e10a7e2e345b4858b0aaa3e1a999c0871c3a385471c93390e354c7e15186e316e62d1c5c48b8f0c964c820bfc23d031e0c7c151817f26523b446f384ad01ca4ccc7109331263d4d1639f88630e694cce9a2817f047a4ca46f3808b2666108c20f8f071dfe03bc242934780b2) (ReplayFast.packedGroup 6 0x3b7496b823f1d714b5e948830d0d1a023413b86e3005e09cc77d82791e313be696e8e2c98831c0c5f8468d8dc61a3251ec30d05b61b8c74c868da51a0eda16dc2770dd21b8c1d28a3d05b60c341d389ef13d61a347478273005e07dc74683bf06320da40af8e688d1b27bc13b86e317221a345cfc273005e4a42346ce6f06320c4476882431df10b6e1d286e9077e0d446208c4285b30b6c1d28a3d06fe0b6416b82d125ea4b5c5c8808d0dd21a3435086950dc60cdc5cf83070202066a97ac2770dca1b8c747808f04e609c400e803303e207dc06680d905360ad422c8e8b1d1a3a4c7548e9d04fe089c04484a91c2a1dec057882308b61d1c3f68447078a3a6c2428ea10cf603a433880c70752372251eca3d25ea09241d292f78dd20efa97ace8b25a309e47494a3d874a28f41d386e9077e0234371836b1b96065c0eb92a38e16369251ec3a50dd20efc5c88a3d06a231061b58703188128f6350869518861d361a8833685b70dec1be82db05ae0b443a692d12546376c07882771d2609ec70a93410dd21a3435083bb1f0e28f2968c2771d3237cc97a8e2d01d606ac9a0474da5a23a6496e8e2d01be4bb4035872b10ca1d349798e2d25eb09ec78c52f3811a1b8c9708e59023206740cb52e1811a1b8c97052ed811a1b8c01c803b1c5a3964970c10103620662968d2a325ae09dc749827b04f23854745805725a14b5e1a8835d173d4b4604586e90d1a1a840768f87147a02aa951c6e90d1a1a84371808d1872065c1dd8a3d860e074451e528d85760282923d2dd1c4948a65c886a10d2a1b8c05082bb07760edc19c92dd047e1122907c2d7074e0dea7c3c0ed25453dd615d8f45896a3ac633b86649d071d34432872a9c933a3c3168e9c91ab483c6ed458f893612e425a84bb0b1e4aac0748f7f1ee2159c750458f830a163c753420b8dc6028415d83b725320eec70980a105764afc3508695061a0ce45c88e770ee2082c06e80b901c203a446a8c2301a612e425a84bb165a3b9c71a8ea11efe3dc495a804d015e0f1c2b3877b08b6208c3f6844491ab3884783808b0ffb12d406d4771853a0a7c768420b972239dc160879510b21dc43bb87fd02de235495a8ed91d1a3a0c078824b1d5a079c30a807f247a00dc72482f304153a0e3348bfd09763a0a46aced1044e07941258eb08ffb0b043ca88590eee1cb473b87fd04564ad411385e71bce0014330806f0cee108c78347fd85821e5c41187fd1d1a378c46a866b0cca126c25d92ab1d07071c77748d59d063b9c07a8677096a235406d4e83893e108c98684d1038e16947778e298976167a709c0a105761b8c1db830d046e0cac33086690cd619dc25d823f048a2cb470982cb0f2a216438b87571cf60a747144e7b9e1a4c54735c1cb25a138a615d8669097612e40438bfd25d6072c9488e071d923ddc07b81e7007a38661e380149c272cb4737829d058639fc3ca8e6b1bb2108c42c803d0e5a01ba6ddc0eb268130e60809290984719a43078664976f01945db4bfd8cc219a4335849b26192ede190815e8caf4bcc3a28779018e195c116477f90c61dfa224c4491c3238825c4c08f05661b8c138827725712dce2f8822a965f031c56ec17f25691c7e42c87768e330534737471181ca03846e8444984fe09ec75843eb90b21cb21bbc62d1dc50c7e06392fd02a90afe29685390b463bba050c2bf047a0ddc771818f063e02842568e6d16e60a8c12b80d905662e24768928d010e387406392330e7e3b9c38886711f0d0afe15f80a1031e0c7c151823d0d421a7434a83bb257e0ce494f825701a2036415983eb08b2180c00f803107820f2c94884491cf639bc25685f10e361dec38f87df0822107474144499cee0a8c2248ef91d2e07ac25685f1038608a494687771c521c6491987431e7a2a8607480c6889339dc15186e30626112497a8e8f262e17c49898c23187a2ff46f3864b030230ec56e862703a201fa224c2a30dc64ad43b987110f2217c461e8bfd0c96096416143eb847a02841dd82570566034434a86a106724a7c95f82bf06ee063c18f82a30dd21b9434e8e7d1e72112418981eb044e1dcc3888791154203940708dfb1c62092c148820107d52a8615186e305820b2412c864b1805293643487b48e2b10947ba464f81ca038459692331ba10afe050823d057e2a8415f80a1047a063c34e86950c061c543278ed08e2b1a8434a83bb06721c541598ef90be20c4c61c47158dc60eda224c64f1e050afe1bb80a1031e0c7c151823d0d421a5404383bb06724a7c12b80d1057e39f47718f3903d60c4c95a87750e2a1e04130827704f209ec75f8e3100ae02ac0e88a4c857f08f405083bb04ae036406886950d420ce494f8251010e063c18f82a308b200c494882bf1cda2cbc5c4824b095a2edc6f142bf8d2a1a7430186a106721b9415f867b246648349758449095a17c49468c39062638a2224ce13095a4a3215fc2a31e8a17c46dd8449057e09ec7094f458d2a1a8419c92f705460c4c74b84ad0be2070c9468dbb08920afc714437787760dda61fc1eb04c22dd63bf871125ad2d1e12482909543193c7374377a5c2063c25480a1063e08f4350869506724a7c12b80d101b20acc5a38e6f0c5a2dd49468e1325ba39a41bb827704f239ac02b80ab03ae167c743856715410dde31680890546)))) (q (q (ReplayFast.packedGroup 6 0xaec9c9935aa7531b9404281850ace12ac9d380910972115437384590796126403293a2a74f1b8c7a78f710576039c1db830d06563b8c597c2a5165d4e8603293a1096a4e547818efb0122115415d8665274b13a406d53a180ca1b9c37293a1012212e422a939b08b23bec1e582bb09324e8e07680daa74302143718f031e9e3dc404782b32573384c13880e71dc609dc95c8f1ea73f036c9cec0ef05314e6e3719399811e0ad413a8033097211629cbc3750ace06040c2808509564e4425f80f5096a4e5478193850122115406f803901b6116c04c829b261d4e462558567010a1b9c372938f012212e422a845908b600cc1e083cb09324e44076939301b60ad4783538f8dc63c0c7b8808f1c260ad4073938ea72b12d4758c2b51d614e4e04287eb81ce108c3f553918dc60a6c15082751de94e3e13a84231dc607c41558ebf13d7031c01e89eaa71b3e3c29c8e88a7171a7c34a85491df639bc7868f110a721c046a753899c7248cc7bf53638dc64d8a9c3ce3b24663e0a9adcf5b1ea638b42b3935aa70b3c347108f070ace48cc78153838e92031a9b2c3750dc64d929c0ce870ace39f29bfd3291df60aa47ae4c3f9cee1b8c9bf8c79032203f461f537fa62e0dd47378f0d0e0214e42cb537d88b611529bdc42300d94de622d84caa6ef00dc03753758a7239f2724c1971c923aa29b9ce311c76159c9b8c62d08954ca61539328a6df031c9b6c73f10c61ca49b5c03f083e01ba9b4c4591e054d9e1f587faa6cb18b437e8c9088870a9c1ba8011002606442218264a6c714e43808c6ea6c309e4160535f8a720c7a964c4ad25914d7639f80c6a6b748cc7a75359800a01ba9abd33305423bea9aace771d1e4d4e0f592baa5534aa41645351a6a20ab41578edca6a33bc41558f5ca69f3bec78187010ace36029a6c5f10e354aee95d822890cf08ac92282c8909f219c4278688a697095c7ad5247a48e1dea9a4c3eb0f294d1629685a50b394cf601e806aa673179c3345333854e0a7478c5329855e3c4279ccf4f06223ce2993c5fb0cd14c8e98888230ef6089c007800516c94c46398875b262105fe0bf822aa6431c041d7531f908e1f1a98dcf19063239ca3b1d2ff0ec51e163a3825f10461e12136c6e31d6a3bd4047826ca62f3aa41ba8f108fa721643e947e18f961f8298ac70315d54c3e9a280c6a6173bd41ba8f18a60f023c70952fb8e0636da97ac0df012e01b4979c3eb0e714b8607e814ca5af1c2c66552d18b06365a953c08704bd384e3718e128f6f219c3db52a18ffe1f2c39e524790461cea73cc70317e5384e0fb82b104e91c76411871c987f3a1c3808e8897ff4a8c6e54b7588462d1e06389eba54e01b248ac177077d205e433881692271d1c06348039d322e4473c474d9cd230e471f45ef90ce200a2c7c2d105ed094e168837a832f094c2f781970b1d0b6e1268df2832f244c16d8f190dc6066c0cb92dd005e04040ce8e2d1cb2020c0708041012e1cdc432879305820a6c14e82751df50b6e5c886e90dca1d3416d83bf25ba092414c474d8d421a543a6458f84a617bc74c8bff05b63a4c15086e90dca0efc2c78e8f1cee27ac1488e8d048e07ac6ed826101ca2dd22c7c6e90bde3a645ff83bf06d2163c7498253056a3aa45a38ac505420e9c1d48701122a3a9c9878c25a41a3a825ffc58f0bde1a8434a823306a20cd25a3cea91d261b94371921d0e023a9c9068ea10cf62cee3388c8c8b1f17bc1298b3b0b1e3a3259dc9130dd24a844f58a2586a20efa4f5ce990dd21b9416d8291125308ec1df42db8dc60b6c5a4458f84a6244c2f786e9077e0d441b4858e92271ba4372808f01160a54468458f9d2617bc74c82a104a624a44f58913188624546128a250ee6218c3c882c101ba03a406d8ea10b1e483475487011d4d27ae49485ef1d32094c37486e50dc60e9c18c8b9513d62cea494c5ef1d32094c37486e50dc62d244948bff06322cee734815f005e09d45a34a258dc64ad4113930b1d1d17be12985ef1d262894746829f04164b3404580a1251a1b8c1dd92bf01da0edc06d830d097212d474e8ea1011203a461f82c11d1e1e5413a885903c61ddc1134a2584164b34045928d2542384a2f7d28d0dd21b94371808d2522065c017827525ba074414a8a2485b72e541d38b3a84a7094c16d92f70dc648741b585ee9e671b9470ac4e50cf529e613287830f02216443287770f26296638d8a3d8bce0b24335865e8d1b19ac33042db84ee4a643468e8f1d2609e413d8e8b1c2a015c371892b01da0b6c055468d8dc624ac0cb82db83a22962129c2770d421a5416d9299147a094c5c8868d24520ce49238ef504fa08fc75a42d98e123722129c27705b64a6474792d104ee0b6c94c8e8f04a628f494682d90dc63a2c79983b706563a3495a877b10461fb413b92991cee3a3c95f928d01423a4c13d8e150116015c07680af01b6116c24d84b914f23a72799d28d0d421a5437183b71df308fc19c4a3d87760b6a3dac2d105e90b6e16d8f1905b63a6413b8b9f1df609ec77c42d985b60b643da88690f360b5c51e92d7061a1a3413b8b9f1df62e4473c83131e6609f477c4b9f811a1b8c5cf4f339e66023413b86e31d720bd41238df31e324b84716827b1df607c413952e181ca4bb45c88e7925c2396407c92db1d064bca96bc30d0d1a) (q (ReplayFast.packedGroup 6 0x71c0428187275e031a0c3c0210ace3de453c8f0305521b8c3a188590eee061c7a783b7061a4ad411e8ee2830f1d1442387c7030d29e601085671ef212ac0e3808514f24ebe0728f1ea75b4a347a753ab8ce20b229d4c671192929e6371808f1c2609d477181e3055a17ac95d41879ef20dd40e382a903071c041d64021810a00840c38183012212e422a939b08b2116c78683c107963da401f841f14f23dfc9198e3901be4e4414d82b91e563bbc13d81eb04be01bc3c1c3eb0f054e4604884b908b2009c9c8866494f30214073849f14f20a6c15d8f5b038a2d1a53cc49f01ce1994334866b0bce133490b8b2e8307061c01080851eee060c25a93a905360ae415d82b51e563bbc7ad8f0d01ca07ac0e293ab088229e29d5c4b527424aea9d4cf450307061c7bb80851efe039c24e818301b20a6c15c82bb056a3cac7778f5b1e1a07ac0e287968307060c61153a78592491495a5397893a0f1c597c4230821060e0c38f771efe127407386e301a6033c1e38423272e3d6c1db830d03063c3459780c125d20cac7778f2b268f4ad43b9933b1d93218c2f3879110ce1982597c423030e3ddc1e3849d01ce00840428ec90822179c330866b165e1274063873f0e82218c43287f70f024d1a764cf77093a039c04287db10b21d0c0638b2f853a3caa0c1c6e3076e0c347bf80e7010a384c13a8eef03c607c4764803d00de1ca4431870f002a060c5975397830e108c1e380cf01a612740738021010a071412d8f0d054e031c39f87410e86218c43288590fee1e043ed84110bce19843359347899a116c21e845d08be098c7b48e390f8b09dc9a3425b8dc6384c13a8eef03e20aac4f58ec8830f02140e38567030e034406c829b05720aec15a825b0f8a3bec7a78f1908aa11bc22c80e507824e5a9d0c5e7273b19dc32f47c584b612fc0c382b505720a6c06c80d10ace071c01080850f8a1154919846f08b20f0495c936f272f19dc32f85e7270312ac99b9368a6df039406f8e24a6d31f6c3bb8411083e1c6c77052b9838e02149c28eff01be00e425593688f8b0ad415c829b01b23c0c78f8ee301ca19dc0f5865f0bce08a495d87770b1a21643e283ac84b7061c15d829b01b203442b3825b1e9e3d4c22a845908b60f049c9425b830e0ae414d80d901a2159c0e3808504b64ae422a845908b60f041e593931e463d8c07284ab26dd4da620f8b46a6b31fdc266534b883e4b2a95ccf711e3e3b8c07384a103d61e5e06392bb0e7e179c431865f0f22219a12dc18701aa096a0c3c567038e02140c384b50cca19ac3f58e191e063c7c072829d05921e5c41187470956031a0c3cc23030e4ae42b381c7010a1b8c24d84b91e9e4e847b883b72702039c18680fd0a720c7c14e8f1ea573159c0e38085257219a49a5809108aa4e6c22c845b1e0e0f049c98ef50bf61dc29a5cf4f1ee23c0c07384a1011e384c7718b891e3d4ae604286e301a6126c25c8f7125723c0a0c3cf45030d38660488459004e4e423f5c6e3011e09d40129368830f4e5c0c382a71c32159c0e38021010a4e047b880fd01ce1284063873f0e821d0c431886510b21ca43fb87610f021f6c0c4934b1ee2039c06980cf08464d643f5825e830f159c0e38085030e096c04884b9004e116270cc56700421ba437286e300ca386425a866526d24e447818f1f01ea036c0458e31052a09ec45d539181224e9422a53698dd21b94371808f04e209d406d81f127393866032802104b60a9c9cb8567038e02147b880e70942031c39f874310c621643fb87db1c324d2e33286690cd6179c988c4a101ce108c26885830829386604285671ee2039c0e384a1018e1d0443287810ec21cfc43187f70e52034c067842326b2097c3f5818918b7000c03647eb833a1b9c37282770fd602ac0588059091d1fae7b884a10dce1b9437184951c62025462d85850995096e0e39390830f3dc4250938e804306140c3825b0fd6008406a82bb1c323d6a010ce87010a1b8c0108f5b076e0c349a593071e563c34072829d26224c4c411849b0f2e1994433c66b0591008637183751c323c34012802104e91fae0c08185010a219c3f584bf26d20a6c15d82b526b63bec2558f1901be00e413d930f012d4e7e01380daa6d33d143f5c867010a1b9c3729369012212e422a845908b60f041e5849901264e7c14d82bb0fd64d6a9cfd369272f12e4611536990ce159c12d8185010a1b8c9c08f4f1ee20aec1db84a1061a095c9838f1f1e060a7498948678ace1b8c1ba9397004a008401380d501ae09d49b4425b830e0614371806504b638647ad82bb076e0c341958eef273e12d433286690cd6179c4338f2aa73f0aec37183b7061a1b9c3728f7f01ce2cbc9d38f76965f3dfc042849d273e2cbc786539f9efe12740428b891e55386604286e90dca1b8c1ba8f0d011e384c15a8271273609d47778f7703c607c41558ec9007a38647bf84b5273d3866073849d018e1d0443287131c31219e072829f10cd4e9e04884b908aa116406d83cb01da12629d0cf7109424e9a12dc065272e159c0c38181030a021425593a1275212fc25a8f7526b63d3c06f80390122115422c845b0782026439c873710b2219438b8741002a096c06353a9830a159c032939709564e8404286e70dca4e9c04884b908aa116422d83c10796126404993a90536) (ReplayFast.packedGroup 6 0x3baa9adc3c7011e031c3a188590fb61b8c2f884170a5a168c06c827503c64aea9a5c2af010a0714063874310b21f6c7818ed1078e17c420b93970a5a3c1c99bc4b30b454b1e01083731ef24b1c788808f1c260e949a881c5010a031c39f874310c6216439487db25954cae296831ea5970f1c9659311884a3e2a965c08f0dc6103c037852d007200f42d18e3b1d9a0364995437389760dcc95cc2b9264d0dce7ae8f6906e5486e18c93229ed3129424f8f03272a3dc27aec2a105563b521b9c1c5010a031c3a188590fb612ec2d1852d030e0f1c20b840f0bce109433482b51e11061e7819395271d060e18c831e804300840c1818706e631bc0508f5a9c3317c495d4c6f9c3202140e2837518dd386606f80e7271131be7c782a918de12b404880c70e7e218c39a8f2b259629e47bf92330962313c71c4a798dca1b8c25f86710cf632543288c8c86e700840c18f8f030e12b404880851e1a384c77782ad0be229e41b98f5b038a386253cc18314f138669658c6f883e108c7b484511efd061e0c1818714f30394795418783063ddc0c38f5b004202821b9c6e3011e384c15992991dde09d41db8277055a078c18682270ee6218c3c882c11e55061e0c180211f1e12a404281c51e5619bc15792a9018d060e010818706e629e40c18c6f01be039c11e935a98df0dcc010818714f2060c0c782a9012212ac0e38085018e1cfc3a1874710c6216441187350fee1f6c424823d1e32133c7a98c6f26b5313e13d8c4e899f133c338865b0f8f02442118c8b0c921f1a645c423012238623e3c4d1099a160c22d840f0782115a0c1c1c7010a0dd49b682a70956031c3a288470f8e060c6454e19965e10541e0858326f2115a645c4ab054e031c3a288470f8e1d0c42c87db0e7e218c3fb87351e5e322c26783ac991702449c38f8318df09ec2588c4fa6fa4ee253cc18726da00840c3837314f2313c0c7809101b211641e583c1053612ac0e38085018e1cfc4318729270217c49b58ee0989f09441d282bc94f3061c9b68373004231bc0c782a9030e024425581c7010a031c39f874310c621643fb87771c32313c64584b108b2009c53c4c4f895602140e3818f0552031c3a188590fb61cfc43187f7189e17c43369310989f1b9425f867b031e0aa40428ed50ce2313c6e44e198eee1f6c15480910b0a133c64584510962386422a8459004e0f0406d936909ce19443268da099170aa43718ee71ea607ac2f883b7061a08b2637c021030e0dcc0e3808506ea31bc38086e319221a5434e86031916192464a86e50cf638662588e1898df31bc06f80e7270d31be77881eb054e024425580c70e7e1d0443188650e521e0412f8f2f0cba09ec1e58e3b08f6115a58ad39f08b1133e21180910b16161420784cb0782116c22b437380420dcc26785e9a60e08f477d44cf80420dcc0c78187012212ac0e380850bd2133c06c829b0566116476e8f19079617c4072934b1e99133e2f4802106e6063c0c393b7099e2c4e15182ad1da9133e04886e304ea00cc22b845b08b212c413882770d2a1a7430184ab038e021437280c70e7e218c39a87f727724ec423d80a90cf6486c2c28b13162a133c2f88ee69627192c326933f03022c4a0c7c18f1eb917a61b98187004212ac0e380851e223b4477d82ad18de4edc99b85e898df00847888ed1055a061c04880d908aa116422d83c107964e4c95c45e98eee0ab437183b7061a2dca1b9c187012212ac0e3808506e6036414d8459079617a49838eff1dea00fc20f80e5168d17a60c3809106e6036422c803305361b8c2f4827318de4db607280e726de48cc7914c6f84ee008434a81870d3a180c04884590796115425581c7010a1b8c34f80c70e7e218c394865d0e02486c919936d1922322c3248c9509ca31fc2c1853f18dd4db604280c70e7e218c39a809108aa116c0c0809d1c3a38942f893aea4371b9c37286e3093219ec05493b5030232446458649192919769b58f6c8bd3061c048837301b211641e0845508b60a6c0108f1127264eb406f938486e7061c01084ab038e02149db921b260e4ca4063837308a24db477f43738aca159c9838f071e221c0437286e306e619ec9d48ef486e74c1c78384ab010a071c99480c70e8e208c4248f110e021b941b9865d0bd217b43448853109620fc33d8ef50ce218d46e4465d8cda19729dbc0910dc6037407280df01ce4e1413a802501b612c4791521b80420e949a88695030e1a7430180910956071c04286e50dc6031c39f88630e6a486c38093ad04e209d4019845908ae12c49db81811922322c324867b19294ee601c809aa76f116c13b80c70e7e218c39a86950d3a180c372809d276202a433d93b596462c7c3248b18a76338d470e84230be24b2a9d6c701004212ac04281c7074a4d4406387471046212439f88630e6a1a540c3869d0c0602443718ed10be2322c32e81810cda3c1c9c284b100724df404c521b812202143718f1104e209d413b803303e2115c766845b243600f404d8e3a830f159c0c393ad0ace4ec47818187053600847bc84ab038e02141ba87011e3e03940638745108e1f1c1d653b38a5a05929d8c021095602140e381870536159c78f80e501a2384c7bc82b31e9e1c042f593af818e1d1c41188490cde197253cc0f501b5061e01085671ef229e478182a90956))) (q (ReplayFast.packedGroup 6 0x12ec06c80d30846008404286e30f8a3bbc7ad82ab04b63df478685e706ea19843138c4a8f8b12e406c80d30846021437187c5273e09d40f88f4d1dba3c6475c829f13d53d3621180851eba031c39f937910c6179c3fb86610cd616ac26847c58972033c06c80d30846021499980c70e7e4de443185e70fee198433584d1099a4e1422d8f4f1e32117c22e930d1c5a1f147a6539f8972021477a8efb0edf0a84063876f1e1314c478453938dc60dd43808c78a72312ec25a8f7ea71f15142d14c6f804202147c78f0d18de3ddc9b8c3c726e14e262078011078e055473e4c718dc631e4638858718cd4e1e0e281c71eb54e1601086e30ede0dd42c38c78a6f31d0c42c87db0e8221943b09397165e05b47a7417f82fe031a9b2c2a525694d6e2278f5a9dd73bac2cb534b86ea1bfc63c531d90ca1f9a90bc09108a9316e62d81909efb031c39f88630e5201bc00292ba8b2f1c042cb4eeb8a623baa3b7c7410e86219442c87610fb6103c0b6c1c50042021400883c703220dd40c3402180421dbc0b645e99eea063a0c2c0c725fa053a0b6c18502da00842f480a1089d1d2614d86650cee3b9c14f8f228bd306142f487489ec7031c39f874310c6216439487db14f33df4207474982da008461182bb089f48347a94185804217a42cf85a50b4614b40b68085093e108c22793071ec6063c11e8efb1e320aa433884d10ff61ffc42c87cb0fb61d2420a80c7030a29e27b1c2b92639113e211849f004217a42cf85a50b4614b40b68085268a063c5898f63030a031c52c844e9ec71a5434e86031ec6485a9a2c423093e4c7414d82bb056a3bec76e81eb267e103c1e083c726223d3a99fc7d70fbe218c41187f70ef61344114866b0bce197a997c32b076d4c7624f86650cd219ac7b3c5e71ecd4bc625685a30a5a4bc41e083c7262217ac38a8414a623024422c52bfa57e036a978c4ad0b4614b42078417084a17c47755217895a4cfc7b3c415242e1342227c4ad0e7e1d0c43188590fee1f6c265840f082a116c1e0844f0bd517a60b68021097612cc2f480a11ea517a60b680210976063c25b84b30936021437286e3084617a4154867b1ece08f47a78f190c5a19c46468dc9030a031c39f88630fee3db638384d09ecf008425d84b30dca19ec0b6818f0bd20aa421184b7093602140be869d0d2a1b8c3018f670c5a29640638185190e32443268c8c9ecf3c7c2f5931c94b31d0c42c87db0e7e218c3fb8423078e4e5c20785f10a5a3b542ce867114b117a601084bb02da17a401084bb09661b9433d842302da063c25b849b01b2034c0be869d0d2a1b8c3018ee104e209dc79e8185190e3d8e2f88a791da9321e371933f190d3cf6589808526b64bc478f4ee180d23bd476885f1265d1fe601c83c708be026439c873710b221943ed87f91ed905b6010816d0edf039c0728263a41a3c8a0b6cf670042098c25b8ee1095a127c3b792b9012212dc22c83cb078200c4013920d054e02147738f6303d600fc20f806f0e52218c3878773002a4ad407d80fd061a0c3c7308e7f02be05b479e476f8ede00827b3c02104c612dc2d1852d012211641e583c11dc20a9c0e28085018e1d0c42c87db1ecd3e2e21484ca9ecf103c7afc425083e3d9a131c02104c61294132c49f26f1098e77082a7010a0714063874310b21f6c3a088650f021cfc43187f706ea0084371826326ca3e2c2d1859f0a5a169438a840f082a004c1e182651ebe1bf43248c5509a210c47b84f8b9dc2098c9b2864706ea008437286e309663dc478f867b0ce21bf464a4f7d800e01ba52cc5a509a10af62f5935284c7008415e82631ef2110e25d92b884c73b841538085038a031c3a188590fb61d0443287810ec20084221826301b20ae498885a2857b3b841538085038a031c3a188590eee1cfc431879100420af47bc8ee31e3e12ec52c42bd9dc20a9c04281c5018e1d0c42c87db0e8221943c087610e7e218c3fb837504a20e940108443268a4b1c7c585a3057a14b42078417084a179c32f86771ef9098e77082a7010a0714063874310b21f6c3a088650f021d8439f88630fee1ca41ba80210dc6110c7c584231eda103c22d843d08be14b49bb892b04c6168c13b80cf097602bc71d53118a5a4c44207534588463db4207843d0a5a09942d181eb09763bc27c5d2c70b4614b42078417084a179c3348f8aa58f12cc25d8f829edb108c207934509953b860e28021010a1b8c9638091096e115422c845b00660f2c7709331273609cc13b84ad093e3db49c3865d007e4bcc04d5331893e48347834ee1896e168c296809108b20f2c1e083a52662384c9cd9351018e1cfc3a1886310b21ca43ed865d081e105c20f85f11dc14cc625b859f0b4a024422c83cb0782115422d8eff2662107c3eb87db10c621643fb87430996031c783829b27224ca2963c021258e4d2c25184a926f348347b8534ba58e0abc0e28021010a031c39f874310c621643fb87db26964c1c7819307078e4cc42598f071dea19c421184d1268a103a998c5a30a5a4cc4207534ba58e00849bc934aa70309cc13b82c0a6f30abc04281c5018e1d0c42c87770e7e218c394935b1dc617ac9b4c229000a01aa9adc085018e1d0c42c87db078e4d6c9b680d90b4614b49b4840ea6db023c39f88630e521b8c13a81f11d5a00f40379369884a) (q (ReplayFast.packedGroup 6 0x2aa32ac69502da1a74301935104b609b41b98021010a1b8c32a8edd1df6063c04785f11af64aec6c081e30c9609cc13b930c8cab008412d816d04da02149a880c70e8a211c410874310b21f6c32a8ef11da21f149788eeb1ddd1f1606c936c8cab008412d816d0e921a5434e860304da02149a880c70e8621643bb873f10c61e441b987c514461fac06688670d2a1a7430180210caa008412d8749010a031c3a088650fce1cfc43187290cba11447bc83c708622c4a511c6e31e222dcc2f88c73074e36023e2c02104b605b43a486950d3a180c136808526a2031c3a088650fce0dcc37180d301b212cc2588add1e2231bc2f8934e8e931a5434e86030dca3b9c33d8f830cab17c432a8d7c82db096c0b6826d838a113c9c3416d82da09b499983730042021437180c70e8221943b087810e923b741ba892303220634007819d04be09dc13d82791c3a288c75647498e8621643bb84b527421c6a136d33306e6096c3748f53038a1f1413c8ec3030f09241df416d86e6096c010808514b212d49ca87491df60714063826d0e82106420f88651dfe1d843f3867708a205b43328187019a2c4e222845b09e929661b9825b0dc63b9c7838f530556023c15a8271038a29621b9c37301420dcc1d2825b1e46191c2f443739e3207140428b131e5e0abc063874310b21f6c12d802118ce4c1c1b94c679e5e3c8c62d84b325e12c4e78c81c504b63c8c9ca83739dea0dcc2128f2684b7127c12d4add84e2296613b87c5810a4aaa37cc6710e02362a12ec84f106d096e25f80210d3a1a54372825d0cf6096c11e86f90c06319c52c8ed50be2195632a8d7a84b712fc372825d0cf6096c211802116264c1c3e28add038a4e1c0c785a30b3e19c4633852d0b4a3d9a56ec25d16264c1c9bf8021097e1b9433d87c504b6108c04280c70e7e1d0443188650fee1f9c56e818f1df619c49b889a9099a4df47a74add84ba2c4c983937f010a031c3a088650ec21cfc43187f70e52008425f86e50cf61f1412d842318ee0dd456e4c779e2219c46c584d10e0216942cf8f0c962712fc372825d0cf60084042869d0d2a4d443018b13018e07140c78c671e312c4e2118b1298cf19c452c4c5b8d2a1a743018f191daa3cbc7958c4b8e0217c46c0425d84b6108c010825d05761994334860d0c1633043818cbe84bb096c95c825d038a4e1c2d1859f0a5a16949a2425d8846021412e933316d7031c589c73f10c628f6394807286e7021499980c70e8221943b0873f10c61ca412880212616316a12ec25d06e63d7414f8edc86e7097412d8423010a031c136939b056a4ce49bc426d810a031c39f88630f223b4451e8f7c84bb3c6477a939b056a0dcc7a68f2a84b712fc01086e504b64c1c12e823d0cf61f1413681c5270e063c77d84b70ce23d3c3168d8284db008412d930704ba08f425f86e50cf61f149bf8423010a031c39f87410e86218c43288590e521fdc3b087db04da2b741ba818f0ce23db46c54add8042021462d47c58dc64c2c7978c7518f2112e3258c7684db12fc372867b1df63bd478886711b16360c38086511e1a4e5c25b8f0284bb096c06c86e3097609749c3932f25d1097625c84bb04b64c1c06c842300421a54371869f04da0edc186832b0a921f14225829d13d6352412e8c668897108c04280c70e8621643ed8757271227ac22593131d0d112e225937493d73cac29c8e728f8b3c347818e6f078e39ec29c875d0edf1f84207426d897212ec06780d901a6108c010808504da4ccc063873f0e824de443188650bce1ca43fb87610cc24ddc33584d1099a116c3b78f771eb6117c1ba8e39031a0674056476f8846169c9c28f5684db12e425d825b260e108c0428efb1e1a1dbc77a425b884612fc010869d0d2a1b9412d867b0c061f1413681c5031e296433889eb1e3129666c58d830ca235f24f5ced513d617c499d426d84b6028412d87c504da094404280c70d2a1a7430184bf0dca19ec2118b1315ba3bbc76e8ef1096e0dd452c85eb190d2c4e12887c500422b7476e93931de12b7604280c70e8221943b0873f10c61ca4010817d1efa01bc2f88003031e4c5c0c84a779e324e4c79747c5a6a22c4c37c426d8dca1ba406c80d30dc605f425f842304b61f14138827503e20a6413b8033010a031c39f874310c6216439487f70fb609b453b84bd1e7a4b2c7bc4a778846115c22d847b099a19c432e47c58d2a1a7430186e50cf63b84788426d9daa09b479781e51c31096e06c84230dc612ec12d80c1038e4e1c7778f2b076e0c3439693471e191cb606c80d30dc609d413881e304ee4b5212dc4bb01b20214371825b076e0c343968eef1e560a7c0638add16d51cb639682510f8a1dc41528ed48f8b1cb406c86e304b60edc18684b9010a031c3a188590eee27ac22592b51dc5112e04280c70e8621643ed874110ca1f9c39f88630fee108c01083c7272e112c20785e70a5a19845fe866b04b213442d28c708e5b1b8c06c825b0972034c21180850f8a09d413881f104ee2dac53b829f1dc63ab401e806f0e521cb443188590fae1e549cb82cb0d1b179c3464a7781b23c7c13683c7007a01bc39488630fae29dc2074b6b81b2034c37184230f8a09c413b80c70e8621643bb92ab13d7036437183b7061a034c5b58ed48f8b3bd4768829f018e3df4764873e84b7) (ReplayFast.packedGroup 6 0x39b415f814e8e331b8c046819b020203dc5c881eb002a00ec71f83192569098e371808d0336040496d8e4c830705b40108e9d25720f1c25280211d260a840728e8d18460ad474781eb03063a8c2cf85a50b4614b40108425081e4cfc612418380423a3461182b51d1e07ac252808905420394191879682db1b8c06c80d302da066c0178b9101ae060c2fd82628b274ccc9ab8ef484c71a8434a823904860cda12dc25b1c9a3c1c01d937a83071b8c06c80d302da066c0178275020203dc5c8802109760c8c25a825b09363d7438c8087018e1cfc431872904c6060c96d8e5c84c7096c96d8e6083070f1c24d8f5d004212ec19184b504b61b8c06c80d302da066c0178275172203dc0808719010e031c3a188590fb61a5434f85492586065c21181830b26098c20785e708be27ac5fe825925ba075c6388e3882db008425d8323096a096c24d80d91d263a747508ea7054202240b68423018e179c39f866110c619ac3fb84d10b4e3a8a52cd2dd1c411d6601083230dc602340cd80f717223c447c78a59010e12ac3ac88470e8a031c06f8b12989f00847244c3f810e0c7a56ec0d901a600840cb86e309664b1c25b8ea11ee2066c316802f04ea3c1a568c6950d3a180c7868ad115b92dce24d8021032e1c6404380c70e8621643ab8a590c5a3b8c32b8e7c94b33a2432b8ef08e33126c06c80d30f8a3b4473780890632031c97e87188307108c073849b01b2034c0b687c51cba021c01d8b46813b1b8c06c80d3033600bc13a80f7172200840cb86a10d2a0cf404e84b703061f1e0e48e891cfa0dde3168e6e83074ca4073849b0042065c0c18ad1010e031c3a188590eae0ddc2f88e890caf0c640a641838d2a1a7430180e709360364069816d1ef23b8c3e28e7d03d6021c32b409d97221a8434a833d0d3a180c37180d901a6066c0178275265203dc01892c3033a108c07384bf093600840cb869f064612f42a4845708b61f1c0c1938b010e031c39f88630e6a1fdc26684cb0b4a31c412c809d14b21924589d2dd1c7529666c085871a8d1f1e01083230d2a1a7430193291f1e3c347778e87010e17c40f586578632195c61e4183a652108c0738021032e29645688087018e1cfc3a1886310b21fdc3ed84cb0f8e160c74481831de12b465688f1094b31a5434e86032652039c56e808714b12b767888ed11cde1c0418c8c3c94ef00847548e8d0be21a5434e8603055e039c25f849b064612f4753870113c22966063873f0e86218c42c87f70fb6322a52bc539029d164e01084bb064612e424d80d30dc6164c74e8f771dc62e440cd8e7d01ee0c649af4a23881e1f9e53387288e4700843718e991df6023439147c580421b8c74e8f030e474b940cd45938042065c21e8262864707240e68e8717223a9a131c089084605b406385e70e7e1984431866b26b105b60448723272d00860b680dd01ca039c010936f1e46022c050818d857612d41dd92be804305b407380e500420634191826314ee3caa191c02102da0394073818d26de098c77a808b1c26316a0c6c16d01ce039401086e90dc60c8c25a818d1e320dd42c94749a59e1f62191c16d04b7039c0728f2282db096c050816d04b6126c15d8c2284b705b412d832309564d6a191c6e300420c8c1ba86e90b270efc1b48a5686e709ec5a2432382da0c8c2558373095a4aba225c35706690dce0b6825b095a3e0a191c16d04da12ac9988f0c84db4e6c7b4418d9e463ac477a416d82da02840b682bb04b61b8c1db8373031a0a741368f75061a0214773832b257239fc9c880fd03864d7a136c373031a0a740b686e305760edc186825b010a4ad43bd87731046218c3a38791018e0b240e3866b272219920c6c16d05760dcc12d8f750dc60edc1868f07011e384c94c82751dce09dc0f1829f25a905b6191874904b609b4042837302da4c1c9ab80c70e8221943f3873f10c61cd4010818d1ea6063c9b88f4f012248cc2588c4f1c590636191874904b609b4042837302da4c1c9ab80c70e8621643ed874110ca1f9c3c0876100421b8c1ba8c7518f2248c0c8818d0022003c07d819d04be09dc13d82790896164c3e293930ca231bc20b852d0b451f167338e3b1d9a016c3e245938dc600841ba892318f2021406784b3096231bc9b987010156399c02d8ecc88971b8c63c8c750dca19ec2258f8286474bdc2c9816d260e096c7838efb0e923c44136808506e64d5c0638745108e20843a088650fce1d84033802102fa0c8c9068c3f18de05c49d9859686474c1c042830d06464e2c73785a301fa4caa2c9c16d260e096c7838efb0e923c44136808506e64d5c0638745108e20843a088650fce1cfc4318791004212cc63787010b261c34164474984b609b4042837302da4c1c9ab80c70e8221943c087610572288c52c87491ea5296615c825b004202143718375124606440c6800f01f6067412f827704f609e47a28e611c6a3b0c95c805b019e02aa511c2b9260e3c1c3a4c4b5264d0dde1bb8ef08cbb000c0354655811e031c39f88630f221b8c95d81e3270105b612d826d010a05b49a880c70e8621643bb874110ca1e043b0873f10c61ca41b980210e92195432e83751dba4d340c7465d8d2a1a743018021010a1b8c63a8c79124606440c68c73001e03ec0ce865104be399c32e827704f6017471d87c581de))))) (q (q (q (ReplayFast.packedGroup 6 0x846f18e0b11aa312c703418d8a7233b20c1d30f013505b634a869f271d02762b380210dc64d2c6f9406f84be003c0f581911dc6159c777402182da008404e806e82db01bc010930703064b749668377004201bc11e8183011a0adc03392c30dc60edc0ea80db09760cac0b68e7303963caa0c1c06f00421b8c15b83b706564c1c0b692eb0886313a010c06f0dc6060c04880211722066c018845901b2095a010c183012205b405b80c100de00843718e8d1d26063474782b3076e09d418680330e5a11620c6c0211d263a340c1806f014205b405b80c100de1b8c15d84b9076e1994186866b274d060e0c1818f00dd060e0b680b7018201bc01086e31d1a3a4c0c1808f25320acc13a8277076e078c7a4418380423a740b680b7018201bc3718c4f1d1e0aec1db830d274e4adc335877b0cca198441184b50bce1f7c9cb8ea082db01bc0b68183013b027411e418382da0244371818d033600c422c80d9030506360b6806f00423a34749829f04b602820b6c2bd00de05b498382bf064602349618c39033a08f496e81d5259a063412a8377a452082a12ac0bd0042065c7288ef51c4a3c8c01d825508464bd2191c0211d1e0a7474942bf80de05b437182b700ce0afc04692c3033603dc0ea80db09360c8c063808701121f12191c06f0dc60adc1db830d0e7e1d0c43188590e521d5c0a6806f0dc60adc1db832b00424b6c3a642bf80de05b437182b7076e0cac186930700423a7473b8e691d261294989416d82da0af638c80e500423a4a0b6c06f02da0a6c15e8b9104ad0af60108e8d053e3a4a0b6c06f02da063e94681839722095c037416d80de0e940108e931d3a3a340b684a9093a17a4750416d80423a74044806f0dc6031c5c48743189e3a3c42c82bb0eee36141db406f80421b8c0378e991e32200c0468b9103361c64017803101ee05b47a7845908ae036424d84b9096212dc22d872304ea4dfc0c78f5b010e072c2f580c682db008403788031d321c649768197011205b476e93071df6164c316818f094a4b8c0e584431eb505b6044802100de200c74c86e3011a066c0808e592586067438c92ed25b61cac432873702da072c7ad844f25ba38b422f809882db01bc78c802110063a64371808d0336040472c871925b61ca443187530e7e0a7c04480f7018e053c24d84a70a5a168c7ad406f804205b4048806f260e164c04e8183016e030c19184b70b46167c98884550f2e14b41e083cb08b62e447498ea91ebe16cc2078ea10fae4854267418381221a54371869f057a060c961819b0e3200c407b810108b2115c24d84b1096e116c2a482bf06ee17ac0638087010629622f5c73f0e86218c42c87f70eae133c73f8a571efd133e21183a98ce213321bbcf111cce3e0c043803b16e90afe0ce8021032e3cac73989eb1ca23bd47978f230e024d8c01d80870846096497a8b6f015238920c1c0211d2639a473b8ea901ca12b4063873f0e861d1c431885910461fdc3ed884903064c441e083cb1d36107c207852d0a72168c75342bd80422e447498e771d52039425680c70e7e1d0c3a3886310b2208c39487f70fb621240c1931107964dac74d418380423aa42568e9301ca1b9425884b71d4219ec75384cf0df1027625c92b880df05b4010809d016e030c19184b70b464c443cb852d07820f2c5c88e9b1ebe00fc511806e813b05b47ae825b01221a8434a86e30d3e060c5c8819b067a00c422c809d096212dc73f8ee71f063dfc2a483190e0214e460f41839eba096c0108ea91d263a345c584ad01ca4d540c1931107963a6c20f8f7d2676098e00582288307008475484ad17163a3434a869d0c0612c425b81831d4229dc4d0425b804212e49cd931100620f2c9488e9b1d263a3473b8e8f007e107c072806f0e52218c39f8773018e1c6c24f85e7273a3a820b6c16d0042065c1319307189e2e4438c87c7189e1b8c046819b02024ca496482bd04b63c0c72e80870076031c39f88630e521c54036425b97221a5434f938f26520224063873f10c61ca401081970dc602340cd8101258606742598add04b61fe43168b12857b313c371808d033603dc5c892c90042065c15e8089018e1d0c42c8757057e0ddc316938d029d0dde52b8f0c857f0ddc74442bd9e0639f47bb80870a720612131c16d00424d441d48b9104c60c8c3cb809d15b9098e0b6935107521b8c046819b01ee00bc34a8b910e321a7c5b9938f02da4d441d4808d17221c64371819b005e03dc5b992c90bd6031c3a188590eae0afc0b6935107522e442f586e3011a066c07b86a10d2a0cf438c92c904c60af45cf8277255517ae34f86950a921a7430180891ef239f47bb85eb0a72262a15ecf1f263639cc4f58089063d098e1d4808d17221c64371819b005e03dc5b992c904c62b443ac808705792dce37180d904ea2dca1d4c6950d3a180c96480210dca3aa47498e9d1d1a17c45fe8323241a19ec7508c870ce20ea46e14bfd8be202240108e9301ca4aec0bf81e5061e3a2c1248e968307023c01086e301b209d40f192bb04520c8c99d842315b905b60b692b902da060c5c887970e323d7461182b504c63b8c90d8e7c8f2f008434a869f271e0c8a38cd2dd26dd098e1e384a501123d74371808d033603dc5c880c70e7e1d043a1886310ca216439487130eae1ddc1318719057f) (ReplayFast.packedGroup 6 0x20c98441838106060a267c0e9099d20d614f93a684ab019412a459781ce3e2a257c4af0b2d20be2538f14905b020c97a48278afa494a412c6e324ad208e24f8b2e9043020c9dc481d804223520c4c0850311026e041809a84c3021c130418b810a062a0c8c0850321025e0418096888f022422344458112111204cc0830131204e42f8b869023217c416471790b21c5a407c859101d1eb642c87ac8e9f21643a7480990c64d72387c8630e1d1f9643188448f9b218c3f247bf8f9a1efa3d2c7cd0f491e3e3e6878e8edb1f343b64803904e20723ffc82710111fd641387f48ed7209c3b547f9909620fa3f9c84b0fe51f8e42587e28fef212c417472190d21c823edc86910711f5e43488348f971f2c41247d58f96204a3e8c7cb0ffd1f263e587d48f8f208c42447b190461ec23e2c84710411ebe42388108f2f211c3d7471390ca1c4a3c5c8650fa11a2642b86888f0b2154344478190a61a22390c84d0d11005639080148e2f1c5c00a47138e260052387c70f00291dee1ba81c5054e0eaa3bbc0fd25bd1dce36592868ec3023c930475f811e498a3acc05b24a11d5e07a92208167022c05940af811602ba184c6b10611114e048845288af024422b423980ce08e213ac08f04e909ae047826a84df023c1374271811e09c23a9c08f240509ce047827287171b8c1c545258d5e14920afc06502bd0596032816482cf01940b3407f80c601fa056c08b015902ae04580aa8163022c058416380ca058a0b0c06502c1179635685e48a571abc29545278d5e149a291c6af0a4514a63578528860f1ac4183430b8d620c2a182c6b106091b8635586e0871b1b8c1c643898dc60e223a6c08d23e906560468194833302340cc47478d6248da3a2c06723dd1d0e0108e068e830084701473f804237fa39bc0211bf51cb60108df68e4700846f7471d804237aa38cc0211bcd1c560108de28e2300846ec46f980423752346c0211ba119560108dda8bd70a2c37b45e985761ff22c9c06502e2057a2c6c06502d24af222cc84b0f15115607292da889f122490944438dee18fc1ae82228883190c1b9c39b05210c8e032816f02bd0b6e1cf864305210afe9828780857b190c247426d90461f22132c0e52645091e37a83be8483138424740c790c61d7a037d2f700de2e4401080c71bf63d3c78f8e7d0482091c7ae8ee31d7e0c640f282270ef6208c39d92dd258638c40ce808301c209fc0218096818f0934063423d802a1c743bd40c7804237cc04492c30352067496e8b91004237ac6ec87111ba2375415081c9008208f404b873710ca1d0419180c71bfe129c9068e06847b008413b827b173e379a0c7c031080d01be010806f031e09146ed418f80de00840c7806f048a09941ba806f260e1ba413682bd125200846f586e90dca1b8c6ef829104790af6010844311a909b60108deb1bf61b9470582bd241a19ec136426580de4c1c01082451bcd096e0198406831f09146f9406f80de008412d8dda80df01bc37483bf00420b6a04ec2b50cd101be04281c51eba01bc0c7920d013a3c7c7bc8f71094603a433880c70e7e218c3c882c91e3d0276037818f241a3d740e280850dd20efc04e84a904ca09340108b2d1bfe031c33892a884db00843718de71bfe0dd43168b3a813b48340108e0b1e5e3e0c0788247093a03a4766826d255638ec13b827926823c440eb809d0b3d0af60108de711aa4e4c703418f8dd20efc037824d031d09b676680e104fe4aaa132c021049a37aa11ec2791689027604786e301b24b1c1388277254901be37286e900de023c15a86e304e209d40f8829901da00941288f5d038a021413680db096a027412d823c84ab05bc30a807e847b1b8c15a808f04e209dc0108de3165a1954346930c813b008412d8dea80df3d740e2808500421ba4372809d1bf63b8c78181eb06ea08f403784bb0b3e483415f406f804237ec02683751e3e3d740e280851eee01bc43287410eaa09547b8825f02de05e473e8f3925c1097e07880632589095607484a1018d01be0108dfb01e202143b0878100de09dc9a08f87033a0af472e423d9e063c7c37486e50dc60a54718827b01c22d1412f8b4d0f0221943a080c70b1a09947bb409d847a483407a844f08aa095404e8063009a4bdc0bc92c4813b4834010809d1c0d09561ba8f5d038a021437486e50dc60a541b9825504f603845a28b490ace110477780c703d61e121b9c0210dc623541b98dd088ab0dd407a920d00421ba437286e30d3e37ac79580630ace4bdc4918179048e0a4475a8b4504fa389402680af1f0e01fc90492891ca23c74793851518b9113e07a920d1eba07140108de71dea3c3403184a70ace4bdc0bc844f009a4b12227c0211bce05e49068f0d01ea021471080e1018e1cfc3a0874510c6219442387350ec2208422781e10b4a3c242c8444f81c202140ce818b048e000c224809686ef1d1406342bf857e0a4412383be847b096c11e4323893a2a8215fc04d011603c403186e70dca4d0405781d3091e10d403f42bd81f6062212dc24d25ed095637486e5052a1b8c7128e390ace2d14224824725ed08f67ae81c5010a00846f18dff1bce37ac074849d06ea07ac063874110ca1d843c0825f04ee09ec13c8dd11bbe022c02b8f8701da375405580fb033a06220cdc4b301b5063e34a869d0c06)) (q (ReplayFast.packedGroup 6 0x45340cf908c9deb01640574ef182b607fe283854483fb07f40ff86a89d933b241d180ac9ddf07943874eeb89520f1c2f884169dcf03f40c24ee3870e0662770c1f104d53b56028807e9da31c243818ce09d9b1c0c5474e8380ca151a73ec5bd0bb139ce22f845d2055399e866862d21e5397607a80ed205d38fe14f82a3218d38e622f80989c6b159c2224e31885a10a488b4b6980b6050a434c8690e712cee979809693c3012459d465b8c5a196a4eec08f0566036a4edc5150abd2766215851500da3a0c08d4763891202bc31e84f6831303e40cf81c303121d8c0a749cb80be00d24dac5cb0da21aa215fc29d05820afc9534261853a079c13c82609343041c0b3498b85ba0e84183434f8d9a0d3c370497387620b941c449578b7617524a1c4ff0a961462493c5bb16d123c60958306919304cc1af8306915f15cc37b488f8ae6148a0a3c101033105060a3801b0281119e71f89dd08ce188c4ed870513c1207e1b686e088cf278423387071369119e233888f1191119e4a188af103e268471f89dd0d56119c4e586410dee399c34f852312e5119e4a188af103e38fc4ee86ab0112020c49386f70c8618f44ab89db13b20f74233488f928622bc4d08e7d022638fc4ee8e39139623c44b983df111e38c476a48f18106021c29186a71ce6206c22c8ed11c6a0a0a447ce3f13ba0f7c76688f106ce223a493c9a112861a7c770852307be25ca457c573115e25ca40fc81f1c72272a40fc6f5134239f408989431c7e277449383df12e6148c34c8e730dc2206440f833f05fe1e7c3df88f105f6397410388c8924f39f40898e3f13ba262c370833f05fe23c476688c91cba0e543dc89270f3e163a4c5c6f5134239f40898e3f13ba1a643658523131625cc27f8e310a3526861eb89a11cce25cc1fc89cb1dc327642de8e4d0ba63b76408883c9dab497c37086cb13153b4604180870506080c9274ecd8106021c10382830f121e7c4088e7f85f21a142ec44678986393473f84669343255c4d083d70112020c23587ef0fb63b341f889cb1c9a2762766ce7d00ba38fc4ee861f080538e671f89dd13c2185c71c49a192ae0f5c044808312e611ac04280890fde49bc4d044099cfe11aa1ffc3ff003e1022764c0ef015d3b0e02c847b0796100275fc7a505e939f64a18e7d12e6399e04480851d7e268671689a09c6338c44034e398e0a276a457ce3f13ba38e44da8e670aea15dc40c8957134222bc40283db0a02497c28d898b022e1b2c478888f06ce1b8273ec9e1010a022404189a11d8615e42b98957136a130473e881b0fe611a2761c5251ce63afe40d8e3193c21c1471889da9d730b7c9214eb586be0c2a2a4c6d30a913ac636983369d5b141c2934ea38ff218d2750c5070a493a6e1cc86f69d330e641834e938fb61e1a745c3f90bc93a26369815b066d3a1e32586329cff1f6c3f74e7d8b0a15ba739c085011213f47394e7b8b92171c01a4e5d810a021c1ca839f1cb939de1ca86f69ce715c44d04e6f82720c22736c12d0a49069608b81a49cd31e3c1414e67810a02242b989a11c5a25ca730c7f31035397649388f11cb30b441bf4e5183e209ba726c089010e38ea724c8031c5938fe38189e09c631fe47188089010e18e44e589d91c7716f431a4e3181061fe43f980891c6212fc234895709ca26d471cc70713c138d610388f09c630224043867b0c8e18cc4ec4e2d8a0215c2712c2b3070e0eda131c7df265a1c9413193349c43022c9d1425d84ba17ca70ec0590159386690b93110796488a709d2c121ed382e95987d89c0f039c06f80e52101380e07a819a9bff4b9c39a4dfb81c21184022809a9bef00fc20f8df3882237be3f3806c9bd7107c21291b89bcf17c48504de38aea065400d80ac9bbf01340564ddb820e0c8a6ecc10703310536188814c8caf072432b478381ca0a940f587829bab04040d481989ba3038c022846301353616394806c90a3021415581c510a1360601e806c9afb173c3544d7b8af61bda6a4c3a10609351e2ba848e99db121c0dd80ac9917141c2914c87902620642b54c7985ba0c1263bc5f122a531d638689f298e700e4214846300da31c6979809898df019406d4c6781be317601c806a98b703642794c4f827e051c08183049897141c9444c398786103a612c4350801308e03285e897fb0f342024b9f86261dda197c4bb165d0c9e19783270d512e4615d922e9717179c597429385264d925c4c2d106f12e1e231809896eb15e4292433b96e603b419d4b738cf21bda0dec1bd0ded06fe07781bf090e02b25a4c03308052d1635586f6968700bc1114b3b8a2a046a597c2bb0ccd1e0e13d80390f052cb61868371076d2c4e2bc86f695bb07d41114ad180da2b3c9b24aa187d601b253bc7210f35296606c83b685271de43cb8342851f0a4c379828e94470414944428b80ae03b414589eb837202aa494c2bb01b5248e973877691ab0fac039486987d601aa3c1c2610f0601aa432c73110c74bbc160485f81ea078242cc4ab0a62103a2f5c1b903761bda1e6c3cf079a1aa2146c28d0bd5215e0e3880890ab01ac5a1877690a70a7c41cc0e1008609fc41c484d81ea13ca425c0e125a61e4414f884984fe0b02423c0e1053e079413f92d4889f1c141d7433b89f2113c27a433386661a6c19d4845845620fe99284109073) (q (ReplayFast.packedGroup 6 0x22ac43d8895114e1b84468811501a6034436488cb0cd20edc46e8651074e444c8e183132325229e43b889503ae0454068808f114e22c412c83b711720e9c47b48a790ee2254781811501a6034404688ed03020edc2d188a7120609644c7858b13dd240e047808d226e44b4187913891db21dc476890304b22692481c895022a034404783b711ef45f48828313234521ee45581d7111a21ec43b811511b222dc47b89af11b222044f981d7116e0344047802b011a06044f48259226e43d4189912d047217ec89f866f226923de08a80d1011602344b18095135e060481b904b06220edc82648e591fa045c45b48ab90f622ac78a48bb87320c12455c8771e0622ac4c38707133522ae45d88ab111a14b443b8895022a034c06883b70b42074447283a7113d22ae296888d10ee045406980d1005602342cd88ab0d9208e41db88bb114e23941d388ed030222e2472d1c122220c4c8c848bb917626742c389b09177160c2c589c8915721dc37048a7a29e43dc1899132914719dc27c489581a200ac3098238911b223448787071239223643d891b10ee0454069808d03ae228c48681811e06242c48e85a30b16384c29b915690f721ec48148818aea25e243dc1151e3e21dc4e8870b10f622343d887030d5e223444088950ae6272244ac88d114e1bda440c709110226a40c0889504b2279244ac08f011a44dc36e913c910318ec4558259112a3ce444048ab81a2022c015808d1212256c04a8f1c914f1c0c1cc88a713921c0c38480d1011600ac04689e512f2259c04a8f2b1e39229e384808f011a096479c889511560d0489b8181114e25e44d448ab91ee25e44724895933a0604455487b93a21c2c44688bb0f621c0c4e48877022a1c0c38488951362259c4fc818110f52256384897903ba2252440c1dd110121ee068808b0056023443d4f1d9e3a3cba79cc70901a20244045808f0056025483b9071207610f418989a91e3a419a797d04b206e0c4c8224f2b830226c243dc09510f640dc1898f1d20893c9e38189c891570344047802b011a096489b90f511560c4c8968f1d8c1e08e245dc6f511753c363ff85169e0f18e437b488d83ae074444649178afa125245dc87701a20edc1df487b8122022c0168019011a412c8a4846108be451c8a584eb080121de1b58f1d10f622ec48b836910ed274638188dc92f318ec793491792a60e6c19f808b011e0a5414786f10c8619041018709122e27444f2895f0d760b5c2de835d11ee1ed43d0879b0fee1c842ec84fd07ae0f8c29189789dff17544dcc7f70f4122ee43d836b1e3a22ec786895387362546045808f1dfd222616782f690f721ec44449378d9e1512456c703126d22261b4887c910b15cc750487b86d63c7478f811510f6075c78383bb03ae2224045808f110a22b4121895104fe40ec18c906692a3440c18c9178915b022c047919d04fe41ca442c35d0776075c444808f115a090c44248ad8e1609dc00c802b04461ab411d839d03ae0eec4a88443115925462be88ad9372254a444c259115921ee1ae836904ee0dac78e8f1f022a03240458029003200ac046813d07760ef40f087b11e72096443d88891e5e3cac43988c70d5e15cc11d844312a202544ad4f39877621ec045808f011a3ce4444c18111113ce682390f5226a44e418c827f225a08ec8914f2f8116023480e827b2159254681b904506324132453c8a703022542795c08b011a09f413c90489e4f024404584e509293c8e2de85d49e3f034404883b700dd242648488b093730244047890f133a3c7c4dc4885a2be43e418c915890f310f42b5487390e621e408b88849e3f096421e91a9220e0c648bf4f1d86d222624b7c51905ee23863d2880a918f022c047808d2086448c13d9124914b022c047828e822b034445288e1022a25bc1db802902be059c0b88f03116e231c78e858d011a00a40b3852d21620c8c8a88fcd0116023482680df008201ac39787970f5e0d2408b84250ac13c760c089ae9e2b270c38389fe918f163446345f58bea1aa24b7c8a50052059c0af811512dd3bfe31e829498eb1fe43dd49bd98ea270a4b7c96b12360e9c4ff496b86da3c0a48fc7f70ba523b64d883a71219045608a80d1076e23b2484c181134923b637a80290b260efa463c08b011a3bfa456c70b137122ae38587091379045647088a501a2163408a88ab076e00a40b3890d1d42057c78e808b115a07744b590e1033e424a456c08d22a207744b541158052057c0ee81148f631c0c45c41158052059c2c68ea111c22294045808d0646164c78a8181115a242448f8efb216a414c7e88117022a037c1a1806b0f621cc2456c02902ce3a842c98f1503021c2c4568399061623b436e808d011e44dc045904b07320c2c10b88c704f64502476c08f011a44f410b88c704b226e2456c08d115a25bc4768181022e0d048574e9b8d623a6a78ec3a713613c6627c84949e2b1c2c4564f11807201b497988209e0f1c2c487496b92d615644ce491f9212156448749038e062472470c02903a2057a452c02902be23840e888a491c303441db89030052059c7838f03126a247c1a088e107320efa786c709125d247e014816702be3c1c7818935011602340ee858d124a3bec2ac891f0a0e3c2612385249e0f00a42c94f038d961b8277fd145210a067c86b4efba1ba) (ReplayFast.packedGroup 6 0x18c7e289910492121414c88c30dee1fac224871c9f5b106403186f91f5a374c7d9841d1f5e41364c88fb49f0718147c149398832035c06584f9130a19ac2ae893913253ed61de86f69f633ed40318fb09f0717c44c44f6d8cb2106420f84251ed2472443ac9912425196683984250b5f108c8e7416d883219647c1816d0846107c2128875210a477c2d791da90eb05b421284230cb23e0c43a8f6d05fe473a7b6c6591f0605b443a84250b660bfc8e94303802e009418182229ea726e42ed48758832107c2128f691ea621d27b4cfc51ec93d4e212841f0042106437b89910b66477a43ac425083e108c0108419004e005c7bd91db239e46f437b824902ee17848ba84030c86123443a90a28e370a9438d499181ae032c241899109e93bc63698ef093a315542a6897a90ab00e442a416d9f061964826907300c63da40b68419004e005c4e88e01201e106c802908504923f5c0bb82ff0dee17842018fef091a190c7d3887584fe21d24e8d07300c63da40b6841900ca108420e8fc1200614dc84280631bfa03540138017004a05dc7a982ff0dee26442f084031eda3fb42468643118627447d242ff82ee008c00b82ff036a04f27a9c027002e3d4a842c027002e1484840c575080141ce0318ff920a710847fb504d8cb23e0c2d98f68a097004420b504980c63804822c41d1be905b606b806502d940de13d827f1fa53db67b68f7f0c553f1601380170d5e1ab42024f6980c63da47fd4fb7804e005c240852108013da67b48e8302ee221a7d5c023002e1ac435781429ea71014200863f1ea53e0e7c18fa9910627164df8703138919667d48425083e10647d58fb50cb2018c37c826a9f6b109421190ee9f573ea4212842321e216cc8774fa99f06018c7da8fa91f8a10647d8806300ce3eac03288a31f6e17c44d986cf0c061a8c2a24fc580c63f127e6c6df0e42216a7e2c5b31f633ecc2108fb09f53018c7da80651f523e0c7d984210a6e3ec42d989849f0716947c14f8f8d461a5c2a24f538046005c0a1813f0d623d4a7c1c70b1f053e2e155921a9f07220c4fdc70713f53db63678f6c9ccf1e7417d4e5b8af23a82466c6432481196601380170d5e1ab42028e5a84d7035c06584f309f2228c7ae88cd21d24344072826b0cb2438c23889248cb3019c86085f1055a12b403290a901ae032c279845b09f219ac7ae80d50046009404483c70cb218b4864826f04ee0e5498686f7038615f40ca90b284d7019c86090e90be20ab4256845b0cd60354012826b21c60f1c32c862d04ea4322135c0672182434407290e9055a116c06a802508e211d45b9902b073609ac864827b0e36491c41048cd88de12142408b7307222334876839101aa00941cd826b21aa40c473387832199233603390bd20420e6c03390c721860354012826b217609ec31688cc9ecf107c8e3486990d202627a4c643015212627a2c1e51e8911161e384449dcf070c7734df3840e176a4c8c027002e18ec2f084029297004c0028df2928b1e2c39549418b76174a49cc625132124467058098920b009c00b85e10809220e4418911120a24e41b58f669273018c2119014920b18a443f88831222019c032806306de18a47b391d3202a44748cd831308460d6c48248839222220c1b78f670dc201942a3862901ae035436486250cce24e47b48f49085a25144a0864d129524e62108938910718a444186cb1ee10d6e366835b0dc137de1e18df69eff1b2c7b64f7d9efa152c2ab89389efb24ec2a6898494ef29dc17a4f79912a255a7bbd3490589220e4458f7110fe3db42ab88829ee3222c43f8551110d3db603281fe92230dac4884f6980ca018c80a85371f893d5e36686e0922324443704f4980ca47a429b912092233d9c06b80cb0d921b34314862509f23d5c7a489109ecf035c78185a082ab08b495881549ebf0e740f04f5d81ae032c27c863b09e53d6e06581e1073a035c27c84f3104e2dca7abc5e701ae0354065806709f2199c8cc85f123cd3d2603380651e913d4e1d092049e9f209c74d4f4d8c3e10127a4d19923a20c4c88d48a381ae032c4514a798e5e1f742118a789e8b0a7c95d4f3da67608a279cc27504de0b94797c39507153cae1e1841d081d3c7e0f28f1d855a08a278ac143027a15ec2914ebf882203141144e1389962a8655087fa94330134075807e941f007c013802d006647c429347d3893a117422283e50fa61fa2501c2b7265d27e606780cd0cd1279623d87ed8796114a3e3c2a301c24cd232cc4470cb21f1c3f649d184ee09ec1378fe493930e5c90241918ace06424d8c1c301fa05524d4c1cb1225269607681ab0155267628683d30d51266e0b48160931f06741b8818125823f3a4c3c7f9103525ce1c8897292f328e45078117150925be03281610052036a4adca19012a280a497c0950ecd249637183910ded247628386d30d51246e1ef890f8b7a174a33fc67f0d0225ba1a6c34d131524361ee85d2921716ec2e9846512131fd441849038da614fa47bc5850ad523b632485c10c5d23461d1864301520a523b3c1a70ece146a0c7c01b031d232e7ec841f230922c68bd91870c5a463a456c70d138522ae2de88a78baa225675f8832911b022c047887b842e0a3a43bc87710f621f6456893490f721dc43d89250c4a1c34497487b83ba21f243bc877111a)))) (q (q (ReplayFast.packedGroup 6 0x109401d841f0846440488b911912da410488580df077a13cc451845b223e17c412490fd06ce491c78f43bd8042009420c80d5084a01942119119083e445c4c885951d02018c3888fb481ab019403187110832375c7e18421083a3f047df899101aa0ef449c853108910db6032836d083e108c88a46578af214a22c8c41b202111560d580ac86df140428b433b8eea089a0c4c083011241aa010c18908461094010816d004a46f4033919701f2115439492e70cae0eec8ec402186de10640c48425083e3da40b6802101f216cc741865d08a20cec32c88870a72164232ec36f0b663a0c0c4841f084a019c8ca865d23bd19660ee836e8b2305b401d8425004a019c8cd90a523c646fc04183c708aa1ca4777824922ed0dbe012836f0b22160429c8e830cb2221a2c8c36f004a220c1b4889686df1c2c7d483038b0214e4741898483130c0c29b8189077a26142ae836e877b035c032859f0a8d0dbe01284190cb23dc20c4c303083a108403183bd200605b429b8025022610640c485910f960dbc44347cb804e005c4428f4c8b231654031873f1bfa044c44b899303a62214459897b120a26ac37b898f022e24c41c988f883131064181841d0842018c1de90030b2a05b429b81130ab6062444287031301062608980cb00c6008c00b888712d2260c0e98525115206544c78fcf124206247d280ab015a0e5490043bd82da0c0c29b802502260ef40ee841901ae032c2798591130a157432cc36f1325164603285471cb6160444187eb0aae156c4df43bd80ca221c2a385810b66222c441855d112d0c0e012830302da03e4031900f093e019c0318fdd07763fbc7ff829f01d20c640e492f910d60d4c436430380c638040338fdd0e8200940b6841901ae032c2c884f31eba0eec1de8fff06061bdc18c835306be07442bc89071142045c46f459181f2032c0318023002e16942d98e83202a072c25585391352221c3ae81d30f9622a42c881951fa2067c2b38fa7201a11d4056430381ae032c2798f5d240a078206ac5951f69009632c8063131200941818ff8804b05b4031806513123ef407c80671fb237b4391841901ae032c19d8f9f0082295c22d846f09023fd41e389d109f200943aa865719da3fc40e18fcb035a2dca012c06700c63f6406a80252566230c7f0826f04ee026c0708fe899db2624031816d00ca3ef407c814f0a6e3fe24e8c98902da044c03280630b663fe40bd8e8313a1295e4c4816d0226106406b80cb00ca018c013801709e6100444285b31ff205ec4e8cffb0a62221a4c4c65913121094032910d08323f1421280630e4605b4089841900ca05ec7ad85b31d06474c29c88869353072c52b4989883e10948e4496d9f8a0cee06b80cb002e33b419d84851d91230e04381eb0e2521d6369833c90e315ec75047eb92da15744bd41ad804606b41c081988b2b009c00b8573210112263518528889315442aa8883137d110e2bc85070a510db603280631f7e106c7e0436784fe026a17fc30d02fd0a2e0f28226836b1d743e5859482db106406b80cb004e005c0da828b02da0bfc1b38481080215cc279436780c60c0e212841d1fe50bfe0b6828b036a106403190dd1ff23edc135c41f239105b60da816d0b023a0c20c80270046005c17f85750aee15cc200830304d6110a181c023002e0c0c0a2813f06ce27444b4855b13250c0e0318425083a3eba17fc28b036a05b42c08e830832035c06584f3090215e417f84431ee20db4181444380c63ecc20f90e685ff0bfc0da430388323df44e88968851706d432c8fb105160bfe06581b702ee0782145c023002e15dc2b9826b82ee04fa0dac16d0b023a0c033806500c606d432c8fb104d612ac1458fef201e3f0c7ee80e9053e14e4438824913523f5c39281e5044e0c641dd8ffe8517160474184190b6e1222135c5811d06019c03284250846465c88c8443237906d60b6841900ca06d4010828b04d6107c2128f69060642ac88b82ff10e90c0e0b68419036a0084145841f084a0c0c7b48449209a439a224c5390832109420f8f690042160474180d701960bfc5b984f5089219762218dea86073da42c08e8301ae032c0338065218a44048ca82ff0a722dcc22484f484d710642c08e830606035c06584f90042107c7b48b7305fe09aa221c4ab039614e443880e5053e20240c287290cb90c0e20c8f71127215442aa836f137d0a2e0da816d0832035c065828b09f2228c21285811d06019c032910d2316475429c85f10c1e2622145c1b5004205b42c08e830832019c0328063004e005c21290dd221a462c8d984ab083e3db40e58539053e03948e488711012093c39a85e305160c0c201908d04ee116c41041b582da1604741841901ae032c0318fad08861c8c7fc8ded0a6210747f9899112721fac27a80cb0046005c90981b503ba3d3c09e47eb80ce018c7ec8027002e139433b84031f063ff2244c1771ee1110e7d6816d0b023a0c20c80d701aa032c0328063002e009417f87eb0e8238047f78fc30a722dcc27a8fa10c861224461826f08863e9a7d0c0631c021d0437b47eb82da3eb417f80d7004e1fac33b81771f562dcc98880a100dd1fae065841901ae13d42c082ff1d06018c298841d089241247f580630e5a3a0c06a8017004a1bdc3218489118609bc7d08443888640da224c0d701aa) (q (ReplayFast.packedGroup 6 0x952234c1cd095d119e01c882c88130e84478434d8afa3d22144c399119109c60778ec8837f037c4104189810a022474e80871d1e4c1c746939b1d521a7434a894c817f04ac1a640bd80aa06fa05dc2b10ea502d631e863b016a033c46740b58c76485a040c0570445000626188e30f12116c04280890106021c44987870512000484f9077209e020405a864512021eec4c1892d070e424437f89f6816b020c0448789016a02fc05e82770c82273c83f8e4d058a21043cc87f50fa211ac23483dd09a2169c84e40818512021404180890002413c04390771126427c471863d0c72020406c826f04e207c41c3905d212219d405d408191260a240008083011218e447184c30f0e1e240c48081097e11a420487ee8313020c043808920ee18f432f896c8177428438089d7040e236a040c0830112426c0418087011241dc31e865f031218e447180b5001a02fc05d80bd010241740f8826f04460ad40288de71f46098c4114081831218e431e8089010622f47d180630102379c30784668103020c044808720ee02044bd400191c6130c44987870f12116c378808501121e3400086451202206c4d384571c5a0f2c1e8852312ed068e1e58528800318e447184c311261e34144878908b602d400580010106021c0d1893f117e12c425c907920fa257482b824b1f36108c036872925a6009411f906692bb020c0439079010a411c45e8f9b049a41c417981a9204522f621188bc917f0a2404380830de2238c3c4845b1126130c3c6893f0c721bcc37586e508a600cc00f83cb044641d482b8b730106021c45f9078927f485c06c826f11df00cc22b48d38806148a45fc41b117b189c49f82071179068e47184c311261e3431c8787010a022404180870c1e189423385c10c6a210c3b6878f034622fc38188b4918317c4461428991c6130c44988d301da0a22204c0850112021c93787db1c9a18d44cf86830ae10a263c382890f12116c378808501123bd4057805508121914480881b134e15c471684fd0a5225da204c7890de61bc431c845b016202140448087081206ac89d440988b602bc00e826f04e60acc22d80b1015e015c02a88c11dea102429486a703560e2a460c085011206ac89444098112020c043860f08ce170446084090c690a263c480b5017e02f40448083010e09dc320863d0512273c8d7919f1c9a210416287f50f3211ac23487d107ba13442d391ac91a7238c261889301da1e2422d878d119f259405748c18c4e230449f83db12e1230610388c08f1b1e1c3c480890106190431e89cf1c9a21043fa8469097e25744dd8089010618f432089cf1c9a21043fa84690b5623ba3c3c7890de20224041808713c6233c31c89cd040e0a0c3c3878d24de1fd4235846907ae0f8c25f897512ba26dc291850711a5260e04280871cb1259600f845692bb1bc42db48938986238c04280890106021c2c0889313c6233c31c89cd040e0a0c3c3926f0ade268a449c8e309862574449858111de0224043808320ee03b40438089010641dc042913b0f12116c0d580b09127257447184c311261604477865f12ca25b6066826f003a0224041896d0312183c33a8de708cd25b63c4845b010a022405981ab2262183c33a8c7708cd259647184c30b0223bc4ae889312ca25b24c0c4bb12f70ad406d496d8106022431c80870c1e19d423390a10b82194431a88430f1e22fa4b2c78908b602c4057801d04de0364956495d91c61e2422d8955896e485a4a6c5f10c06119a480c089010e1fe431a85c10c12119a449c9011376077444949018e0e27da477c0850112190431e89cf1c9a2104401856f134d233e4f1863d119d130e47184c30e0a27b2460c3e31181234e044898d23da268a45fc083010e236c4eb866f840e0a0a261c7890cde022404384c31c9a3a1c46d864113ad130e3c48089010621043fa84690e121c1426189fd0c522532337c0890106021c3378633108621043c787f511de0a02337c083010e22fc3378280917f0224041878d0fea19b423447898f1218e431f895d0e0a25923c4c78912aa18ec4e7870513ad1e2604180870f12240445f863b13c6234c4acce4d040e39a442148bf9202020c04388bf040e25641418e931c99240631e864312b923d617283348f131e2438288db0c8625923c4c0850112020c043820705061e243c3881124de1f6c2ea8e4d0d0615c44d148e391c6240447a48f390221752477c67308d123ae04480870cde18ca473c9030b19238e31c88ef11e6393441e88110b7a18ec47185d31082200c378808501120f5c1f188e711d6148a480c705120123ae27e857111d5252e07689ea92730c4c145493181ca230a490c6a70671241e1e18412920b03bc05848df89720ad433148c392963cf2459c05b0289228e1f18e7c9143045c517855b1481222e2b985248d7f1b0c35c86bf1b89221e4368cd70c923372436c64d0c963342435ccd707ba341a32cc0390cb11fae06280c3044e4ac40a947cb83ca0aac11340eb81d6377a3bac04f01fe05ac09f47618b9a00d2388ca5114860d045654661876e0e44921465f83ee1d8232ec2ab061e05fa32cc0df167601aa2cac4b70b3d112600f83cb133a0b7478a43bd8cbe0364330416d80b202aa06ac053086a01fa012c5f11e39008606b80cb00ce0194031841902da0094010871101aa) (ReplayFast.packedGroup 6 0x3442709cdb90e0e3652594cb330e0e2ca25d9cbbb0e0e2eca6efcbe50e0e2f4a6d7c3911b0f0b941d8838a9b071b4447a4d75840e228a6a2c057015934d64dc82f89a3f20c441987a50ffe328665082f8997b086c1484ca18d0e146a63bc0ef015931ce3ff851c917b22f4630c7070e16350262ac3e30ba531463838da2979b2c943838b0897432fe43838bda936f12c44db4b1b89821e32586c4c108c92c2e0c3828c95e71dac3c24ad78a9e3552146c3950dc60a4414a89bb08fa0a349888693006206541c749ed8dc639da473c8e70a8d26ae1cd8298933f02448f885230a4a0f2c093803491db162c2b54805a62212c424c41a3812200d409e81a28edb161c6a24637868230ca319c3510665184641e8811121d181e080813c830f061c2be83a30152181c741928f038207447474607874615f437182670dee1aac4e68197931a075c76e41878c2224049cc92c1030e065c78e8f3d0aea181c3828af71a4231940c0839b168a1a5434e8e8d1d52180c2f88d368c0f3cf469f8af318c2347c0c0839b168a3a9c37d8ea8832f061c30882510876065c4bb86070e0a1c2464b8d8d1c262c92303cf4d0e062c846498e131b11065e30881870c0e15d44cf86ab27322404128843b073634d490086950d3a310430186330e0a065c30f8c730c6e1db457589ab16211db608b876d1aba333c2068dae8edb140471d883d10822014401851b1c5a0f7c0c08c548c6f35e44d58cc0832f324458f81971b0d18ce3089399030e181c3558d350d3a240434a8603073648046208575133e4b04128843b0c6e27b430f88ed15ae140458686331c76210c420876d100615ac585858b15f92c2e28081170a360f7c9408c5095af35d44d58cbc93db323458d8d83032f06040cb48ed98ee372231bcba115ae2f345fb8bef13da4a2a303c25108762f644a68ca10c0e18747a786370e0a31fc6b98b0b1b3e06046ef88ec8c6f18dc6d44f4f8e0e1c347a6cb231b16384c64a4f49a4e60dfa650cca112ca38ec42187bf1e9a1c1463f8d731e922c2a7a6cc7b160e35bc7a4c1811cb13286383870d1646362c64a8db70302377c71d41878c224e641cd867b137611d427482991942061a308c6e3072a184404e8f1d0aea2d1479ecf3d0e0a1c0c69e4f3d9a7e1c246a04f1d9e3a1c143838d269e3b34fc3868d2a8c230e543718251013a10ec308857524022d1469a897705b21a2c3568f1d0e0a1c0c5908d891b6a045c28086330a360f7c4cf8cde9e3b15d478e87091b1a2c946dc8501022e38ec41e88050a360f7c4cf8ce29e3b2c8c6e68d8b1b6e045c2808e3b107a201428c854f0a7e35a2308cbd90c223c564c68edd9d461c143818da69d4726346d487091b552636383870d0e163732308c94d08763a8c76e87051ade2c1c28081170c66146493e8ec9185a355c167854d131a331c3088d9a9dbb10ec4a68ea31ae62c2c28081171dba20f440285191d92356c2a6862919953b766d48e3b11da25943038d9e9d931b2c4b5927d0a7e151c287815e9d471c1c3868b231b16045c66b8d6912d62b224a6c94d1d3b1c1c3868dc897b33a745ec870517b93a76383870d17ed26262ba89888c67201c40087f924de18cc749c6fb0ad53a3e5b482989d0700bc018827501b24c42734c11305ed34be0138d2e9c93143401a49cd9c9227344dd80272621392604884b92622009c1e593a5069934be06b9310939b02a42be80910cf626ec23789cc990315d45a24b0d9a5e2c347098c80931b170435e898c9c27060471692731cb1379e28d8de38ffe20c26efce49108134d62ba9240866f0cdc683c107032933b610185e499b321743ce85ef05ee1a1c28c4cd7a3da49c44a14cd381ea13e2668c4b90cc93286988802713b918de6b78d9b160e331c2808637022e20f4402851b083a146263bcce1135636da639cbe5178226ac5d74c418d9614fa5c3c64b0ca2334a53cc64b0ca2366a52bc64b0ca234d24fbc117142d27b6325865117d127ae2a9855d194123de28088f693c7143c35449ab8b7a26ac48d49d78a0238b493885168a93143c0ae854893a3139470c49cf8d161bda4dfcea3103502761ca82670dc602444dd9311004e0f441e983cb137e0a644e686ed08e219ec4e783830d5217e404e49cf872a061a4e6d3a5093126fe4dd80910146036a4ddc4d9136f12e433d49ab9dba18d24c6c98d0c6f17043288636934f204c41e863493470f7c92f486d90da33624cfc4df0b6d267619f86e09327155c2a58cb293232c8408b8d3c85b30b6438287031b8d0b6616c8dca931f0b3c4c6c8131079262627285b692f71c0c3848bf692ef23c4382870917f125d66208bf292e3045c0d0496d9b2e1c0c6ca49659b2e1c146c9495d8d5649024a6cda50e0a368249fc5570ab22ba2496c5570ab2333248ec5511a29242e5e08703177d24060fb82b104e923c65fb870317e9238e080814491b7155c2ac854b196d233e2ab854b14c923262a98a7e917f086414c48bd9a521c0c69548938e062c2a41ac70317b920b63818a429047155c2ac8bac9043039c70947ef81ce29e23e9c3c50fa51f1e04187c68f1b0f74485478981d24eaa132c29f04c9133e25184ce8f0f039441a436780860d9a0c8c1c703211d8e357891c8ea703bc3b146ff81c62e1a261c5771bc505360e4814c895f038c639425581e2))) (q (ReplayFast.packedGroup 6 0x115c00f80331a5e027447b80ae914f35c43838d8c815f274422b801f0c3600cc1119217019e02bc25c84b1114e384c73b8bcd1d060254103906320ca2e4c82f45cd8da21734354490b8b1616146ac48a793a2115c1e8801f006200cc4538d2f013a242c5bb49d18f3e02724c7c65f0711250e921838b12370acc13748a79a5e02743cf8457006600c400f83d1114e242e2b981d703ba068a453c79f08ae00cc00f8d2f114e23de2bd899e91a30d0452548a78f3e186c90b84b10972138422b803301b209bc0188391032a36bc92182cd0e061c2c5d58b81186216f410388a68f3f1abc31d857912491bee2c58d50851b1e7c40882f9051a17622d5c3d70a4515967d68e7c851b0f5c0898528816b36ac7a68d9c813b02d404e8ea7013a02d4746409d8c4a186c05a85650c7602744e888bc813b18ec2d5809d051916ae31d88d08acb02d490b845701b2033c25884b9006600c400f84e1044609bc057890b0aca35046988ce916c2081c45e81d715ea025483186fb20c9159625884b912e6242c06784e1015e088c38188bd1a4234cc6758b631832075c2de8207059e0d0435d819515ee0bd404a879b2086418c2b2872089c318f433d418787be246c7868830816b061c378863b242e12c42db81870c7a18ec90b80d908ae00cc00f863904460f2c25c843b1736182c05a8b1d09c216ac67d870706aa0f8c5bd8d990472081c8ae85f122e516ae3838d9089c3188c58d40b5830e18ec22b921709722e6c305863d01b200cc137801f0c72088c1e580b5087613842d5870711ee0d543118b79040e250c1f191730df645c24a1ccf9193219441ef917291ef1c1c6b68d8f06aa14042e086bd1e9a263c61445ab91ee20a43838ddf16522ecc7b883e3114646ac13e909889c318ec22b92170972182c36b863d01b200cc00f863904460f2c1e884b1087613845da83550c4608e45ca820712860f8c8b8916d22e645742d585f11b3d250e4a1811715de074453e4bb59d92045c58881d11571138631184e0973725d40c3863d0c76485c06c8457006609bc31c8b9b16ee1c0c38389731c2639dc7418d71185e16f41f182070a020b3c3608bb49737485c06c8457006609bc00f8223079612c45bb8bab12e62f5c6d58d1117360f8c10391710b5645b25ebc5bd0e162e046b98d011862081c28083e3059e1aec5dacb551cf92eae6dc8ba18e16365a0c3c625030d2c7631183d296372f7c5eb8bb517ce2c6c5d543d39b6636946858dbf163633720c3c3d3030e2e84640870303ae2c72640c1d7163d2e864ba81878c4a061a4e4c6e313912e565c08b59171e2c6c5ae48f7a4de1f6c47b44e197ba2f945dd8bed16362eba0c3c61b07a6061c2708bcb13a3075c4e844e18dc62f341cb8b77179615f437b8b950962114427093110066007c1118ba11d06384c1038ebb07be31466718bff8e0e33225d0c7030e16365c6658b81040e0f7c75d4b9596ee10ec7ae8b951d063df47094b958e061c2c6cb8f7d17012e4e2d586fb1b552dde41a8ba0830f26dc0c392168b5312c42d44b0b8fe211924e6c2371b05234646882671399061e585818711a10f4e30d83d292eb2ffc3818c5087a718941e98c81033a25d408b8b950e061c1c5c98db11b46274490b845716ee34225cac3d3190225d408b819d1b662e546e5870b1b4a274490b84571a162dde0678031003e0f2c1f180950162051481545a989ca485a1e9c61b033a2f2c64089d11f060f4c2d4843b0c4a2dda5bcc70716e22cd45bc8501059e1b042de878110261fe440c8e930c5d2dde3838e831c26081c7d883df199216f43068d9d1f4a17522d4c19d179632044e88f8307a6045c21d8fa916ee3b242de82071f620f7c3118ccb0b523302764c43b1b2e35e466b8ec91ab92dde21d8b771702335c7648b6e9f53045c21d8d8d1d06384c6d582070b7a16a62ea8501105220c493787ff0ad616a428c4f8387a606746408bcb13a2186c385870317022f2c21d8d970b7a081c7c18d971702081c7d883df1996138433d4c81833a2c2c5e54bd587be3ec24e8c9bb13a123fe07680aa87a7067437188ff17962c2c1c883d30cf611c42728b4517410f4e371819d0876191c25c931107a20f4c30d8bd50b7a18bc41e8841100627445d086ab06aa32043838b9d17921b04280856b1026162c1668bc30d961aa2640cbd117ba47b45e3896b14852746988801f13a2077c0554bd587221b8c5ea8c811bbd2f565d08be30aea3ea247fc0910e061c2c5ee8bcb0aea26ec47f4bcb936e485a47bcf4d179623dc5ea4e3b84a238ea7d8c1171a3e39f2639cc7310610d56172897307621b341aa865f06693df62de82071ef93ebe16782f49f5b26e417d4fab8da20ce27d4c6ad12492f364498bcc9f4b20a43ed8f4c9f47189c5d74fa18cbe23d27cfc5bd1dfd3e0e3238f7d8c5e23cc41e48ff8e061c2c47f8bdd0722249427281df0d26036c1d9867b056a0e227b8cbdd0ca22f527b6c46b121217627b4c4bf1ebb191c33d4f5b80ae02ca453c341114d225644a88a29e9f0b3c1a082f49d072e6c3838b7e99e7182c6c749439a2234146808e830f461ffc4a18c4119e53d362e086510c5d3aa604a846a906b1c2c41a4ea78c4a34e2747cb630e0e2d7a746c7031a75224e385889299f733ec3838d0a9d072d746098207059e0be273bccff0e0e) (q (ReplayFast.packedGroup 6 0x11940c983551d922a9c3838ab886ab11941aa8193072e1b8c3118d91185235446cb89651a4613fc7538cf70d0e2f4c6b6843d0b1615ac40c8f0d0b8233ca343c465032649e4553462388ca064c1cb86e30e0e1c346d98d331b6e3a9c6828d7917be188c66744658e4e1dcc3938ec908ca2aac39383971d920d545c9857b08ca1b8c2de8cfb1d4e2a7c51b86c709fa1a1c2818b671ab633bc103843d051a20f47a686131aa51b1e3638c111862306c21e858b0ad6206c3fc86131e9a30aa363c5bd059e1b1c3c28803152629d4558843d11d916ae3d087f70b5639f2363c6c10d8e356a393c72712d611943128cfa8e4f119439381d115551c9e1aa846511e62c6c451898f1616304459a8b9d1836305421e83e3040e162c28187271cf92c2e1aa846511e62c6c4c788a303a21b042de8a37059e2a0c2808721102620a440c8b0b16ce35d46774b0b8a02162c2b5843d14e9263e2de8b711a8634746108bc9131e1b1c27f8e689147356c6d28d7317ba34ac28185bd1ab62e046188d010d8e081c1678b551145275e4eb8da491e711941cb86e30afa377c0e88cfa88cb23cc3b988f317263b243838355072e1b8c74e8ea714862a943148ac50e0e11946098c1f181e10f473044658b7a1c1c1678b0b14fa0b3c2de8707087a13041ee8cf508ca3c643f84b0b8e0e327c69f8cb891e71c1c1cb86e3162a2c6c4b58e9d1d4e188c5d98aa511e61c1c6408ac491e71c1c7478d3b19d632b410385bd087a13041ee88f316152ece3838bc117662f4274ec70d0e0e2b2258ac355072e1b8c58d8b151d4e07443838ac514a21c1c55285bd14860b3c53e8a9d1a7f10f467a4b158e1a1c1c5ec8e9d1ad234fc5cc8c47040e0b3c2de86c709fe2c526f1cde31145398626083dd23da39842324cf58d8e140c78347278e4e20a25c9c3971725263e5e48d7519e923d6172898f11e9275e6b98d0113ae34aa5bcc397005e2de258ac72110523c8a53cc0911629181653c86051b513b262bd8ec89e332dbc10388f29e1b0b3c363881296370e5c16f8361163606a41834f07a4da47b25a1c05b16853b2640f86991cd93a9e2be8dde9d2715ec6454e69859e2d526a5c5850b0e352a71dc5850b0e2a426efc63b168936fe2de86309b73081c6f982830f1e20ca3b9c36b0ee5366610388aa930f261c3174d838a36378c4874d2f887a11924ebc43d07c60dbc4eb880702fa1fe471d92429a530f8c1b78d219bc6176a0c9c61f03260b7c9494d0b9ae61c0c4534cfb955a1c145584b1b85be0d8458d4cf980aa050a640ca7d17be29ca5d9c70717662fcc5ef8bae931b26345314b0d961a29a2630c4bb0b3510261af8408988314343544be788760f5c2474ba7918a1f6258dc82506092c362a68a92931b154453f48758a96155c65a896b14dd200602c81c08c0b19246cf45e1896e114a28bc70b1ae5064e0c985170bc218644c645e19b561c1430c8da68a2f1c0c0c986191d45064e5bb8b1b17ce064c38588a70bc21404383870b12ea338c2ab83db161a21d428b45e18e1639da0c9cbe71636064c2f08801174e35c46d18cff19920f6c6d587051b4e18140e88b9a8c0b10f428b88070ff2181405a48018e0635cc280870312ea30c46658bbd1d460b3c35d855b06de200439085c10c0a367a5efc501087a155c1ed84c10a2e119443ac7f3100d064e58d88750bc22f7c4ba88a71cee36bc0c9843d02fa0d4c5cd89d707b629c25efcc611a5121d61728b1b0bc236bc1d8897302fa197c5f3870312ea1c2c6b98bbd1a0221d421e89d6832725cc32f8daf03260ec447a83330da607440b0487591b62f7c43a4be78bc222f25efc8db0ab6056c5344bbd9a020f6c6654bab8ab2156c5344ba99a56157465645418b1a15025d3cd710a0234a2411c823175a2f6c2ab8bbe90472ea4411855d174d2ea65d4855b17792e6e5578a710aae2a324f5c08b012203240698f1891b72eac46d89eb17350e26176838897572f9c5ef8baa97cf344c694855519452f7e2a7855b19612f5e5398bb58e0629c25d5ccc90a9a35625cdcd190aa232aa5cac6b50d761adc61e4b9385be04e41b08306871b0234047838c96f7154c2ae8a6496f3064c4a14af794d2155454942ed85d60bb401a499f811a022c0e04805900a125a4a6c6b90d76306a30ec6ad1e0d17862bd83970d5a1b8c2f0861d16f63c1c751461d8b3a15ec64583fd07e21674283857b24621494093861d246a167a30ec6ad0dc60bac2e486a88bc3267c2bd83970d5a1b8c58d86f70c7225345bd85e11d4615ec6458af70c3a13c4558870d1b16343c6b48ce1087a160c5bc4b7b8d5a0e5c371857b0dee18e438287070bc22bdc5564b0d9a22338c21e8b0c96f313048f04af78af62bda594c4fd0d0e39a42944b1d87620b9419e88f506a605824cfcd2f0af62c6c22b8033003e267a58dc6ad0c7e27224e8c3b112e61b4c1a88fa08c1725cc1d88fa08b530f2c22b40af80aa02aa04ec09d0b5202ba1e9d1dd083e4042057c9d108ae0f44057843b0c362c6c58e89750c16188c38383d2963b368c620860b0c4635546cc840d19892c6e05786d712e92bde096852a95eb18f44f6476d8b0a1db2057c625015d2bbe1fc8522815f027405785a98ae616a42db40af815e2dda525c5c11b5902be4e89217097212c427080ae91ef1a1417c40af93a2) (ReplayFast.packedGroup 6 0x13c9254d2d9b1e34b42ac8daca09f0034826c013257541261e585e0a06f0e6c1df50119432093a1b9c63d06e53ffe1cd8ffb86d20efa7fac0ff02c53fc61c883b3077d3fa608b88889eef03947bb806c9fc3017c12d82229faf12742664fcf80be088a090cbfb006a04841834fcd8266149a7e5c13913152886510855914392c5658a8a289f8b0ed41df4fbda3e2148a7dbc25117113e961cc821f1f493ed63828b070c4a2f327d6c50f0a893ea61a5927e9f4b0d2c63c4fa181d212849554f398b7a1fdc3fc8f390ba9335e8fc853e9817017c67d4931853e24c2604ce030a7d301e04680f526010ea607483a8836306c40ca4c05980a30246038cd718153e0e07482c5099a1f443cc4f7f86264d927bec1cb0a6633da7b8c4ab1e553d7624f819b8a6e3caa079c0f300c6066a6c2c08f0562036a4fdc4a5078e103a0b8c17103c1276601d89d8938b0ee437b49b38786107428a83e4930b03bc2588475015a007c229493b81ca01b242ac0df10a920fe25681e5107d220e44189fb002d220e385801686db0b44390430385ba493a013c03d1dde361200bc9c5002e0c0c44140178c4a035c065862909f224ec30989b30c3e009c00b836d081a10147bf89849e9b20ac41d89571e7336fc101825105213c6605682989e0f12242f247cb856a07f479c423d83ca08f43e547ef893e1fba3c4c2a30f110996189826482570e840954e6d8af639b2120c57904813a2e31f8e8a86cf03841b34d278726349a249c0ff133511261e884488923124c37884909dcf0c3c3e5483f8be220fc0124edd885200fc0364ec99056176a751c39f042e0c1274ec1170b1d3a3e1cf86f6880301742004e6982ce398617183068ffb03d43fe4e3ba50249ac2c74e1980fa377e0ad817a9b6746cc8b5908d10a6462a6d2c08b0122125a6c4c15d0a8935d65e989e29ae3055c19c4d638d321a6c0884ba98d36151251cca390e062c2a300c6010d51242e4858ba91ae1310628683d4963b056408846bf8da63102346c6bf1639082e38e820b0d19354e2068d6a9aa30fc428485289a9b023404792429a8746948d9827b211933ee0488cfa9a8335048d0908304fa459a6a0cd4104f209fc83d4d41a0c209ec8b1471989661682105d299041609ec38c46ff808a1bfa69fc1f104e5349e16f83069a3b167c4814d05820e057a479cd4d11e6359267dc3cb006933de07c814e99eb136433d4cf3856609d2675c70315253206988806e98570f442294c2982c20ce2610c2bb0cd1307e29c8ee6983740548d891bf0f0e466a5bdc03b00d92bde5bd8af6982b0ce4609c10b0d512e8e5d1825917e1278e36989e29823049401a4c0f96a615645a74bfb85c20b8c01a4bd385ce2f4a5efc9f90cf52d5e5ab8b7f0aae2d825e9c2e900692f2625984f29767298c2ac8a689753161c6a64a9f82720c2a093c57b23e200d4093852495272a7c5498ba8973b1b4c94149178152245a5c9c15b066504ae095830a971b1a9c19a4a9f99c635042ab8daa9527156c2ac8cca931b38ec54f858b1525233e467898c96f32a942c18a9c96e3349c6ab854d198d2db608181050d512d9e1748334966b0b441678bfa963b1adc6b14b1b8aee1bda1d9c3b301b52c2e5478a730a9a2a72548ca810a9e2a42544cb0b151128e651c8a8c889b48b470c844d23f1286e50e855b14351e160148784962b28742a78a1e96172a5c2a68a6c955729bc53cc70514e528e6538854d1535275e0af854493a315dc1f984df251214ac28485770b6e06cc8fc84908cb309fc32c49bf971a081c5f5496d8b7a18ba4a6c4b914f123ce21e8cf091db217436f48d1859e366244ac8f506090e5e1f183968f0b00640a1899e8ec32e5c1038bf48e4f338c3828cde8b5716ac6c6435986b23c0a36cc1d7016916ae3828d8888cb033c2d1439787be32721aac4e709ae036a0c9c57b0a4902d605a819311e60d544b6428d91a228e205ac35512ea02d4232857b11e60e5c17282cd0d4e1b643818b811862081c1a085aa816b11942bd85bd11e60e5c16f82cd0d4e0d545bf8bdb040e0a3441e8edd0f3e33fc6b8843d0169119636c88ed11e60e5c1728693059a0d5438188bd1d462e046188465040e0d0444a8d008db30e5c16f835516ed10261038d351cf90e5e1cb835512e90e5e1cb88f311da1c0c2049277156116ae2d582f4881323b438185bd11e60e5c36c840917011b661aa89731b5e09440be8edd1ab6342c3cf85031a0210f44df91fa8813102410388ed0b7a23cc1aa894d0e06356c6858c310a061c9a363c6cf0d52172e2e58760848318ec1f98240872f0d544ba88ed081223cc1aa83970b7a1e1438188bd1a161b645c08aab0a02081c55887270d8e30c23c2c5bd11da10244798b7906aa0e5c38188bd1dba342c4eb8b8108ca1404103868b1616274461886bb0f092c2e4768d5b0d721c9c61889730cbe2c72555cd2b14ef153c6ad440991da1c0c4798bdd08122ac253ac3ef0a511b1e1d886d30d8d28de1d88a24931f39f421e882924de15ba47ac20f043a00d2479c70b11d902d630780b491db0d5447681d1155d23b61aa870703a22b2a451c6d306ae4a0a40dc707159518463088dbe8f0b0b3c1a08fcc8e4f0b3c1a08a768d8f0d4c47a4687840e2db2311c54f1525119631d89c886ab0d543b9819308ca188c312896486ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7145d9c3bb205117e62f883c3095a105a2fac5f90be92eae5d590050846476a5d5c41b083e403a5cdcb9b17662eac2ae8a82a2a30c1493f805b027d453e5bb81171799452e74190fb8e0640f63858b80a07340e413e8279207940e681c827b21f544e65108a2893ef27dc547511b97a63ac22b5c5030ad539ce73990e4a1d7446c8758461205d446e231845d2059441e2118f7aa1fb06cc823507787c613fc6c14f1181be3c42823c05502893f5e02c86ad0d5e3f5a7efc05d02893f5e1e5911a9fab11747eb425b8d5a1abc00e825a9543039c2168aa109a13f4e4508dd29f3b4a842664f9b828a374a32dc2a90cb53e5e008840e93ef27dc5214f27821a06624a7c515083a298a49ec93d0e0e253a4c3c0190056261c1114eb98c7e3ae2495c2590122022c047808d012a41dc823843d030224aa75cc57907f2369268cc70b1e4d261e1d189508ad710f44c3856a985b190c903488d8726223443b4bc385ca35321c7c08f011a0b941c749ff93e61c144ff499f933e2f0c7cb82791f392f0e13d827d1fa929fe353869b0a7d0e4e047808d07263ae23a4c82f0e9206424cfcf9b1fa609fc7ef412b842e04aa47cc63d168923a6091815902f512262bc83f909123a2a109c5c904263a2a472c70b0e1230b2454c703175d035e35586b101ae22a44748a40915323e406b86ab0d5e29fc4548d3d022e074459048a99142035c45488e5067e1bbc7bd8f25178619c44cf8f8897eb4bcc0df4a7f8d561ac45fa81dd0e1a2f6a47cc8a901ae239419f86ef0d561bac358867b11d223e487e899f877e07645c8914491d3035c35586af11d22a3447481dd220d23a606b81170d5623a450a81d7103523a60ee86ab03a22f32454c0d71a31211e0788ed481af035c42386b10d561c0c388484781ae267c47488a90dde0cfc1df88a10d161a4418683b522723dec7928bc301d2036c4238e0125b61cc4977878914fe3e22423c30d14323b541228ee91c6e211c76251398d5e037407881d51c024b6c397879706861c0c4fb8a8e81af23a406b815b2271035e474868b0d22035c0b7854481af035c4508f7b1e4a380407492db22934d243c45147846e18aa8a2c68b0d2214fa8a0c6930dde1bac047808b1a9a0a5443b40d791d21bbc19f83bf0d26035c046808f01a2198206bc8a10dde0cfc1df81d901ae2f0c4948f8881af2284345869101ae451270cc6030c5523a63818a9d03a223a25bcc95310ed23a635786b1178e346c08b8b00915345040e881d90dde0cfc1df88a11ef63c9445488e901d20cfc089868b0d2201f470c8e0102f62de496d873125de1e248a2cf89172214fa474d14103a2077438588e8a2831c243138703159134663558a9b03a2346289cc68b0d22151289bc0e701ca3c8287ac29f059142669a482c8921303e40a841ed83ca07b417a446d88da24242ed4a318d0a0bd249fca671019228649f88a121ea1c0c518893f114243d42ad8a730c4e426287ac6ab0d5e43d42d28b9b0c4e1c34563513580e244ce3f389faa1eb1aac0eb8aae9d9b28fc3828a4294631abc51886ab117928c60eb88a094031c0c65648a1927e1abc35886ab14023b344508a309d9b24fc50086af022e3b3487a4a018d5e1ac43558a09142a280438189f68ba72d542e948a191421ac43558a410c4e1c2451f493f927e44c60ee912d8d563c52894c1e5053e08a2892c7e700e1448e3d791218abe1c2c2b049b394ce1f3a4a2c9b3128a01c288fc49f243227ea88dc47b080d445e2428e1c9223038c4fd845f122144560e48cf69dbb039c76e4d198d561ac468c511388be2082454cbc3115124fe0ee893ea2231a2c3498233089534665e286ab0d5e346408b8afe927f189c35786ab1526074488386b10d561abc4118117127e3ed2883c6ab0d5e22f2882c6b10d561abc41186ad16ae081c496cd31125a3652691c55b1a45377e1ab8dde994b330c4968ca49a47157469151018e1a332287ec6ab0d62290240dc81b155d43de5208207156d43d635586af1519267e08986ed0dde1abc358899f10e52ab62ac8aac9a270d5c70c497f829205ea472c1130dda1bbc35586af0d62267c472897e96f31a4c3778b7897871a2c34880650a892de66a6811494ff12ec29f4a339466282c08b8a7e92d301244d948e98d5e1ac457c8bc3022e344a454c6af0d6225a4454811711d126364c68b79156143ce168825906fd43be1ae83be9af71abc1d18d7a87a30f4498850ed874a0de25a4c01d169143a602a80b2a1c303c40f050d7885246e2577c57915dd35d66ba8034a1a31ab42f5848d0c823bd2864c8652679431e369815b0a89431637886f505293ef62bd8fbca18722142b990c180ba148a85ec3a705ae0de243cc50310f142ae25d90aaa17715ec2944d4789ca351a85ac08f056a1ff2859c70515952e3634c8b8c918312b446050b181be01b2857c2b504e942b62bc852a93ab03d42db48fd93aa236410388fca1570aec33250a9805e04f27ddd10b084a3eea850c02d0805025e01c8096a13b1c0c55c509b8e0642663848ac88f631ec445b40fd81fa053a849c27b058142462f18fcea10b4b0c32a50818a6e157a83fc3c7094a104283ec10b02cd41ce56590718e0a2b1a835c0951451419e00d9066857f079c13c82bea0cf00c42015065853a0b2282bc7c90e7936b608381609b1f) (ReplayFast.packedGroup 6 0x353c2f383ab038a1804018919d1e5f1294988902c9a9f19a40b94b39a05a06441ba83ab8756408a32ec4a5205911a60b98323020e40740e280850c020ddc24f8173020e40740e280850c020c8c1bb80290046126c8ec4323804600a406e91ad01b612d48174173820e40740799021004600a481a817301ba46b406d902f096612c4819902d0ace467c775832308d105ce81a8107203a07140799021010a18042569335265a05cc29685f105ff413420b417381e64084083901d010a071425685f102e61974813417381e640842f88107203a021430081c5266a0fac99682ff02ca05cc8af8b391f210bfe07990210be2041c80e80850c02071417f47fd83b616821d5c2751e5e09ba079c0f3065640a40ae8107203a008c01483ab01ba46b406d902f096212d4259902d206a40cc2b38701233e353a1d5c107203a03cc1959029038a0c34042860123a240d43fe902f093e244c13681c50c0200bc3bd83ab20460dc485747fd820e4074079830d065640a48e89035004600a43fe51d1838a02143008023005212b4489826d16ca47448ecce5d01b5474681781c50c0212cc990903296cb09148ba8f9081e73834707810b021200bc11c85ff206a041c80e860101e609147c891c116ca071c81984b3238745d481751c181ca40928d8c37104e92d967068e0f0bfe09147c89035095a02148d840f381e63834707810b021200bc11c85ff16ca40d28d8c7cb25c52d96014802301b645d472e47cb807a1dba3a4c03d16c91806300903505464092300d1c1053603dc0178601096a12ec25c902f206640b43a48239061a459c3e5901b0a7239ac91d89fa8f9700bc8e0829b0e9208e47078e0d020e042c198832b20521f2c8d847498bf64702300c29b005e180413a9023053a4092300c0290536008c8e080310036383c70682ed0e9219a42ffc5ff0c011d260188371053603dc085810f0a1e406c988901d205a19a42f387490b4640ca8e0d021053e40928d8c2a7204546be3be92d30fc21ca4208800700e146b60738ddaa357106c61c517d83fa09d2773c0e51bb7000c7c84851853a4d823e2c0e526791de612190268edf08fc80f444f920e40aa191c7c50fb9097e121902082f315cc2944155848a08fc2fd8f91203e1fac0a8c2b90ccd005624e83c5088d000e0019029048a05548104003a062093481382450496408480f81e5002a409414f828b0efa1f840bc90350576054442880f100063cac80d902b02de0352116c27705850556125901f049a409c773871f0f2a1de498f9025061e0aac0bc903502aa408c15a808f01e2018c85a902f0fbe036a0aac24b203e09e416182c1016e113a00ad01f061a03c481090270626406c6ed832302de407400d80f702ca01fc06a825f010a14b420c902b205e012c24f83c30ede0052007c1c90632055499a831f0e3e003c11641558012002c0aa51738ce203a414d82b7056640848119191203e1c6c92291a298270cac0b3810918252b3e567806c95f30a7413c90c893c71fac7c84767856e383c706802f021a1d9c35489e30d9e08e23b3c02f011a0adc03385ff047215244fc8b9087934b9c1e4830d0656054c80d43c98bf61d120e7d03302b603145338e5d039e076c21190310b4e14c457c87ef1e56103c3d783c90ece157a8b8c087054e4cd2062c065061a126c0b78f912062412c25284ad018a40b481a902101220ae406d504b893e3972062c0b9018a126c21284a5095a40b481a809101b60ad481181eb1e3f089c567807293970f344e54e3f80ce383c706933d00d6407c01b81ef007e00d41e6902a9363092c80f47df83ca0a7c07484bb097240cc8168089093e459c8d687df265a1c9499a82270396071c186901b1bb640723f5d167204a03a401e806d0e52299c8ba9035097612e4819902d233e27ea0a8c4ab22fa40ca079c2451f21000e14f83132096079414590350fd61de43be92d324721f8439489b102a2054c80e8011000602dc0e481cb011a103c03590292066459c7c882bb01e640ba0bcc64722e238fc80d90251e3e05e481391ab20970a8c25685f1062608ac3bc877d24721f8482581509e3f03c406a902b07863c7c12f9173205d3c7e07880d5205645c4028901f235617e42f887df0e4a3c7a71fd03522e203c40b780d5205646bc817824b04be407c00d8245064640948108e3f061a17e4992828aa35f409481a80f102de035481583c322e545c6078852d12de406c0b7917101aa0f0c815517182de058400d825f22e240ba8d6c3c7094a27ec2088851206a17c48d5c2452041214629691ab12de214480d496f8a6e40c2428c0f102de05846d6816512de006c80e830d05760ad415c825f204a40a48119021205e03a40f58850a35712ec8cf9032a353039c0365173a2e245ca8d1c2790589467e298903087a312dc1e8519d810e4d4a8ccc5f1095a4cb438f84112327004c0125191a2fe092c7c8517f81d20ab421188c0a2fb129424f902d205e02440795179a436406a8bbce0d22ee40a40e281c9203a406c683810713924a3a8bbce0f1c1a27128b9d1731f2145d68129173854603a421188c1204219c411f901f007a42640365171848a092c810901f107e459e2109030a2c7458c0af801b20621084212902f04be3e428b1d15902de3e428afc17322bb3e448acc4252061454e2c98107203a)) (q (ReplayFast.packedGroup 6 0x8c81080f32046023c85a8c6f04c6406c061819a81e703d425a800d26ca3dfc186901b02ce31bc29680f3081d043e08784bf1cb9043e81390250cee12d481882ff0622036c0479023021e008c8104311a062018c0328f9102f6109443f410fa04e40c417f8ee70cee12d408792d30e520bb600182ec85ff3b9c14d82bb056a0ae4814902320420c3c9b2871f25a61e5439482c104f2407c12582ed9f220996212807284c7018c0328f9104ca406a0fbc77f03ee0bb481141f7895240940fb808f056e022477382630e8a0cac80d8809038640741c3827484c70adc0338a671c1e38342f385f70bfa0f1c20b84110a5a304c80d882f2066459c13142ed8c5a4094130876e84bf14b499b410f8e36179c33340f381221972011c5fb0ccd0036006800f8956127c819920d205d00360118029001a40cc007810f206a12ec06d8e5d001e0034819825f0006459c7c880f3021b1f84399807281e704348109167021e40d40069033204a000c7c889310bce03cc80d860106ea003c12f83231ec60724814832f0cea12ec01889fb081e40b41e18453205611dc8bb410fa04a0434810800d2066003c01180290006380c7c8917f205d003e1ba810d204203cc80d86010756043c81a85f1001e40a41599025204645cc38d902f0efa1f8477585f9205a1144815410f86ea043481080f32036180407b82bb056a40a481181c9063230fa086c0f3203625bc08690251dce03cc80d82b7205207241589023010e180417f410d801a40cc176901d021e0434079901b0c0203dc0118029005e383c706825f06ea0c4481a85ff064612ec11c80db061a0c7c0e490290ece077c2d0431196ca0c421bac0f312de406a188c00d2066008c01482639c0640ba12fc023005203748d680db096640ba006c3ab05da4074006825f061a00bc1319021056e08e47068e0f021e04342ff8e252046021c81a85e701e6406c0e5860100464e0c5b287e1205e20bc603902c84bf098c810800d01e6406c0e5853905da407430080f707560c7c0439023070e2402006c3ab2052097c07b80f320360c44735875d0fc24bfc1319021039614e4176901d021a1804017831f22e2003481184170562179c1918239206a3ac4380899884bf098c12f431184c60c44810426384c64092191c03106e9098e77380f32036072c29c86010062098c2f8903506460dd6044902d09724c42191c0f3203618040e5853905ff03dc0c2426384c6413c20b42ed81e6406c300808503860c8c81090250eca3b9c2f382ed206614e425593830fc20bfa176c029204a17d40118ee706ee036c8258725205200a481285f500463b9c1bb80db01e605f4018801b06ea0c341db82ed08c91c968128323204203cc80d83190e490dde1bb903501e6406c0e180850c02126c25c84bb096a4e0c8169033205e1f84489476586ee40d4079901b0386021430090251dce1de49c187e10eca12e425d84b5205a40cc8178913878e14e48b3840e8ecb0ddc81a90250bea00a401187648ef340942fa8377206a008c014849b0ecb27e406d4375a04a3b9c1ba47258bea3b9c1ba80230052126c24f91d88beb3b9c1bb903506464084079817d1ac6406c06c82bb20520c641ba84ab20663eb42d14377875612b4191902101e6406c0e180850c02244c392902506ee00947c8800525c50c8e1d5817d0bea1d94079901b06460adc81482bf06e90c8e04280f32036070c300817d0bea1d9407b802f04720c34191476581e6008c014802f093612b4255903520660ae411c80db05d21196088850f08c917d61d580f32036070c04286010bf640d412284ad08d308fc7c88809203e1ca499e437581e6406c04281c301ee1804191c96f063d0c46079901b057f0c443bc419186322eca083c319044d03ce0798323206a0ae48108191056a408c81282bb20524d941879027020e40741ba8ee704920afc80f419181e6041c80e90251dce064406c80850c0200c438f8f2f26690c8e81283232042041c80e80f3056e40a4158902306ea3b9c15f876e86ef3b9c2f88f4513610c8e2568ee71bb60644083901d010a180499a91592331064607980cd020e40743008023005202dc0e381c5206640a45c88003056e40d47c8902102e7456446040f382e640d401480230322036c07990210c0203740018e5d22ce23047c84173832205cc814810b0212383c70685f51841064659c902f01e640841d583232046126c0b99029020e4074042860101ee11a481a84bb097240cc81681c706ee244c3b2872503222cb49b2446983d6126c083901d0c0200942f8877d233a1f840e3846920660f1c25b902c96730eac19190230936033c0b9902901e64084083901d0c0200a461184b3206a40cc2f881c723390eae00191c11f210c8e24d80f32042041c80e86010646071c81984bb0966000c81a902f1f2217c48b388c28647126c0799021020e4074042860106ee244c99a87650e4a4cb41919035075612c481785f1232611a624d916708210eae083901d010a180424d80f320420ddc3b28323206a4cd499680cf01ee006c017902d04ea0dc40c89033096640bc2f883c7272e10447c8841922c6055c03f432381ee00bc25d84b9206640b48d8819082e7041c80e810901ee00bc1d2817308d21d9419184bb09722ce4819432382e60c8c083901d074a03cc8108109005e) (q (ReplayFast.packedGroup 6 0x4b9c5338083039612ac4d4853925c600440a98225082d1c9625685f110891a264678b0d1505199e2bc8522889f113c81c903a8cc7151407f89d68cbb0b4417c4631849e188e15b82388c030e641b083050d361b822ffc3b105ca3a222fec04507ca415c04c45f991ee17522fac20710561e7429dca310ba911de36b8f1488d3066c2e79267003a04f2232c5bb0d861a22227c093207243e413f9102882b0074017813e88270c045b443c994222a1c08b8a3a875703b405840b98fb21cac20780b900d90de607d89d886ef107c1b24375894e38d21b2cdef13f50cc61f18d8286530414724431f8c6231d41bc430f86ca3a8a17fc05518ed0bb60808194857f03b415cc055015909963858d008477242c6d542298c7647fa113c63d117d07de1fd8656839f0e6475a41b187320c0c02d8fa8835b0d2c1df419b8062007c09e4191812212dc06d418d8de60efa0bec4df244505ce2c18d6882ab35bc6a58d8a82a305445578a8d0a962a6a0a8c1510c462a0a0a8c5591191053630d8f14821b020c14e827b261903ce168820721e60964337819f05f103762838aee81971ac474740c587e642b2061ca4d1f6d03061d08e6e80cf1d3c08d402382fa3962010c643122d003e23d85a8801b04040d8400b8ace0632004c3991f51000e0019025054240a414e9023054640d414f90210182043439483c9032240c2001c00f00ce008c010901b03864074004800b2042409406e80031f220034061902315f21dba061c1d51dc5008e004800b2042008c03380dd000611a2011c00d010e0214811901d070e4a3a005c009021a1ca496992e70042406c033800d077607548138f7f173e008a004c06701ba000c7c88021203640a40e480091f164082004c0031f221f2c010901b205207240018f9100ce037497190290042406c03380cb001a021c04480090016408c81680c3203e07c4605902b018a1ca497392d3020e408411d814d204d031603380031f223b7472e40c3804240a403380dd00063e4406180f32041030e81480031f220024010901b0392019c06e82bf0e91008681280c320420a7c062852d021a1ca453392d305fe054401082290026104a0a8c0c50a5a04343948a6705fe40940619021053e019c969800d205e127c2078013044e0c340ec815e821b000c7c8806701ba099481840c3818a019c06e80c900063e44006810d02be1b4c19480c30e5238fa061d025021a00340af8329018a1b4c2968e0f1c1a05442f385f701861aa429d903282a308fc80f903100063e4401e806702a240d40aa8e5c821b019c06e80031f220434394933d0edd043653380c502b614b4086903300063e44812806701ba030c2f3823f0e8a066c80f40c38956299c03380031f22030c20a410d818a14b403380cd1c1e383429d853d250a39748b38239093e179c20a40c580ce037406480031f2200340b38161018a408419883291c7e1ca40e78067019e1ff2062c00d02ce058403380dd019e000c7c880c5004240bc21181db00e61ca42d081ce818b409414f80031f2200340b38161018a019c06e88c30187108c72e40218be20082033c0c3205e019c010c0212069019e0018f91204a019c810829f1dce05ca061d02500ce408414f80031f223b9c8bf810d0846127c81a88c30bce030c811808f056a036c032901b035a2dac044886f205a189c46f41ad839206b481440c380ce40840018f91204a0a7c24f8ee70846230c2f3917f206a04340618c21205106b615d800d1c1e38340e181cb203a40cc046832f01b619d40d686f7035e0652061c067204207ac043849f00063e442119025053e3b9c5b580031f22108c812806720420a7c7738f1f0392406c0339021061a0c3c176406780063e4403382b9206a030c8e1415580063e448a482628187055406184512059055603382b120460a6c81280031f2240ac01f841f1dce000c7c8823f00da407c398827910c5019e0338155205e4c0c81680c382aa40bc03381f7206612cc6c29023004240d43168021206a12cc81280031f224564061876e83ef000c7c89159094a02240aa902f204a3b9c0018f91004240d415181f70f962d1a0fbc0031f22073481481f714790556812823f203e000c7c8803d04c61cc49779175206a3b9c0aa866b06460c7c8114323853a468a18fc06700063e443f58d84862310c423784f485ff000c8ae42eda2a6409a131c4232351098601e8ace821b4084086901f04c240d48bf8dda821b46b48c89035097212ec816903322ce000c8cf8f91021a27ea130c7df13c5066e57c902282a3109411f901f03361ca45338425047e407c0cd873125de03740678261032240a481282a110ce0542130c425047e407c0cd87330fa20084817849f13f6103c81683c1019e033433180dd019e19ac266845b08a5066e01e80dd00d90646006852d0a6e406c087c32b02cd03ce80d81c922f1030e01e82a31dce230403690210e52019c3bf82a304c223048118d852041008681280210185008e8118ee3203900868188ee70cee12d401082ed20461ca407990210572008a079c00d25a64d9418685930322406a010c0031f2203d419f8677096a023c15a90b518de008480d90310a6e01cc3f389fb205a237c2f38451089d030e8128ee70cee12d4813810f083210dc2188f91206240ac03983c305fe1ca453392d301ea) (ReplayFast.packedGroup 6 0x6823dccae919561ee465f481383ba29c23dcc2d70d820604280920f0f72204c2de8cda9e5f3c7c67181d717fd3c9e94e81e09e3f1c0c78f45418a0e15044424f1fa5ae07745394eeb873243ba658c70325ad16162c385850b1632c211ac235076d3b9e3838cc69bb740444d54289851202a46ed4ee386ba2eaa065c57501951c9e76887269d63096475849a784b2269a75ac2cf1ef13ac621e850303023d242b84ea78a0e1b1a747c6a7111d3a2e71f85249d131bc414c4ddb8af614942858dda9cf70b446cc4e359c6a39ec22f845d210d39ee8e28463211138d684591cb08c2471a6edd28f03810a262bd85250a56142c284928f0512100a503c3a31bb510565178a0686131054184406580ca38d269ec1df01b51a162ec86850ecd005e00b8d3c9303005c4c04d67802e359a35fc0170d7d343e00b8d0e919f005c4674a81802e2a022f4c0170bd1034600b80d08557005c1554191802e0642194c0170651172e00b85ca8d8f005c3634e79802e4c0a4e5c0171395302e00b8c0a9253005c4944e6f802e39ea735c0171f790e2600b83889813005c6044e5d802e3fc2090c017024133ee00b8cfa8767005c1d94127802e049a5fdc01717f50d5600b835497a7005c5e948f5802e23d20d1c0170345277600b89dc9c43005c7104e03802e380a5c8c0171721036e00b80da9c93005c8fb4035802e00d271fc01723e128be08b8a2e9c730b7c1b18ea28197190c0654ae387c62b8a482c9050cf50c7e12c831e9c6b440466f40658e1201924aec64312b9383e1ce8ea69c1b1e9423245f9840e045c93a880710161fdc3d285f8929715d4272863b13121134076894b02da007c8fc4e0b80b2252a6edc64301520a5a6e6c181012a410a1cbccab072e333244ac0171129371e1f7866694470afc0d9813d14460502603c539180d304600b8135182127d607f816091370f0c1f2483f878620fa44bc63f0aea3a6a448c63b1625030609c80c10d4e1492441c63b1d35005e44880170e1a1c1c4fa8625110622460ee88910c4a226c0ee889691371c0c44d489183ba2242422c3df0b7621126e0d2d30e5224ea6c7c49f081d224644887051135360e1d180a90c860a6205bc0b700d9247e40385bb123d35d609c83a1217632be35383068d8714dc8c545d389fe1b0c2dd83df0ba5200631e80ca8513017440040f3905220cc526878f0f4a03ca032c70b198d018e1cc813306be49fc031888d0511018e031806502f50a2609981cf05121a9c29285790de20d7c171888b0d36207c1cc927f1aea32bc6c18f149b1708fc70c4d85856628ea6c1c3bf03b2092c0bd81670a7e2f245c8867a9af71c0c63f4caf8fce04841f68cae9aeb0b841444ba18e062e8215ec0eb1b7615d415e4d67811a036a6a7c0950005002e005910a8ecf1d9c08b8a3c9a8f1c2c6c9400ba37246fc8dd91bd2286117400546bf8da615147c7869f0d4e1afa69ed1f10a511afe35f8d74922702144894d0f8bd2149a1f4c51500920fa265ec7030e12343a657d1f11f9931de8ea8671236531d6321817c98e701040cf8e3889a3128c33884d098df22cc7ef85e4987f122c70e4c2389de19ea60fd1f31b4e359c2a58d3c982b153c5454c138972114a603c9e31c1637424c0c08f1301215e0428856870b0e147934931884624c25f9d16120be09ec8b246fb8df6365a5a9c5850b0632e2589c6af16252c962ad855916a528fe00190cd04f64352509ca13022e28fa590cb250e0a2c825f8c53713f52fbe02b88fe976748ec07e4bab873e085c185474995ee29c2326c64d0e91123e1f18c7318a905b624a816d091d2dae054864310092d565b285bb16a92d962dd890c9507142c5414b3995de1a8c7454b2d81c20612586c019214128d6018801f028904460ae811092e3060474e926b12e103460688bd314692a061068219006928d636992d9223528b65408117146928165028a2c95f3141c4474acf951a285408b8a40940b281408b8a529507029c09e4a7592020a3a470c51d11c2197251ec8e105f128ee34d86930d421a9c8be4a318e161c246ab4a118e1a34324f6c7071ad5196e4858d8c8bd3048c0988034855703d42f441078556041a254c4a90cb50c4625883108753128c1d44445894a111200ac45d0029278e24f91aa93b315e453a420ba59a082a095c363025527560b58d8e939318ec6a349bb807242c24dcc5311ee11a3636b868c936318f44d542bf83660afa4ccc1a905d925be28390c2924303bc88b49178ae614aa224c6d30891244e2558c1e8d6b0ba460a468d8d6a1a322e6c2e70b9923e631d89ba8b0f32bc6608587197523de0768e1c88ab03b422a48cf80b649ea07ec1c301f9025e13d8096919301641e5847b0805230e15a8e508e4b0ab439248bf8d322482457cbab084a108420e900290ff15cc2db477d8b76153c3be486f8c7a35ea433c0b50c8627223bec77d24b9218e1d188f88fcf04c41fb85268f971f2c3f38bee908b1df44d1482f87da148a332c4bb0cc91ff611b86328fd71b2440f47e78e0a2fca3efc64313d91f2e73c862517e11dfe35788ae8efb247c40347798c820e6c65e476f93aa13d42db4767822e14722eac5d5137219723b2d1a7211e09ec8da464d8c9a37043288dc68c9b192c3268dbc8e9337146e686491b950896041931882a7037c01c806b0e52)))) (q (q (ReplayFast.packedGroup 6 0x58c37086c916160ef412584fb170e443c29b8a6489f713ec2128ffc89f7192c52b86510a9a357a187c4fb0e4e0d7430284fb061e18240c3c1871519181656384fb89f629e430244fb89f618120c3c87509fe061c50fc705157121d63828a9c89f7184c30f836109f621b43de8a1f074f21d454e8a1d14920e9c52a4a1f89f60c7e1b0886d0f7a2a3c5238a53074e0b5c18f4a1d952a287c5248a550b821924814487589fe061c559431f86c2184c4368a87143a1704324831e8c0b29bc54c8a8b09fe187c0c38ab4825f07740978f1489831304686412f86be0e6440f87eb0d360ef41838175025e18148ea8ffd16e21094544412f8fd60ef4386812e8b17120c2408b44825f0e641af8601103e1a6c1838175025e1fac2c58ce119522e1c43a91d48b170d7c2c581d9042e08fc05582ac8b17155c2a88d16855b47547fc91b32316423415680e52132319a0aacd571b52162c0aa41739a9605cc0aa4a898e0a332a4c9c42308363fca48dca590b4109ae3e5891b04d52476182830700b6489248dc62905b10c3e3268e1284d709ac18782d900c625ac0ee8915922a32cc653854b1989245648a89930a9a355248ac91d1a490c3e18782d88f074724125841f1ff10c3e1cc835f103e1a6c183812f0c020764187823f0496083c05591b3122a462c7fc908d0f06246c8d244c9899235546928d9113470f7c69089a284d709ac561839906c249f43008f030dc22a2434a869b1a56337618383a1077e07840668e5113321982135c26b05b121ee74788ba84d709ac56047b99b421c1c6e4426b84d60d8437086c9077a1ee491f8cd290db0e64771856d042e21ec627426b86c20e643008f410dc21a6c3648307077a4754695826b10da3372695c39906c21b8434d83070d32180493e8573111e04a474d85e3111a0e841078d2b07de1912135c05b027e00c430f824b080a09aa6a8c705158913ee1b083990606002416e86cd16be03fc77c448f8b76123a109ce6f17a61d8a02bc4891d720fe42bc863f1aa2201402b8017042602ac06780ef262213ea5f3c07d09be10e241dc82b1076243c5f3896c95671034559444d89ca11344c44ced8b7233b23bec3df0ef939762bc86af0fbd0a5e047808b052d339e283866699cb023c04582948de71bd43798f069417339c2a98ce485d70e54175826914130bb4921454f9412153c50546818a26243a17ac2f50d021b7a1a6d1f9013900861a68cfb0041284e5098a8a9c270ef48ea4d858d3640aa607c63d181d31ce3a2824e981f0a4414c874520212d5e06c8b5683ef1a9c0fb4c0981c631ca268c0e909a1025e06f809697572e8470940c18af603021c1c3831b09276628489d8889300c4224410d81c204325afc2dd22a12d5e0698c08964b0e4c72e4377807e0dda553caa7157928ee07290c8918303b4868455d855a23021c6c55d16ad0e261c6838884d709ac7fc455d981e2c942ae8b5e8cc71b3c33141639fea058c1718e9887430d745d5813b0ada28ec1d04227814e089a81aca530a9e295271cc555152d0d8e31e877e85b70d8c5d58e39042e0b6c4808175049d21ee02a804f14ea093a1d0cee306ba085c1d0813b10f629d407680ac873f190c10b839f1756360c62780a7053128ee10b82db120221ee7518217049e286403f887b019a28ea417c709105d40ce307902ca063156c547502f8e06351a62bc3df07ba315a816d09b153f077423b43a187422a7a695cc7711ea0c2a0fbc2e118ee07dc5fd412186c62fec0904d1586ba0e64353850b0a12225260ace3f11150486090802f1129073e10e812f039d20be60a8a9889330fcc24c476d9c7e1db409e803507da005a3b6c525105e17a237dc76d0df515662ac85531a2929de695855914ed3c6600e820d1e3113a61cd863d09d20dca412c2ed10490e161c28147060d304631c86ad24c92916608821d041e2912815c6a705c6275a6a4cc310ab23062608c3a11a920c2c09a8bfa948b0e846088bfb060d256e4ad8a4486130b84184502985ae0c7a4d3c2d7134d409e2748290a04b03b414a5023910a066c6b850218c862c4a80fc3f105c231da753c6af1d4d40760a080028a330b4428c4be18e061c2c618476785a21d9a31bc63717c1406e0ec83b2a007143c6c44fcd8a163f327f8c6d71e793f7e12c8181227d2ab65568a8a9f9b088410880349f7b033406c84f69f6f03d427b4fad897616da7d4c20b00dd33be2ac854f19dd21568529015223a21548ab4d2b9a56154c68d4d898da63622274cd450529136627484d901b52a9e543854f15292a1655385591509049e1f681269f230e4451b4f8b931a43c237dc6fb1ad90ce6249833286430c8419c4f719c7e1aa27a4c6af0d521b9c2924f45809e14a2797c05505310c8616e832102c203fc1834c77827631da1fdc57907f6149429183ef0bd10fee2bc85091c7e17a41fd852a9e3f43042924d7192de100c57c4d47953a153c547433785ca0ec419b8dae86970d2c7e54c77825200d2606c2e91ae12ffe38492fa939b0ec41a889cc947b1c246a346b58d6a30a228cc4ff022e28f428c46c78a1a1b1a3dec2df0722493c1ae821d104a349c080813e8f7331dc8e7456d85be0d7475141a19e3e338c6068f2f17fe2ba46298ce3199a1ee465f82d7074e060490787bd0ed6068465b858b0a0615b20d0c8850226) (q (ReplayFast.packedGroup 6 0x22ec353866709e2148c37886a50bca1d1c1818587915e0682032c23f00ca0e64090820f043a018c0f080c9061e00c40b085870aa21d04448923f109a0e8405986788c0b167445783d523d21c948cd45878c4a019603286050b0d019609080630c2615443648065043a08fc190888d043e07dc83383a10166058c33cc1950b3a12f2032c1210c261b2403245518aa21d2210ac21507e20c3a1d0c12100c60e82302c60502410c3e5fd830e8b5b32bc294455195ee15422c8c5732481161e10f862a8b0b1c1468b4065915e019225ec4bd07aa474c88e919b0626215225ec26b097a108c7e88fa71fde3f0c80a80e1053e244a25ed1bd201e44648aa91e5053e381c48943099fb641b47038c5c830f108c8c441538b22401a090c399030e04841ae889482430e640a9818706120c0c090835d0853183c31842ad80ba10120c3c153108e0d740a98121042e189451c874104060e6435882ef030e0efc92a835f0c36183c10e823f0f7a0e1425e863b0cea0eac2148009055a0682214c3ff022622bc2148a6c897b0e6409083bf02a61ef430d8a390e8219ec74d82bb097a00241db44bd827e00c420288af13f2209c5da83a686bf19e41af442994d62994531907714c10d7e909885e85b7435c8de415386be0e640a9824b0b59054e1af81210732183c2c38153060622ec149c2e10c61054e090862503ba054c0e7ccb118a1054e4cc812109260bf40e7839903b2085c0558ffb24aa08fc31281dd11b6186c1af866b05de12f415682bb04d61984714830d1836054c2c28ff882a7381c149910d02a64232149c2db05260a7c884891322790ab6335867b055a18ec1ff84290f721ecc1898e31223110a62148fdc897b1d041af83990d622dcc25e848107fd161e93f8586897b19ac1778677055a04be25e812f0f733f0c1898584825f37ac14f812f0072294a214d1950852465a3d9c29306861e5c3978c6720ea10a483c44c9884a10847ed44bd8f663f7216dcfef221646fc0a9908284d73f742119196825f0394164934900d50486090812f097a0b62090c121025e180416c4121824204bc6a88ac08243087c11a8203025e04846d88d651a72268c66d412185de04bc10f823504d60d243cb872f0f5a1e541ae81dd122a085c10e820302421fac0ec83bd0156291c16d8c670f72132485145879cd205ea097c12f0b0e426a436c7090e062e623d9c41f23291eae06681e08d67296494e84f88b5b05d4185458b9a8644348e9908d239e301c8e44587953e04ba2c2c34305261ea47dc89231f910c7e072829f05821e541f5871f26d108d636b90330c55061e1cc816305ba2472097c31f0b0a04bc3048a711536103455e412f825e0cfc1cc818706161614627804f18f20c7c3a3862b049e08d41df4187863e04bc19f821f047e085c31585850f7a28e4190818703410c861cc82dd0da20c8419a4187830e2b1a190c2dd0da20c822c2c31f0a27077478a44cf972e13363868b7e87ab16142c38b5319950e9e6568ccf193e34a466043759fce405c316900c863f12f418f812f067e0dd45558121873207740e784f119a61b8406984b10d321a5434b81210b160f521bac31f025e0dd455582db85de073c0ec83490f2e1cbc0398e07015a0b6c0554375863e180411f8aab0c02085c1cc812f067e0efc92a86e10d360c1c7c3831f043a0d3c44686130c3e0ef417781dd02420d243d587a90f661eb4959878b14ce4b9c3e88795148e20941e08113067e124c1df86b30d2e1a641de8dd5076e246c1cf829b06ea0f5421d83a7099a374402284cf08c6326c3828c9e899f0f0422d8c0507ca0f9c28985bd134e16b462644cd9f7e14dc6c743a79fda3f94070909286eb0ffc1e5845b099e127c07184cb099a169c4439018863f0e64097833f06ea077430f861305de21b43de834f0c021b840b1821d049634fc34d83bd077e0c1c1d28a59027e0edc01880f7053610144578757262229246f580e5067e21b43de861f0c260bbc1a487ad0f2a0b2450e831f0a9a0e9a524ca4906921ea4973841d1f8610744d4901494933f8c804862d200118c631883be903f082c1df4375825e0cfc1cc8375069e21b4524437586ea0e640e784bd069e207c44686990d2e04844578cd309620f52529c03f212d0e7e7c98f99173e3e521bac61f025e0cfc1cc83ff06ea0e7c1a78a498f7a3c9c1df43758c26187c1ff812f067e0e6417781cf05b60d2420287ab0f521ecc3d6879707964c7496987d10f2a1cbc1ba881f0c021a5412583bd077e49542c58737884a1084267d013201618b47f2437586ea12f6125860086eb187c0e7840507960e640ec83ff05b602ac309833f06ea120440f86010d3648c411f83bd060e12f41238a47244e2774633904120de3dfc83d43758c3e073c20283cb07820e640ec83ff08b6133c241921f168a1d0c961865506ea1cda267c1d90c3e0ffc16d81cf0156116c30983bd148e319c85390a3099e420a523d00f1fde1e2480b49939daa01fc09d830a912b48f418548758b5e3fe2393c9931ece3fda2a8caaf0aa22a6a364c4f103ee032406984f883ef15e41cc8d150cce14941f7812903ee2252325c42520a518160318361069e180437086950d3634ac031839919b905ce3868d5a82ab05cc0aa44fb9aae1c1c6b4430f98ee0c1a097c12f061e28e41a7860106c2) (ReplayFast.packedGroup 6 0x4960948fa502520194031835d1f960b740d886b1024a3c0c3698bfd0192034c27c88af0cf1049609481b105ba0194031835d00120494107412980c6075c1ae806302521a841cc8307025706cc40f4129911a04a4031812b0252018c1ae8065148a3a8c018850d0d36275a094c06500c604a40e88d85252504a60948063016a18941cc835d00c604a40e882db00ca0684185839900c61ac409c81b711062dcc1ff88ae8253018c1cc835d02520c1c09a81250b5a0194107cf030d6218ac3638a448253018c0e882e30d361a9c4eb806482430e9c3838cbb1946330c6948c9881b30f741ef8b5a80c70e641ae80630d420c1410b839906ba018c35082df060d018e031835d00ca0e6406c830305ba0774094820f0c3a04842b9891c841f1ac411486d305ba0c3c57c83cd1ae104a606c80650da60d740318129073207740ff900316bd04a61cc806503ba0c0c36982dd1e061ac40ae891d0a0e2be43b181f51396177c11a89fe824318742d8854681b30e641ae806303ba077c10782ed077e1ac411480650612080c6a2821f042e04a41af80d9076616642a087bc81b30e64031835d03ba0b6c03283bf1e060bbc1c283b703420aec45783d707fe150406c85810e062ae453e8a5f154a285c0908ac4841f0b8410b806306ba01941cc81dd05b6083c185c3070d4e2ea2107c0630b5a0b8402d839906ba077416d80651e06087c1078329126e18aa184c8bb0d361a9c1cc82fd06150b861ae839906120c2a16fcf87103d018e1ae806307321a841838305042e3e1c1058eea80c70d740328f0300ca0b7c16e81b100120c0c031835d07323c54448922705c10bb61cc839312a221da16fc0631e2a0d7403283991dd60b7c693831305d90b7e31d82df1c5233d42cf431394b2167a187c91d1df1018e1ae80631e060192031c0631e290c2603288bb0d4e1a6c17ec58d0a89018e312806285db0b7c53f830685bf16342a341ef8d9e172c301406386ba01940f7806306060b740ad82e080c70e641ae81ef00c60efc16f83b714b20aec426867b0c720ffc1ae81ef05be0e641df8a59109a0edc15d867b0c72161a16fc39903b20efc032839305be406c69387470b1a0bb42a384bb09c22092176cbc90a8d07be1ae923f00ca07bc181800903620b7417092270a0e3472170c6d31df107be1cc835d077e1eac0f783b685b71634730815e83df0d743a38d270ada083c0f7429385260b6c215842d236d0b6e7f684271fd50a4e16d8fee84d72ad41ef8a8a843b19a433d4215a1d639cc8714163943628a2060c031080901960b1835d018201941cc830b03a2211a0b1d23d0183085430f8065042a0d840eb81d107321b8434d830702721a241a781630c020304358823f077e06a40d9821d10ce1acc48d84bc843b08541b086e10d2a180406083990d360c1c03281b70d620efc4e282170c890856060819700c904be66f8c9d098e3322060c12f00ca03041cc83610dc2185c34a869b1c1e0c1c09c83fe818304bc0328399043a186c135813901820854292426b80ca186c09781d114720ffc3a08882843b04bc032857b0afa186c1ff41af85560efa097c39906ba04bc0328d7503a2075c34487411d3619d43588b73100230440d7862500ca35d40eb88af016a1a240d0830d0012049449e88f5047e0f0430241af87320c0c1ae924f0c1e0a4a097c61b043a01942bd857703a21a2433582ef06ba3bac312823f042e083c0db81bb035e262c693816303421d7c0978782843b01941cc835d036e0c2a032c35d00c9085634f850900be224420141f78b5201bc966929f1a8907be16f839905da250a090c181131d01960908063073201940788992827736bc1d8810d9b5a0cca06cc0d90c9621d206cc0d906921ea43d692e70f2a0e7c523895b09920c4c7dd8fc10f123f1a06cc3490f521e5c973872f18ce108c81f8309173e4142032c12107320e84032857301b20c0c45d830b0b5a1a84170813b1d360c3c08683ef203e10a4322410d8242019443d80d9824201941d083990d6207bc06c85ad043a083c77581df1a2a0c3c055820b021a1894307888b05fa1b541e64187830e3f62094ceeb041e183c311410d80ca04841d080d90b5a345444740d983de19ac09080650742018c1cc86b105de0c3400481b105ba04a47c381f70a3e0d3c10a85e31692100c58680d918163bac0ef83cf12e6066424983b504161aa406d877f065a126c26e867517ae0d0c0868e391585043613583211fa23f9c7d38fef021a3f0a1a1c34506861b74325434384d60dd4190ce0706420d0c2d743458e6e09ac1ba8e0706420d142d743218f521eb4969879526ca43d48d042158c7611320fbc06502420b7403186b1111e1a6434f86a3047e1ad2086c1c3021907be1d08121073207bc02f83210b5a08541d083210b5a048403281ef00be15cc1cc820f03be07dc18780ad0c8a0f2c7d48e9a864307bc2f18121069e018c19041ef824201941d0888f03de34542d6c39310ed07be44786990dc21424351869f073215cc2d682fd025204ec03186b10d6a07bc91a85a30ede225c19040d984de09cc06680d9164919e64a3870912910c86315823f06410196032830311760b8433c8399085119e61cc812100ca22ec170830b02760e84181874710ee0c3c3508679203e14841f786451d3519e603286010242))) (q (ReplayFast.packedGroup 6 0x183c6cf446b88d615b2236cb491f9d11ae005820308d6183c61e8faf0f421fdc313886b0bb511ae7bc82cf0853077452843e38e060c24195c1dd14850c7611888a285ff10a414c428587c6146a132c181210905ee1678889063a044c4bf400b8016161c5d082650e0605ec00586d70e163c5431e89b10c4e181466582bf0c1e3ab46cf840d1ab50996005870304ca1c0c00582ff0dae3c5436b866b0e162f345c08207012a189c66583dd1be636e42368829106220cc26287d70fea1e3c3d2846b050a3d3c83287950f22183c38f87e51b3e4d9425486b7060905ee00586d702f63c52184c70b17b905ee00585870dae2eac00586270dae33ac005830905fe0da431384c31f221c0c2ef8207207a26c47ff80eb057e093c195817a8bbf1c0c36b870b179a22f45de876718fd130e00582ff02421c0c36b870b179a22f42a085f28613002c32d42ff8dae04845bb800b83ba002a170c207012a416a005d09b0c1e002c313870301b329cc55f840d1539034606890228017036400583030b0e0bfc30782e10c4e427418487030766123e5158a17151e17e455243098dba1c0c4fb8bc11776123c5f640d983ba0362068c5730da62be44b78ea107da04f4017802901fe0c24068844d8b3234f206cc0d921350fbe1a8903703be0ec41f79147049d0fbe075807f051e007467940d983ba161c84e858700160c0c06c82e10c1e0bfc313868d0e0619d43b788ec85c3189c81140d98b0e427400582ff06a20c0c170862701b10bfe1a8863d06e60e6c81b81df05db3c6431940d98b0e0ffc0a0870313ee0ecc85b90d90bbe081c06c8b4e85c3002c181882c856b045c1038d1f1be5002e0ee800b213500de0ee803680170774090800b006f1c0c27c400b8c1e161c1f78373073626c431381dd181e077431386d705fe19dc00581df130202b443f801b05d9002e17f8677056a191c5ca81dd0c4e28641cd863d04ee048433586df089a0afc0ef88f70e8226044a680ad0efe16dc00d803709860ca42c9800b05423ddc80690051f66403c7e890150ace0b8451787d2889b21743db879d10562184128863d0e062ae433c8f39171248743bf8c43163e3fa469d42ff83ba189c50c839b0c7a048436b84e11846137417f80ad0036007c22689dd09ba0e6c31e8c810efe16cc176c59305d911363a287410efe484c7c48e63089a3ba23d9c5251e3e148c833813c8f5b14246e3400b8a8e002a144c3a305111e5e0908adc8f1b01545114789893e24c239bc19d14090fbe09085870dae1cdc0ee87890242161c31383ee8edf20ac3b747898f1a161c31381210f122e823c6c5870c4e04840ee909d0f132e5436f885d10561c0c3b7c7890bea1dba3c4cbbb17da2d945d7473797561b5c381870b16ee2f845c087371b3d1dbe5c78b5916ca2d7233cc1210ede2fb21f7c3ef204619e23c1c50711cd1dbe0908bbb16ca3e8a3afc41f1ec91d3638189f68e93156c2f94737840e3ad2392d037247e03b44ee471189ba19ea36ac4e10c8e3ce2367c3e30bb51b2656d809517751b1e3848a128d67141c687467f9de2191233cc7030ceb2a742aa8a7286db140c1b64669945a2832325c70314ed0fc61fe83f10425181e2b98daf0e9a222c78f86068c470d4c31142e58e061b5c325410d85ca0e441d889730cbe043232dc7030271192e38489771e7a17cc59145a18b421c6425d867a8c73141c7508f1f0c7108763d5923f109a0872322c88512de141c31ccd89027918ce1d88cf28c47188c127462f86a2093a311c16f0c6518763858cb10aaa356a30bc59d23a6473c7fc842307a918161cd88f70531180e36b814c8c0310c42db45f3822e177e33f8cd90dbd16be32082988b5b04844bd45878c3640b22c1cc4706822fda2b6c1dd213515065ee8341186113e636b8710899312d47d644c78e161c245188555198d12f677d8db2890f2fd4633444d8be20f22214c2910572033413a43ef8e060eca1e7c0b113f224121d9d03114e50dbe2ad836e874f0f341c943a1805600b42e7439f954610f453d43998e1233f21cbcd031aee10f46d8439383ea35f21c5c70919190e1627891ce86eb060455143618c7a03341599027052a121c33d4349869233fa1afcd950e1a36d21aecad71a490d3e6b28da30a9634e21a4c54b19e10d165088cfe868715f45b543399aa6338a107c20f072d0ca633b88ae864302542364313887a1e3216fc2df1b610c3e4f488b7126a23644b1892b135d0b8e2dd850105c50c2e2dd82e2861300d419480ff0a85098e01e8262821b04341c54307886a148a182c5bb0be50bb62a38a3885c70f8c6f38c5485c32b945718ae685bf320c12c8b8484773294691892c841f083c11d8d3085b7255c73e8dbc84770f6c1ef8d02841f0f741ef8ce8825f47ac0974121841e077409042358c52087e3138f14842f4b446bc420f80c6189c0318629213641ca0dbc96d149618ba0d8c23f067106861de80a082731c2c55841359cee1c0c132412b8e0e3672094c707157d0486031862702410496485823b0cb6160c6b5412180c602fe3148f1480c70d740314065a2fa0a3a031c0630496018c1cc889480c7018c0eb812900c60d740048065073204aa032c1250c3604943128063025202fc1ae8fcb173606c416e80650da61ac45fe81250606080c0048399036e220c5b988af0241) (q (ReplayFast.packedGroup 6 0x119693e8ef10756167409288a71d062f3473b8975087a025484f84570b52283a1f7d27d1e2904be0978da70982337a1aac1fd052104ae0958dc486730ce46e2421d97f21f2c5f58ba306a90086010821d0e06227a10ec1dd1a32008609086dd08ca087401083ef0e06123c41643ef83ae0fba232c7031f22008410e83ef1456290c1038a5f05a21b6c84d81d70c8a2a745528503124e183c55f43fb846e3eaa1f7c70302720876090821c87ab33bc505421d83ba08721bdc05b0445087636e8703043a074401086d70e16342c5bb88bd112617e45c0421d8dba08721aac6510c21087638186d716ee3e44010903d03a20cfc0108ef10dae081c36d870b1e2a342c4498d5b18fe060428182d1258208742bc835507f644ac11885de86ab0e941bd87bf08ca12a210ec59d00163d6c680809520aa189c30783d516aa367a0f7c2e704622e720edc9b31135071e4fb870514250446287811082ff0e6c7e280da81a307642744021867e0c34090856d02fe0e6c01080d10cd618f40e381df03ae3e4481b867f02821b546ed820d049633cc813870313ee1be41148e4f1ba6391c3c38e4a838f18f41cd81212006076c0e9867f038e002c1488e15130226220e3c63d0736048410c823f04962e746ef81c702890346010817f0ada048436b85d1067e18ac2f3823703ba075c81b83b501a2190c2ba8ddb0432092c0f78141092e0d5438189f70df227147278dd31c8e1e2472f41ef8d5e22142c8924d04ad034619f9037076a075c0ef81dd02421b5c2e880d107de0ffc0a08d4503de0244069887309ea0854384895e83df086411b80db0b3215242e58a8103de3344620402182fe0cfc23b85a1043a00841b989b11b061c92010c63d206e0ed44a984d90cf61684307820d0432400c010923f1841087619f856d02fe11dc2d0863d1f22087436a8dda843b15b423b860f02fe0cfc2d09003206e0ed44a9863d0da62a04286821d03aa036c5ab89031c5219ea10ec63d0439168681b83b512a618f47c8839b02b6168426c867b1c52240c36a88be8b4307640e8863d05133c6432d417f82fe075c2d0856d0512426c30786d70edd0a262b6817f0ba20cfc3328f91206e0a2443781b32599199684d85a183a205fa0e3c6a10d262c6a0bfc56d0dae174419f839b0cf21d9c32185a10da2183c11b8ddb049605fc51c84970e8206241da847706aa15d42db86f70cca1a3c6c54189846e1b443fe8b6702c105fe32182371bb6092c3688605139a183c2f3830d0d5e1df42c89037258602847ba8189210a1cfc38e871519e642ac074849f0ee205fc0e387428efb15e432182371bb6183c4f587ad0da2181411b82191c7e2f4c5ba89f51f551686321839b02421b5c19f862b1f22254c81b83b509b211ac0a08a390e0627dc7318e65045216847c5446b8c8619ec4a9839b04ee408496092cd031227e436a8a191722421439f87430e3a1c540e3846a8ecf19e43b3860f21351d9e005824b047e19e42b686d70ba20cfc3158f91206e0ed419f90370c7a002c10682770ece077c67984e88ecf19ac57b85a1247e26344268e21233646fc80a91e5214a0a7c21180391eed19e62b686790ece077430784768ecf07741cd86d70ba218ac7c88fff076a1b543b3876f8e061c2c45e8cb11b3e1df46ad47678d76408236ac23f12020dca35dc69f04ae124c5ba467983ba1b5c005820d1e2a196e1cd8f910c7a3ffc0ec8cf3204d00b600c802d080a369224bc08f003200b40458091218a101424b4605805e0b9c1188c28824f049c73545f385222404127456d8c4e15b423b45df971a06c4292456d8c4e15b22acc12107e64a240628c7517ce2a0a1aec55906b9160e12490368a831a544e744f987ae245a235c29f1f410c2601b81d103ae196a01bc12106121c0c01b870b0a8100de01b830888531c242c143d187e6177a184c12106110cae26f83f310fe223c48b83d11f0e1242184c70308d61b5c214832b0612190c1cd84f90f3e3c5227cc46b0af21abc38588930dee31fc96185f31ae50c2619584290ece11ac18484f90f3e1c2438588e511a22df227cc76706120cac3b790fa86131c0c184832b88d610a42bc86af0ece1c0c19586430b221f7c30286d5059e19e435d84f88cf31c2433c44f99156080c35786430b2215e42de84f91e660dcc3d087810c8e094459483d70c211b5635786430b224b0c2bc87df18062b7c2f98c268c0b4b0c56d8ba517a217ce0c08655049a3a5a195c32b08521d9c381846b0e1217cc3cf8c4711a22e622f9c5f3059e366430245f3967e39ec601442988521d9c36b877f117a1c0c36a85f311251dfe41a842988520cac3b3870308d61b5c60c82cf1b321dfc5b14429865611ac3b3870308522b7c3c78709164613e40ee87a113ee2222214c7030be610a23c7cad511a22b7a195c70306551a06323883a8be70b3c35d85bd1fd217cc3d0879b0fee1a04390477f83ba27dc4448f3d09f21e823b7cd990e162cd23b3c70325461c0c0ee8ac48dab2b7c6a485f3183119e60ee8ac88c0b077451545df8736480444744f98736190c27286d4898b0da403e839b05221854639446b824211aa1b7c3df06dd0e66385839881e703cc791446b8e0611ac262834109f207745f044c5906a077427c446b8e06002c1f1846b0dae3c54101870b17c20b3c261cf790953) (ReplayFast.packedGroup 6 0x40da040c08f046e06241d8809724fa0d4401081d703be020450c8847247a01fc06a801b02c2066445f8179147212f2040c189012e075c1a8808f0da2181411b85e724fa008412780c304ee02047d588bf0eb2222c51c8ff923660c7c8c5408187620d440108dad09260584085888b1472453486e80810e6e060451640c386a2075c1d8802117de088c848801b00b605840cc88bf02f228e477d8080811f06241da809724fa0d4401081d703be036c061862b02da2864423923d00fe014c00d808f02c2002c45f81791472083c8e4416d812e06241da81df01b649f41a880c30c5613741dc81d7049e05b431e84e104320c9c25d8989015905b61a8824f04060ed40ef80db0c5613740eb83b100423b845f7816d0de215cc2ba867b14720ffc194817e82db3b8410180db09ba00840b6846d0e4e064451c817f9a8605fa0c8c52b0f6627d445f40c383120ec493e862b0daa025c0c483b503be036c010835124fa075c31584dd0762280c05d80c30de215cc2ba85b114720ffc1e7858a818708fc0c483b1076a025c0ef927d03ae18ac05d80db09ba16dc0b681910756002c96082df043a28e424880c316c108760c483b1258249f405d823f00160b7c04b835105da08720c4c3510312025c0ef8351045601fc00d8161048a0cca115c09724fa0d4481b81df031a091c11585a18666093c0b0856d805e006c111422b8466036c26487110c550756255918c812f49f41a885510ada06741ce8a25012e18ac2f386d1046e1814040c3510042462c1d883b5061a46cc14f822b0e3e1e540408a19108e36ca040d18b23660a7c7fc824f01ca0b0413b8ee10102350a04bc3b5033a0d4401081d52366036c04b8ff91432211c846916b136220e42d0829d2349025e24d8021236619ac1d88f3f01ca025c8d285a104ee21bc31e8c2d05960ffc2f589b70f26472484691cd256637ea2d0c3b11029025e072819d00420c340438787053a41948c587930f22280c9598809221a025c0e1908d035645322b6d0e124fa0d442a8802103c203d430b454980fe03547a243d383ae05421cbc64d077a4a5c590849705b23f7c2d542df961e320c6bb839705be060489d415382a60f4a28ec74d159d14661cd84e882a7108c0a944e9a04a409a174c64104361ab43bc8ddb260e49020a6ca1f1569008601081dd0299008617484e90042186c84e42e9a13613a2088c2e9022113a6274861b09d21894010814d03ba2ada058c0b1145113a60a681dd09d2187c565861f20e113a6010927d143e36d2058ca7b02822b3c0588d4f1429130626c8494829b49f40a64491959e050451f414d829a49f40108baa891f1eb459c8fcd15dd11ae5888be5022e34ca1fdc9650e0e1c346db43ef96c2045c56942ed945213042748a5c82ff2d445668b27169e14645a0408f89b223e424840218042023c0bf82ed113105fe047812100420cfc1f7848f0c4a3e440eb817f159e1abc2b983fb0736183c81b86270c7a49040ef83270daa02847ba8ddb08d635121fdc021011e123c31281211482023c1f7848f02fe075c312802105e60fec51484e9958611960798a1482ff0cfc1f7848f03ae3e440478465073640dc313863d03be05fc26e867b17221b541938ddb13123512232c48f011e0084274851c843b075c2b98627076a04843128b311f222eb4307846517720f7410e451d8242143e3128a4089d30fbc2478f910c4a023c01084e91696081c1fdcf910c4a323c0eb8ae10c4e314c1fd8bd518c50fee3128f910c4e314c1fd860f18da103464444e987de123c04780210c4a075c30784e90cba1e843d187f70ed6143c94089571afd143e4ab8b1689d3081c51444c18c161b4c0864497992e1c14649448fa4fa023c010907287df023c01083ef0c4a206a227cd3512ad05ce3828172825304a4554419b83362762193c295053207c43194137864e1512093c127026e0fdc85d43fb8242075c322435b953a29cc5478845157d0d1e35186a70d690c2e1ef8bb085db1b344ce40d19bc60a1205fc2e901fe0fea047c1dd06b60bb4010830d068e1ea497380bf01160064047802b024217444ef830b13e6254c47e822311b2189c46389490eee03440ad844e861702fc01088ac85db02fc01086130c1e26f2068c40d132d02fe0ee80be818704842e8820f01862eb465b8cd5193a2ba408b84ff0615030e0688941106220cc3ff87a524be2f1457f8117018503ce10380f281a335844df89a28187146c65084ff0d0d02fe0618627017e030e01080d102420cfc1f7862503a23e44307828905da0e6c31e9037074a2ddc5e6811718a20f7c24b8d9d18fa123c4a082031052030c148449787be1c1c2ab8dc5123e1472176cb77179a3a0c08b8207091e1c1c67183df05d9123e6ce8c7d0b761752176c7070aae238464b42898c4a22f20d8ccf3172503460ee8021067e074493e80d107de06c41cd863d03b205d477881250b3a1d0c81082888363183c77882ed0af211941da82330362188a176c131024249f405985d11de204942ce8e8316ee2f3473b8975114e081c04a843d20c6427c477822281a300840e8833f07de3e4406885791d420bb41cd903720420ed436a86ba85db15e43078465076a08cc17644658c7613645ef816c85db2e345ba416d8c76136406d88f902d90346232839b0c7a40dc06881d905d9))))) (q (q (q (ReplayFast.packedGroup 6 0xe407a918909420ccc41080f52312033c22d84630fda4612131cfd904c6456a1a4c0ed20d10d1e7ec803901ea46242509113066703d48c4918b085a03c47ec432d828e45ea194c195225d0c96788836704ee09ec8ad88c322f50c7e1c3917a84b30b441038f2304b222ac414833f149a43b41df431d83a201fa0e0c327077d008e0e0825100450b8e20a8a62801f190434f86950d3a1a8437486090c36086c1de82e3014201bc007829884cf099c14a430794b20bb661080a082572af40ee812a85d338844d842e38d5a179437286a8850b25e41848ace846f03ac0e98a18842b1b1435e8c4881a3048417482e3050a08dc4c485b70aee034400581c70c4e1bc45e5821503ba2982174c5b70aee21fc0ee814085c726242db857701a2002c313887f05c50a162db86270aee2624068800b10fe0a14171c5e307fd0a164c485b70aee0344005824b065108de43f85b70c4e03444548a010aee045c98a40d18c4a08dc10186270b6e15dc43f898905c6174410780d1050a2bb46748fb11a110a16068887f1312189c17185d1041e08dc10185b70aee0c1c17482ed050a1a0c68f85d885db0bb441987a505f60be401082cf182d0bb673e8d3885d3201c40587f70f4a39fa068c2e3046e080c43f8989179e2ee45df82e90a0203443e542e3846e189c2db857710fe26241718be315b22f3c5dc8bbf175a14041ed82e9125e086c59842e990fe16dc2bb830685c721fc11b82030c4e16dc2bb89890c36083c5878d771a62140408b851b10161e9417d82f900420b3c61a42378c36189c4c4887f07fe16dc2bb86f50de21894307820f05c60ba4176916f115e03ac91e829924b208dc87342e98c4a183c171820f07fe0ba4194430783ba2b3a174d1b722da03ac91e824d0532425487282e9238d0bb64c4887f0b6e15dc31386250c1e108417142e984fe0bcc59842e3975a333464e8ae9195632fc66a811705c50b9625980da804b00748544013895a17c48d7802500260014892841085bf008431b8db4851731141848c32846f0fbc59842359d72123a119c22b0e1a08ac3828a7303ba332a115ca6f19c2077477342219972088465c86250e0a32d2110c703196d087633a8af90765085e09c8aca84231b2459941f1869233a20e3c0ed1a89064604484a52669062614f828a82ff022c048849482fb049418480c181821bec6ae40b583ae02d469f414783e20484111413b89ca15d431d86810cf501ee356807a81bb141c06e8e5b0cce365408983d702422f6c0be8b09028e080c7a9813a82fb141c7368aae828f1eb44e185790a0e3c7c0be803502422f6c33383d71cb6044c06e8d95033a04f40bf8829106629343d2814716fe0e6c3218189185e2f4c18e41899b560a441288269217a31f209dc13b0311051e103814703130be41678c2e82ff141c33383d701ba36544878da282fb396c0918aae817f0d4405f4147840e04ee01085651b45043624e845d0b2d030e9738a670a7212ac7cb89a881831bec10b409780360302040c0cd18b501ee31f91fe80ef2a2c2a68a9880c3000c31080030b0e0d44001807b0042187c0308a3903ae050456790dc80c30d4400186ad00c2042c03d80770ae6077c2a4407b8c3e0d44010855102f101de1a8800300c201dc30f857305d204ec304861b03ae18bc10882210bc6005c0a38273072d018612280030c420184001861f00f628e40a0858706a2075c30f802102f101ee0018587000601dc0eb800300c20d4403b857305d2043405d861f046e186c0a3839680ef187c1a880210aa2123c30d812f0709018600186210006187c1a8802100c228e486e80770c36065c001861b0d8d01de30f8a3906a2008456781d702fd01860018587000601dc0eb8351000601dc2b982e9046201ec192832d0ae61ab411f8489075601842ee83fd1ee10186030801680f70d4400180770ae60ba408680bb046e187c01083bf0c3608fc37983bd0c9a382c3b28a2880ef187c1a880210aa2161c0bc4003812e030c0c880770102025c0618189038e0ed472483510c5200840eb822b06a200841868acf217e433c86d829f01d2000c13b82c10f2a1c7c145824b216d000e1a88021219e42fc6dd8003053e0084186824b216e212c1454077838e06240618097010201dc1a8903700f6075c05583330c5206340b0802f044610d40be800b0161071e040809701860d4401081d70c4e071c10e80c306a202043148097031208cc0eb8627038e00841da8e4921b6433c3398ac684670d4481b85a08313030c04b8081031206460eb8140831308dc1a88629004206241d881d7032208ae3a6821da05e43720c8cacf157a2a3452e8ab714822a6c27f82d11c1a163a0c4c1910312189c417419183ae08cc3148acf06a200843148247219e392469e862721b61324563867121bd062631381d700420b92061c351012e020431480210d5e15cc0eb81890186042c44783d7060e189c089824f040641cc4bd82fb0f421fdc2ed8bfe81870d4404b80810c4e075c0c4862903220ec43c680c3047e0cac00590728323077c1a881d7031240dc057823106f608dc31382330ae618a4303818d1c92051c05d849900160e5a0c4c5731116245c34c850b07ee18143b6417f8b3a26348e941798b3a04948e9416da1ee28a2085c699068d030e11f8a74812f08d4040408f86a2) (q (ReplayFast.packedGroup 6 0xab623d82b88287076c1dc918b0842127c02e80bd000e16941e08fd901ce050c265906908b626ec203872f0f5e178c00582ad0ac50f060ed80bd069305d41a443b9817a048451a4347a316108499689fb055b14b41f241dba316108424f80bd000e169407681db07961eb48c38e1d20d2038c22f83b909963f643fd83c5265a0d1a0edc511231610841e083c51fb2039c15680e72316108424f80070b4a050c265906908b6076a1e2d18b08420f141e9c43504410f0628f85112316108424f80070b4a14b42af880d101e299c3fd89fb230e239c25b85e113ca116c83480e309950ee68c5842d13761ccc3e8872b2566037c00385a50996128c8c783252301050e05e8921231203b415c918b000e1694073842d02850ab615687fa870b02f400385a501aa3b749b38596837b10948c5414388b611ec1c284ca817b075c00340b5a31e0a8c8c040818b664632022c9bb01be31c2003c045033a02040038419017a41a421b8fd92302119c13b827f04f6456c05a917a817b01140408143096202f2022c143010203b40228475057101160de8fd9008a0d2403e8006837b001c040841920d226ec39892ef0e564acc0a184b101da06f48ad83b909ee116c1b39180877319ac33b9181231e0a8c9a141bd800e02040a184b1008a03b402d841902421884313814509ee00bc22d822304ee3c420b5c1211165050e0a1918a817b01543a980bd1dae3b640de4143808a050c0278fd9230e0204003841902d641a420a852d0a621c648c6416b8366015402292270287461c0408007083243fc21b918b1fb214dc20a89fb20d21f7491c80fd001a44ba040c0450102461402e816b01fe05a40a1416ba1fe46248c58081230a001c29b843509323f620a7ca6725ce103c008814e8103114c0b5918d2316462404090ff0a66098a040c04501da05a402781e101023f620b5c3d723164624003804502d643fc1dc817521c218a40ce81b303520f4c834912f0a5a1bfc6ff80fc8773011400383d702d643fc8c48fd91dba1ca49738999225e03f4296859c82d710e4027c0ff009e05ac0a142ad91aa3f62131cbb313c50356076845b08c60ae48344081833a06cc2579068800f001c8c2918b010248f47ec842b039d02061f4918d1e06462c0039185247a124c7ec90ff085614cc1104007800e462c040918d0a620884212848881030114003918b11b61a24076808123121084110853702d243fa040c625243d001e29680d5008a462c91e8fd9084a0ee4131923907b6462424f80e7000e1f8439989bb20d2018c87e400788b6035402e804513f6103c8c383c1000e3b0c23c8cfb055a01b483485c90e560204959912f013203f40ce922721fd0f6e242846f20d20ff48c343b9808a10041e5918707fa123a06ac04501fe040492d90ff225e035429680fd2472462c24482638e5e10943f789bb2312121483440d5808a025c8c5861f11b5020608081a900c631ba022c0d5231602048c4851101da10841f7852d0a0e12f407f83f30b4e463491e83db02d2163429e8fd920d20784022803907fa06748c283b904c6461a25ec3ef0a0e462c0409189084203542a286cb039d12663f7923901fa114e4cc912e87e70fbc296918b0102462421080d50a2229a42af816b0f5e1fbc7ec43efa31602048c4842101aa0f9411040d5a31602048c48511083203541f7918508720f1402283f320d10f1629b83c502d643fa1f9c3ef010210e40ba81b321c10fbe06a8419231602048c4851107e60fb421a8fd9091e076e0ed83e58a6e124c87f40d5a31603b4296850718960f947368e9301aa0fb47ec82bf20d20ff422b918687cb0204625852d0832462c8c4851101da0ae48348045230a0fb421a8fd903b71fbc1fe87af230e157c2d385e1231901164f1804508c6076a1e2c53713ea43fa040c0ed07de02048c283c5179246348c5841d0a621e0c11043c5810246142299187078a0fbc28880ed0832462c24c8133025a0ae4834804508c20f943e787c914ce1ccc4dd8fd913aa2fc487f44998102114c8c38491083246141e285110a5a322c05e9069008a11841f287cf14ce27ea229c453231512462ce898d2319114e1f780ed096213cc27b808108a630ac0188523092214b429b899b21fd124605e90690832461421b86771fb2463c4dd84ad0e52299c795408188620202247c2bf20d109c649f856081030fbc076918b0a42017476b8ed9010213c45e48e79231a461c2988b7304e241a41fe8489a47a3f621fec42508290fbe8c58ed907de12141f9848308de41a4589918707fa48f40b48fd921fe11262128537082b44cc4dd43fd81da3d7a1f7d18b230a199c28393371332124c8c6912f21fe14cc5d989b887d348c4370420581d623346dd411f81da0354125918522b60f0c024851513c61f643c588c50e260fa4102811e87b701540d9806324990f3e07680d4877314b476b8ed9089224448c3426381223b5c76c853f119e098c22d90488767038c7ce8098872f118c2fe4349824205020a1c12102850cce22d845f2092461a076c34901da03348c080f11fb20ccc788827704fe09ec8ad8e5122f50e1624e918681db03b407a918908b6117c231918720924612131d18122b6098c9798366868f14b44fd40ed81ea46248c680ed0b4e462a076d18d01da41a40788385068e461a1c2c0f11fb2) (ReplayFast.packedGroup 6 0x41a4022804d018646348c58007217e03b4298806b015a116c23a847b231246144f189b312d101ae061918d231614c40228007217e01ac89780fb00ce41a40ce80cb230a0434228918908420f4a022c0c3231a10ec7ec804501ca460206ac531000e42fc490800b230a145413889b8818725540339069018611fc23e8ed71db24902061c06720d2255423d918508ea462423f845b01da3b5c76c80c30bd602aa061c007217e462c0268fd91dba1cac3c5896880d703548c6806b033a030a035c06b2312462c033906901aa463425b89e5230a001c85f811b21fe03e44f0874b14ce3d7208dc06720d206ac68340d580ce41a40d5811b00ce41a421d806b231203548c585a70b02001c85f80eb08f611f48c290ad0a2a16dc578411b80ce41a421d806b231203548c585a709420674075845b08f64614213811b09961fec99689b8823701ac8c4811981d2460206acfd901ce0112035c06720d206ac4c24067a316001c85f806b1fb2037c033912f033e0de400884512309019e0358fd9231610944dd872f0f5e10ec033918d000e42fc06a8451266e461429685152241035621d806b00ce46347ec918b084a12dc8c48011033a341c2cf80d521fd01ae8c58119230a11448c4842100d504668c5811b025e43fc29b8007217e1074082811900d646347958757095a19dc8c7412fa316001c85f80ed02de01fc00d805302c24614756894e8237106421b806a8233145489187dc820b3df491d89b880d7462c00390bf231200440ce819f225e341c87f80d50b2a46342d3806a81ab001c85f85a500d64634061c195006247e2035c537093e072c06180d5101a1c0c2b140679fb2037c022d18b230e001c85f8fd9007601148c4842d0b4e12840368aa10e52299c0358067020901ae8c384b90cda463a033d18b008a46242d38fd9085a128400390bf007601b439987d10996116c3f64045a316001c85f8fd9007603b42588067008a13cc20c806d0e52299c2188105231501162588007217e00ec0768ed71db2116c23a847108de11cc8349185085601b402287290e5606740cf87c125ce4acc8978f7d1ace43fc14d89c51bb246048c18371064a07341d68701231d019e8c58007217e3f6401d806b0e52299c033810593724612033c06701da0c42033cfd900ce456c076866b09ca19dc8c0918f01ca0a8c3e2873125de4d0c162906904ee3bd2033c431000e03b402f85e3020a1374272806707fe2c345a48e8a820b178c02f8007086204641ff8b0d020904660768311230e10c400390bf1dae3b6422d84850906135c8348119033a067c89792130eae359c9608381231a0a6c8c184a7039a089208cc0df000e42fc01d8868820b2d2460a4067890213cc2b983fe802346040338fd90022041402f85e3030e119c13b827b0659041609f8067800e42fc03380f921fe05ac00840678022019c8c48007217e01048c58143079610840828fd9008a26ec233845b0e5609dc462811b02321444177849f036a456c1038c13231e04bc1ff862903aa1c2c3368aa083ab2adc0e88b0e825f161c30f8621102604ba0dac5e31fc104168c480112316050c2108007217e0104082845b036a046c3a887d52092463429885a70abd06d6082845b0022014c0a183cb0a223092082d189093e00448c581430842038c00390bf0082026439c873d0e9e1f4408d84cb0a9610d408282208287462c8c480e3000e42fc020918708be026439c874f0236108400390bf008246248c5918708be038c04c873d0fa21274265854b122100468c49185083646248c28007217e462c37f87390e9e038c28a89e100220e5a033d18901c6001c85f80412316050c8c284270a2a1bfc1cb87390022019a0a1d18b0cd6462400390bf0082108424f83b308b6117c8c381432092462424f918b084219ac8c685310b4e088455084351fb1050e8c4866b2316127c00390bf0082050c8c685470b4e2a847ec816b82de0f3a0a1c66b2316127c00390bf0082108419983b2827f3f648ad86592301043623d80ed1c3a001c43880ed000e043402c847b07961884203410d88f638744388ec2820b0f2c076805300fe05bc8fc854681ab03e429c81b51351032e4dc8ba713c102f66a2800a815f3b749b3810c8103048409e400d828204fc02d8746800f050c8c2918b017a001c2d2841d001a14442b98523020a020487f85372102203497380fd06510206003800d02862be4249400d817a001c0768ed902d6020483480af001a43fc07f80cb208d00360b580bd000e462c0a19185083a14dc006822109be0d2421c400da31614dc0a4816b01da02f40409069015e190c0a19185000e3b5c76c854707360034908912f04c64622040c16b2316050c8c2841d000e03548c484df010243fc29b82210b66151a0b5c0ed017a0ae483480d52312001c04090ff02d616cc0ea408181aa46248c58143230a107405e80070eea3f644dd872914ce26e4040416b817a462c0a19185083a001c2d2853718721f7491c87af01fa158c897800b020205aa06ad18b0286461420e80bd000e169424f80d501c60e142658fd90ff6013c9968f5d21fd050e8c580bd000e050c8c4892120d2076c8c382ad1fb20ff42988080855b050c8c484332479076e0a184512311050e8c580bd01da10840ed81430ff60fac1a39187055a41a44dd83491fb1))) (q (ReplayFast.packedGroup 6 0x2f6441a862517b504662838126821b0e54133410b8e0630da084c39b146d041608b801481fb31fc6bd8c7d0c4a1c1463d40f985f60be401082cf149d03b61a5830881cf3b34416850e81c715d43ef40d59f220c22065c2e30792103451940b9873e2b0a05ac5b50b62034433d40af94f641ac50a406b80c615cc94a8e9a80cf0084184828c809b0d6c55c4049959e4072023c0210611008e2be83a30152008c50340458066007c111404186ba0d3a00ac2891e3900461cd85ae80131adc10a4007808200240038437025d001e7ec81bd000e42fc01d8015008a44d48c340098012010420c812f030d00268c481190082001c85f8045230e00544fd87e10e662dec7ec816f001206740089069035644bc07d91890112047c8c54009802a01040229187000e42fc0049189008e48ac7ec81870076039c1b240478012462400a8041008a461c76b8ed90b4a011c024906901c6117c88f8419025d0126075820509160af2023c009231201148c384a51fb2061c0264009802a01040229187000e42fc02385a50b6616d48c5918d001201240b78fd907fa109483489fb12421f748c287af13b501260229187000e42fc0b2815f1a0a3a84084912f1d32159c3344009808e010476b8ed900ce01240238067000e00247ab85b5217e3a8428e4067808e16cc8c6918b002a0104022918701da05bc0ad8fd907fa1094834822109be351406a4047802a01040229187078e001c85f80ed24563f6401d918b07fa109483489fb017224843ee878b230a1ebc4b4851508b602f42b040158a5a462c298918d00ce005438c9188802b462c020804700ce48ac7ec8425000e42fc01d80ed03c214c48c6852f0a6a14b40229187078e12940448ed9002a039c026918500da154c2a587290e56299c95988c520fe01ac0b389a1003603dc897870f023a30242e282d320d21c8442788f7187e23fc3cd87a712ba05ec60b907d16e901ae8c58041008e019c9158fd9084a001c85f803b01ce01b439592b30a6246342968015230a03b40f08ed71db2055c035906911ee30fc02c848d11fe271481b406b808a461c00390bf18120ca2033d18b0a624634023852d008201148c384a51dae3b642d285b3231210840268fd902de0594024c10b009101360229187000e42fc01d80e7015e01b48c287330fa2132c22d845f11ee41a2024c0071116462c85f81651b5a36bc93e8009225e2b3c2a78a91030240d2023c0471fb20674296804123161094298918d0092006c0b081d3009a1c64834918900b200548c24049a31614c48c6852d0082001c76b8ed9009216740e9816502163d5c0c98a388093462c298918d008e14b402481d10921013638c80108093067402080071dae3b640e985770b6605940b080110872042c01890690a4a23042f5848d080d011e2968041000e3b640b7816502c2262c0148060808343fc3618049000e42fc87f8045230e02d44fd80670eaa4c749598445008e46342b3912f009a06740d59069008204fc04c404d8396001c85f80f9008a461c25280892582462c0828421230a4624490806b23022cb48344047808a461c1e384a521fe012405a841700ce1d5498e84470b8211143ad826d0bce03b4023898122f601340619183019644bc0ca92c1003600c41c883888197191c02291870ad21dec362831704b9030e25d8c20809b075c7144047808a461c1e384a521fe012405a841700ce1d5498e84470b8211143ad826d13f6013400390bf01f202248c788b10ca617b432486510496456c023871303c607a4061912f038615a442787a701da032c1d289dd056618cc18d84b304de138462340cba3060eb41b8903704e5030e02291870112001c85f80f9078e011c38981e3083203b405b918303920eb41b8928f2582006c18e40b7870e33ca033c045230e43fc02483c7094a013400390bf01f2022448489a901fa4454186918d225e460c125915b008e019c22387e90e2e079c712917a80cf03b40468b91008a019a05ac007217e03e40229187078e129407687d90fba4c7491c8447121226a407e9115061a46348979183011a2e44033ce251161013687f8045230e001c85f8fd90076013403380b713f5019e0de8fd8809b1b0c87f4015808a461c2528edd01ce1ca43998df70f9a1f4400a8fd50c9231848c74049800e42fc87f80f9008a461c252845b016a4624061918508c241a40268fd91196019c8c684b30b660124296859a8093012461c80b78fba1f8491c8733016e33da026c007217e03e40229187094a01340758455033a44bc8c581c3083a14dc4f0814f0e95030e87f80b52312116c07680cb20d204347ec8433023646340e580c3027f03848c0411b8b662f22061c10d1fb2462c29b8433000e42fc07c8045230e129404480ed19ee061497f80c3230213d43e384b5231d043602291870892462a065d0ff016a462422d8045230e129400390bf1dae3b6449081ab225e070c8c080cb1fb200ec072918b084a14dc036814f0e51032e49081b9037610cc11b8b7309e102d622d8045230e117c22e9069230a016447b8455033a44bc08c81c3000e42fc07c8045230e032c3aa92ff259e06440c5829b0ace463471084bb0169032e0e18007217e1b0c67b40c38cee02d2035c08d01da0a6c06d84b5231e0abc154831f2305019e4d485390eba1f8461c404580ce) (q (ReplayFast.packedGroup 6 0x15477880110da6141c3578615074d00466458ead1d261b9c02d876300ba141c008893680cb3bc402a800f06b20194040808f10de18aa047c02106a2211c391408180ca3bc401080630cfe02041a890e10e4502067788055001e04dc36985070d5e1d8c1d3846900aa0e6c283852908861bc4047406580aa0864032839b2042141c09b86af00ca26d4369805503ea003c1ac8d710806020429480bf119e48d406484f302a50206778857b013e02fc040409f8a0e04dc3578065136a003c2018eac811f0d440e381c080cb008402a824b04921c8a02acef100a90176090846880ab015400781370da60e6c28386af00ba01943b1808f1d42045c3788154811f019402a813700ba003c3b183a1060611a408c81fb1d2610d4317406580ba015462586d30a0e1b9c29185a900de14fc06180a080bb185402ac055001e0e6c283805d0dce14a401086e5053228644648723077601ba02ec05d00aa003c09b86d30a0e1abc4da809f0de2190c294840300b2042404783b500c9027e1cd829107360a5c02e81370ec617dc28386af0b9a015405b8ea7073604dc02a88850da60a64052809f0c660cf40b88334816f1b4c0ae8111016e0cf202ec39b026e015400783590c5618f414882991432017401080ad86a21c8a02ec6d30a0e1abc3b181fd0b9e007c1e689d9217602b40778bde80ab017400780550c86141c09b86e50d5e26d46b883590c7a3c5202ec00f00aa0d6431e862a80ab04141cd8297001e04dc36980210a0e1abc0ae805500ba04a40b983cd080600d40fe8a07032704840b2417382e60f2c66b41738e462edc03740559d260e6c797801182ba0202007c1370736190400787630b8e086c14b817302ba084c0c980550021064e007821b0c820e6c14b817302ba0fc47564173826e003c7c7876282cb400c09e41558b9e0e4c1aa41378d420e6c1a886a50da6141c3578137077d054e4a98091011600841a88e3512be1c244b1412994320a6208bc3ed1d59041636981fe8203050429081210c720502078c04d1e2903667298e550ded032e29580531d1502ae0ca81f2809b0dac026407781561104056404d8c4a048402680e703ba2f64026c04d03ba3c0c31280d909f6189403b80cb009a077478e40cb8196036431286290456187c07882cf009a174c0ee83fa81e3189406c86131e0649f408040778c4a03c406c86e10d323c0c03b8629045501de447859d02aa199c20c810509e2054a026c62501e2036437086991e0618a4115804d111e199c08284f102aa16740a9404d81b21894314822b1e0601dc06c86250c5208ac30f80f105de013408b81d7028204a208bc0d90c4a18a430f80f11e06045a094c26b21cd045e11581550b3a09ac8ef40f18c4a03c406c861f1b6e2ad40ee87071b2503c678180d901e249f43128613020318a4080822a81e3189416780cb0b760f5c02680f11a6a175a078c0d90ba2080c10380f11732289c0ee870716f903c6370869501e22574321848b135503c61cd86290dc21a64309927d07fe2d24318923d01e2064c2928c3f1d11036638286290196184c781866b04661c3420680d903ba356a082d23d0a4d032e31281170c26032c08241178c4a045c30981dd1575045e309870503ba2afa082cd9f0e0a366a065c70702c9013602686e10d36044c74c861301962fb43128172819704a4065804d0c26074408b81dd0209045e309804d019604a40e887071632045c69b4105820a2c12094c0cb009a1b8434d81131d32184c1e481d70251032e31280ca82e71c145f440cb82261b8434c804d0c26222c0658d9f02cb1c346e140cb82261b8434c804d0c26222c38287071b3501363128f030196013437081130d320594445817309f505962c28d1a81971894314840d046501360658165022e01347818b0103a22a72026c51102ca045c06586e10d36044c74c86131e0618a430f81cb03a201320e5c51115d62114235416581961b8434d81131d323c0c5e386290c3e2ebc4228be4819705940eb85110dc21a6c0898e990c263c0c31481dd01950596370869b02263a640b281cb1e06045c312870515fa074454c41cb8e0a1894314840d04550596383811a827f02f40ee81ca817b192c05e8309174205942a987090e0604fc30c8da8827f05942aa813e82cb1c2c3818d5a817b1c0c30e87030e121c2c05e8da90f5a090431d89b7262102f636b89751f22072c38581210236008405e8113025a002c10182fb0f421fdc791870901fa059430c8b031c7635b20b2cb071c7635ba05ec1cb03aa076c38580fd017a059438186270c390596090870b02360b4438486d7098e355c5838da11ade2df40628eb102c902f638587030e1236a40ed839b03960d4c381863d038218740ec80c50179076e0e881ca83ab07441d88353066e1a6478441cb8e121c0c56486270ce9070e2ac832a8353163c07e41019876103460e400d820237540d4800c837b017c3cb41b9808e04aa0dac309185d067e59b83091679064679187ca830f3c8c090820701cd06160c28a5d0e06297a0c2ca5f0e0a189452d417ba42e207208fca73023e18945eb416b8c7638520b2c3990689058e357859082c30d5c0f7415f86a617fa0a7c2bb06c1050e20c8162827f186c768412f807a37040c441278a0e22144b781d7249a150a08fc705045504763a480148237) (ReplayFast.packedGroup 6 0x1c2404f8ac8819f22144b78192813f03ac076809f12a60d4481b83b503be036c26e859901a2138204fc0210e063e4406780eb01da03bc30d81dd06a2075c078800b1eb64234090800b04061c0c108809f157103be1a880f101de075c04280f3117227bc46e892b12cd03ce078861b03ba075c00580f909d603cc378818d0b6e0ed422640f9824211b410e40f38da619ec068823f066a077c5c840f183ae22044c481df02d62e444a583be81df077416e82cd0c3600840738ab9158a366451540ed8e161c0c36b80ed170200dc30d8baa81db03ac7c880cf0e061c2c0078015004204e409081d10236224c4b8808481d704fc01086df0c1e1a32067c70b01fa07740c240b981720cea064c68f0d5a3862000c0011ec50316000823c818700045a340278002009a05fc0011ddd02e60008712816f000438740b180024cd2057c0012555015e02b8f3e80cb28640dd87230bd6218c032409384721d140fc866081130f74185408783ba007a042c085009a3632042caa503ba145a03dc07b04fa09fc779407b9d5e09ec75940579142394a024c41306022d0a001c121001e000a020cc1f0c92010200fc81b0242022402b81d7017201ec51480af003e2b3c0a080b10092033406780b3242e007486990b904de09e4865401f810a048402b81d70ae6007c03d80af017229ec0448ac3156e05b42de8f6d20ba43a427c407b80ae2a8c0eb8a15011201ec043863d20e5007e22b80330062007c28481a2810f15cc3578163124a4b0c0c281810caa03ac4d5407b80f6021455b407b95462a3428081d702422b3c02b8a7b06622b0a02bc089158604840738057073a360c5148085156e1b64043405781122b0c09080e7142a015c05b81850dc60e4403d8ab70b7a02fc3219021151a26ac0848093149e0b3c5658aa30d82140457981a6817f2b0c05b81850dc60e4403d8ab700ae04840738a2902da03e43d087f7030d02de05b8a29142a2b2c05f8ab70c3641c205fcac3024203cc07340b780ae15d40908643016e05041b88a151546060405f92412582390205fd2c31c8502de321839b142a02241e880be80af28540448ac30242039c0898acf00ae031455b80b7030a03cc514839b0c8602fe8108aa30252099205bc121159e1e7c83940898112080c09080e7017e20a44198a4d0f4a02dc0c287b5067e40dc0eb83a5142a0dd412940b7816e02241cd81210dc6075c567836320e502fe0428ab704063c8c56140b79586021455b82030242039c7cf80f8811302240c28a29010a2adc561812101ce075c2324089a1662b1c090808515862adc2de82030112044c0eb8acf0f3e29ec05784f901723db2044c12101ce42cc56380851f22293c1678045069a28a455b8ac308120f5c4e48a7b07ba189c538408784b20612042c61b20e5020e089802280d71eac701400180021c0c03581dd113901ae00087030e16271a000c04d019222d44f380ed13a6186c4f880ef11ae00044be80c3010a020c04381a50ed211643fc88eb0501000606488b501de235c4f380bf01da274c3568001010a022404180870ae601ac49288fb126643cc3dd84590fe61fe405b828319da18d2077c0ed13a6000405f808501120e6c4d680ef100603c42b8856f12fa140c2c0857300d626542a0812681df03b44e9861b13e2279c0448087108203ba076c00113ce02fc726884310821efc07688d7020603c4499897d0dc6058a076c0ed0185040e1cd8085010e260c1be837f11f60e9416b81ad123103c60428089100638b44d640ef9d0e27f2076c083010e2562064c1d7017d030e09088fa817f013405f40018242000205fc9fd0e0e270205bc3d70112020c043866f13a63aa41fc8960806f00dc36b8bcd008e02dc38186d70e1612a478a40b7816e03b441a86d7040e3de438582cf05a206d47c880fc816f048438183091f22008436b8835040e17d43858f1510ba35ec04f82d115263de43068d9e806f1c2c381819d006e008436b81210236081c78a8f9101fa0b44261409f80421b7c17a867d1dfd023e1848ba080cb1abc5cd8f3e80bb296449440558352046a012c63d09d1004630a809f1d42048402a805d07ee023c09e8103001e18a4032830907ea0f5c0088c4b07361abc2348b6d004a282457a82510c9a02dc3ed8dbf05b102de184812b10522502012c025022604ac05b820305fe18f44a0864d05b220a43ed80b9036d02de16d88330f4a150431e84970cba25da04fc6290ae6087a047c01110de18a40cb40658c4e01741fa8055029901763138af901e1015602a896b15f2087a02acfff24ee312c007805d00ca296402a406587da017403288a507da49dc17585e880cb141c3f3800f07363a843788297052238941c182b3076e09a458e803480bb0fb428387e724ee003c1cd843500ca023c442859f06d2034c52c88e900b9023e03283ed0a0e1f9c93b800f013e2964047409f82460bac91a808f83ba167a032c5070a8e14fc34d815907da141c3f39277001e0e6c0328115150101966a6805d815600d202ad29d1c3a277414740119896003c37286e71916004493b81f70989004600786e318961b9c64585a900de296434a85070d421a747a4866305d9003e28386d3026e003c02a8ef100ca312c008805f07da017434e8f4908ae01bc30a8121041a059408c8987034101760328137001e)))) (q (q (ReplayFast.packedGroup 6 0x10c2118f81054628ea01ec03d0d561ac433888f105461ab47bb893b040e1ccc6da87d10e16134201fc001007e00b42fd8615047e0454021804108463e02021c4231d81010608a86ad0d5e108c256841f1ec21f141ff87290e56116c3e692b306ce38cc7eb8f6f0cbe0f1c223862d1e0900fe01680010d5a1aac3588dfd0bf6090c11f8e091bda377433882df008e1d82016c0011e4237a421186150229004e03d8e231c2e09e470f4001800200b426d912c800300fc01684190002004c37686eb00823b142188f65023e012c77482431e7e058c6d28042809700f4792893b0e52299c1e183eb01ca1a2c348829f025e20fc05f830d1f1203dc1978f850a7e12ac0b380b11872052c7404041807e00b420c800100260104218804b00d6024403886ef0dd60a4453392d3017a02dc35580e5127644a43988edf1d9e4bbc48389b904f20c8c2968eed0e1a16cc09f8b7e817b3aac38d8eae816f3b4c78d83c301dd01ae009802d000200fc0208431009601ac048c0f513b901ae03580718e5201c2035c2b70862106453380b700d63bf448389b9078641fc2968f0b08223c0425680911c92318478740b788323aec83f89b91d7a3b1c0488e0280d7299c20c81e700d63c6c1e18907016e14b429b80f7021e39c2035c41901ca0a7413c886500d9010e15b80f501b501068968013000200b401f84310bce012c5c5841909be13b402089dd00d60b9414d80430133075c00540438dd61bbc14885e70d5619347968ecb1e1e09e494d8f76808300b401f800100261a2c35586910a7e026472482b701f204fc072864d1e5900fe0168001008600fc2f38b2f0d5600b4021803f0862380400086ed0d161abc37586911c12045c15b82431bda058c26f84e31b4a0b9429f80408087380434586ab0d2212c425984d509b637e4702853f017a14c4479403f805a10c40098e010002106435686ab0d5e18545978e090206090c6f6812703720774696402d8002004c35686ab022a18ac2f380431c0241146ee8e011bd21bb435686ef0d5e1bac1ff848508b600b414c8dcf007e0d9c26b84e70e721c7c06d9129056e3782021c013022a1ab435780df020a0382000c0010c2a010a0acc1770f1901c620c8070823f10642f38e011e4a10c401e80e51eca01b41e1872914ce4b4c20884ad1f1217ec77480ef83ca3afa021c0130d5a1abc08a80df00863804070cf25083e3d941ff848508b603bc71b4043822a1ab435781051bd237c4150841d1bea0ffc237848508b637e46e784a50086038413f8183039a1d5c7024105884a0452077c27f090d037e6ee84251d8900fe08a86af020a4412000c013007e0264896868b00261bb435686ab0d2218ac20c84df0c0214fc025811f01de000479482a101be07240e28e491d0a3a944d091111b59037e79480e5018612b41de8f8c8003073406f8f1b1eca039415084ab0a620002077cf1701de03946f740df839a037c79280e5054212ac06140df81be01b43948a671371037e07280df057e2284727411f9bd237d46f88e011c0a0a8425589b9039a228499680b11ba6038415f8dce820737d46ee883f1bc1037e07280df1c4503e620c83bd00261a2c35586910862012c29f806d0e52299c07c864d027e157477440f99f123dac7c683c310b103be7a58f5513723d6204cc6ab1e2a01ae37786931a9a229435686ab0d5e1bac358806a807f004c35686930dde1aac35786eb0d6212cc01f88a51a9a167c035c0f90206002c187403f8d561ab43158419002605c40258e030b663ef422d803f1e3637a479289451c9e026471180df13764bcc035403f802605c401f804b82b237d40258ddc807f380c2d98fbd08b61aac356862b083205c4009803f1bba3aec76280e500da1cac959878b12d239140358e17013305b47c3406b8b66380c0df809900f60674158806b02ee093a01fce030b663ef422d829b02e200fc08f80ef02db16cc0548fff00d503be2d986ad01de1aac356835f0d561ac40b6411f88b61aac356862b0832004c37786eb0d620a647178dcf1c6e0f0c072806d0e561e2c1f3811f02db1d842668705040e2fe208fc047023e0c241ab8e26807f0d9c39d92ef0221004e124803f02e637d40098115084a3d92009c03f02e637d40b68021083208fc76f80131ed645040b2417388621bb4356868f0d161aac35786eb07fe00b40b28d8a82e31ab435584310c5505b601f8f351bda10c408a84251e7d00fe01f816d1bda08fc0038f1301ca3d1c356868f0d161aac6c584190ab905b68988126807f0f5c37686eb096a00fc0b18da502c900fe11f868b0d263c4c6f6800701ca00fc20f8115127618543948f3f14ce26e47a1832f066a3cc40b688df1dee2b4418c8e750b1a015a0b6cded1e26039479b825f06ed059637781ae82c7049c0ee8fb682bb0d045954159807e00f475d4155884a3dea0a9c1dd11b505360e88126827b1aac0ee821e827305d402b41378d5a1aac0be41278d621ab4355806780ce007a091c6af0d562ab43828216823f1ab43578a85006e288208cc04f00ad045e6f085f11c11045602681cf03ba047a088c0e1109104162ad8014820715dc0e9878481f315d401684df02fd03ce1ea81f081e317c400340ef8e161c2451e803716f902762ca809c81db1c0c63240eb9b2e00dc5c0409f8dae027c78a81dd0e06) (q (ReplayFast.packedGroup 6 0x49c91e8056802b000400a824d1e7e05bc0934015805a009c00a402d801a3e2479282a31d020004335824b1d8a09341228f3f1dd2049c49c80750e3e1e549a18e37045a012a013c001049a01f40164015801a000434586ab048a0322006c00d00270934000400d801a049c0ee8013001a049c01080010d161bbc35586af0d2201e400a88db077e45045c8816f0a8500560068127000201e401091410026003409380010dde0efc0b28b91247a05bc7c28e631d0214e406b4013801a04f4093400d80021aac09c801f00023cfc34586af0d221c0c6a381190a89000601d8013022a1094009803d0002375c01c88a1004d000601e800d0b66004c08a8149000237d435686ab0d5e08ec1ef8014800300f400980010d5a1a2c35586af0d220ffc272803f8a8a236a01ec013022a10846fe40139c02045435686af00260ffc01f4013822a108c00680011ef61394905400d80021ab434586ab0d5e1a4400680130076045401e853f007e0f5c1ff846f090a116c27288db1ee638dc25583c7026e03040928037013e06fc42e873510561f344878446807f10943af403d9f0a00ec08a8425002500b60938f3e80270034000868b0d561abc34880131c02150c01681530077189c0004013801a004c70080399bd2000437786ab0d5e1bac35888a11ba603fc67c8b691b9e0a646ee827f2272050c2758114805b1aac357815109d628e2009c013004f05a46e9401391423802006c001001a380431391070229003600086ed0b6e1a2c35586af0d22189c29f88da800b189c08a4001801a0da40068043008200f400980010d5e1ac40028ee5004e397c0a08039033a06cc76088531c65009e01e800100260014772829f001a010c89b80410d5a1aac35786b1007601b439487310492031c9778ec1005a04bc18686c5050a0eec0ce81111ea238cc18a81ab1d3e03ec0e280270186062c2e1843f095614146434039a26e1ab435786b1028201240ce81b304ee00e47194005807a19cc002400d800a000402191370082045401e80130c2a44c40938f3b000e19c414f8f47024e1bb437786eb077e0cbc7a184a1001a1ca43c889bb00da0b04713803b04ee3e1c06c400d824e1abc42b8e95001a015a002c001008644dc020803d00261ab4355805906a20da41dd828b00be09dc0028edb05420b243ca83eb137601b401d803e800b1ab4358829f05921e541f5871f1b0226ec03680050076016c7228e570ada0c642c98e3c80bf44dc165879507d61c7c6c089bb00da001401d803f00b60924722405b8d5e1ac40a0858d036638440838e2a807f1abc3588e1b007e391a01cc039167626ea02cc0010086010408a803d0026093c1018615226e0164003829f059223543ca40598d561ac447886ad0d5e008409382df05160c240e881b9059e264422740438086010408a80010871010e00086ed0dd6016402d805f049201ac6f680430929017e01e805900be016c6e780710026378414f80011bfa03a402086ad0d5e0b143cc87d100e6083403d845b08be063c6058df880f71bbc375805b008200046fe803d01d201646e7805f00e2004c6f0829f058a1e4c95987990fa201cc14a8f8301360ea424e92491c1237e42f388de80e71aac35886ad0d5e3f845cb845b0e16134a038c6ad04ee09ec0a38de48087049c0108041022a18546e780011bfa00f437786ab0dd619c470488df052a379413d870d03ba010c5bf406b80b209246f68127000237f4357849f0082380402d8dcf007a004c6f0829f0d5a1bbc35586eb0d62096c0c78fe1181609dc14a8df908be3e0c0ec81dd077e19c44ee80f31c1212ec8a2405b80b2092402d81271bd9016e02d80011bfa3f5c6fc849d00b2017c01e80131bc20a7c02086eb00960a1c0388f8308b601aa038c001007a19cc6fe406b83a2146202dc05900be09dc0258127049237b202cc0130082093c02c805b1c02045435888a102b2374a02dce01002637746f0803d0d161bbc35586af0dd61a4414c8dcf04fe212c58a8189061a0bf47e940598026093c70088a102ee374a020c041000237f42108e00808300042118154807b1aac020803d00b23c4c0bb801f1e4a075c0914059829a00f602080011e4237a40098ed3226e00f439492e70d5e1ac402c833f049e016c45988e301fe3a445cf8e7080b31abc358814102ee3c4a020ce4f11423c9201fc1b3028100f6039842d1e4900b600980011bfa3b947908ec1226e09848944013805a000401f80131e4244dc35686ab0c56090c11f84191e763b046c080210e621d1497788511e09004e121823f000200fc89b802d0d5a1aac315841900821d1400980591e263adc01e83bd1e8d016637786eb05221aac09381dd099e010e35586ad033e1ac4184815c802708fc016803f000244dc02087450086004a025c1d111fd010e37786eb005a1d141488631077e007411789a50125010635686ab0c5610640108f131d6e010413b82791dee3e4405d40419b021cc49778f13059619cc789403f800237f46f4802d0dde1bac121823f1bda377401087451bca0a4413c803f077a382201fc6ad0d5619c45cb8047170500b600086ad0dde1aac35786eb0d6200b401f80411bfa17ec30a8243047e382408a8ded0532377420d8671024e37d4478809700b20bcc0e88f9a808300fc13b802d000217ec30a823f022a) (ReplayFast.packedGroup 6 0x1600f80038036001400186031741001601e801506a2048400281d7000e21fc0ee800b027e3d042d180d300c1002e0678014800f00540018007046a13945ff4007807a075c04f885d0f3a0484005820303ba001a00ac0170c061c0c00a801b9f2200f200ac03d0036005c30d8015000a027c42e879d0e12325474e8b2303a62b2200dc0170c363fc200bc017000607745d040178006427200ac12107c5001e00281850f6a039a002c1210dae00141a089770c3600141a080030e0601d2002c0210006042c010803e8007011c0028007006e174400a800b00060c2200ac20302420c2404f885d10561e74041400380fa22940e88002802701f443740058612004c002809f10ba20ac00386d7002a1b3c10181970015005600280071979004e7f88005800a00dc04f885d0f3a001c20c81210026080c06a8ec901121ed462b4013873618f4005829906a207440eb8064800f00dc184808f05de004c08a80070dc60e5400a801700da02740168040802f001c371806a802b00dc72e8007811e0c2404f885d102e1edc3ce885b061a116c01b800d000e01cc00a80850a0616f42df8703163e06049348e5904a615c42c481cd054e0ebc223931d0f8500560478309013e21743ce80070f6e00dc039800d002a003c00b87031601005e184808f013e21743db818104a60e943818309006e003c54e8fff006d0056184809f10ba17bc0098115001a0dbc2e88703151e00ec68d4007811e0c2404f885d002a044c7338203006e001c321835100850056184809f10ba20ac00b83d7121e005200bc01b002e195c00a85bd061200dc007809f10ba008c384870b18d604ec07e40238d3e13f404782ef0612027c42e879d10b600dc35c872105e21c2c03c805480370c2404f885d10563c8c00ac7031921001e009808f0612027c42e879d006e190c00381131cce163c1018017002a0e8c0968128802b0c2401b809f10ba1e7404780070226163c00b800f1cce080c009811505de20ac00d83d7121e005200dc9d50af2006c1ab8523048a22fa00dc19b0051005e184809f10ba17bc0098115001a0dbc0764007802600dc32185d1000e00bc00d8031002e10140118a1900fe201406682752189008e00b83090026001c01880370ba2006c2028343004500a6321812914321bd4402402386ae055c1228c0d2582358a00bc007005200bc2bc80ca800f01a400680130612027c42e882b006e174400b83d700a6243c764803500661014007808f0412004c08a8309006e001c00acc69081a3214307838a800f08c41738203013e21743db879d10b6008c2c78007040216e434b808515f6060454b801504a5001e118830d04a239645c480fb03022bec20580c5049a001a01ac309013e2174415890f0bde004c08a800d06de00dc746809f10c21f8c321800f0af2276409f8035085e12fc0bf40178612027c42e85ef00260454006836f011e1e7441580370c8601dc1018051041a3c8c3da801718bd01de01b809101520664184830d013e21743ce808f0026045450c835700ee240400381ed013204fc04982f705aa025a049c357000e045418691c9229a03ec049409992020d5c0b081b0812f4724049c3d907c202e414f91b280ef00dc05180a9014e01da048c0370c8626aa00bc5791b4a005a035c03700f211da021c39b021217ca009c6270dae144c01b801300fa01aa009c08f0612027c42e879d006e189c23b80430b1e1c2438180131929010e0218627011e0bbc363408f82420c2404f8861006e1b5c4bb839b0c8633941a88121077e0ed426c867b0c8e3ce43e540378e0600dc184809f10ba0084090808f0bea1f2a047c121011e0c247c8809f10ba1e740108b33169a28ac30781d1171e2b543138e9d022a2d8c778840d16dd00de3818091006e40f2048c08f0612027c42e882b1e46080c09d8098811f21b41848021013e21742fa85ac810b1ae41b640838a76064203ac12117c900ee0ee803b02b601d48fe893680eb00ec0b0803b010a0744041815f043201d4005862f014e29d2041c03b200600ec04180350a1a431a041c085073600ec090808303a21b5c00c802912a20514689862a810b1c2c38180ea81073bc401d407d83a2020c372839d05224c1c14c80a500fa04a412683bf0c4e0acc12b80a104aa0ef203ec0830dca0e741489307053202946c182770e3a021438a829f077611540378655242e2554327938700f9020e1258083010b1c8c010800d0dc6075c1ce83bf0416296405280a908aa167c0bd40838776160a03ec49b015d01ee00f81dd175501e6321857500b501ce3da858f0406020a000c001037901c600086be80db0004114406b800230b202fc00115e9016e000924080b300044924057800207f2027c00103e9012e00086f6808718a4021821e80932fe41688c968087070c4e8821e807b161c01e40418dae2ddc08e8892807f186c0908703085100f6184909d0077077404740398c860e6c3cf90370c1e0c1c589402d8c7a02a4086857d071e1302013c3df022900561d2844a80270004071400d801a004c026808680270134453400d8e060212000c0010d5e009c0278001002601f40938015001a1a2c35586af0d22093430a82451e8e15140788aa6804f0004009807d024e093402b40138026000401380150d161aac357869103ba05bc01f40278002))) (q (ReplayFast.packedGroup 5 0x66400b40018066003c00c86e70da6141c010804500021acc0024021804200cc2bd8f91258100860198579001e15ec1d58020802f000c8a58bcd005a005a010c0330af615cc5e680330ae600ac0018021005b081c5bb402b801e452a010c0330af2003c00686f5002f00b46c38021002e00ac82c402d80420604893802b86a6001200cc0330af200342bd86f5001e0234015801901162f0c1118359005a21f401a80371b9a1ec2019c359006649dc00240339d42322c77881008063141c78f88d28053077400dc04d0009005e00b80950035009602880328047108408a401f885a045200ac40d0229004e2ab811480230f7408a400985a20b3c00a400792a60024003807909ca05ac00892cd01462e4406840118012001c03c81d70016189c031903703ba14740a0824d0df1001e004800b0c4e186c31e803d07fe001c81b80b500b6093439640078012077c31e80110cf6191c30d8627001600f400481d700060e6c81382510c22001a008c00903ae0e6c31e84dd09de27748134009800a002c31381150c36000c1cd863d1ffe07440ec860f008e0044009867b0c8e0aec0038009076e3d341b8805f106e0c1400f861107be22f200fc39b0c7a19ac13b825103d60a941b98295254e092c61f82c705261e4c16140139ffe0e6c0e8800b12a618f415580a10096053c26c857e80230e6c313800b06d200844a9801102b60584009822700e1004e1cd862700160da401080111f22074404c80248023236c01f400b8c4e0454009800b0102004430780470086103438380328023189c009800b0042018c1cd863d06c6077400f8327143202b2005c00b0021007e0378bcb136e066c6404011803e004c1cd863d000a076430780470052138405084bf009640840a780251e3200343138063022a186c001800704ea00443838313004500a6002836903b2007c009862700c6045430d80030736254c3238929000e296401c8011004a1c1c128802307ba184200fc013206e0da43d5903706d2160c91f82e880231e7c003861b000616f431e803102362f2c008803b003d0046006843d0b7a18f4008811507ba00a43f8883d1a5e3da44b640299022243200fc031001a10f400f80330b3a014c281856b10323c3437e80290762475a029c03310f200c2001c00300f50126001804880a3000c4f64047800604aa021c0030671010600180dc807f000c0bc403d8006083a01dc003024900de00188fc806b000c4b1403380063562018c00319fd00b600188d88053000c61740238006344200fc0031b55006e0018c58802f000c5a5401580063002003c003000e368c005c003010d001e00187071b95) (q (ReplayFast.packedGroup 4 0x2e3b9802d0056007c00181dd005e00b41b4800d005a49dc3b980071b76002c0ee802b003200c409a914b179a02540119060801b002c25f802d03ba1dcc003927700560064000824f0c1e1d1401883ab001a452a018c773003e000c0008ce70f3e002672d83d702260022015c01900c5002e00c806300560064018802d00160774278400b805600c401692770ee6007c001801900160774008d14b026a00bc5e68011064100c62bc80310906322a018c57900b200b42bc8773003e000c0008ce71d420f5c08980090ee6144a004c00703ba452c5bb802f1be6002469a402b8ee6007c001802b0af20484018806719ce3a841eb811303ba01045bb8f15005e1c1c31d80590bb6012469a4031803607740908773003e000c1b49169005f2ddc78a8207000e452a015c02b005b1dcc002402b8ee6007c001801924ee00ac57c8ead191604cc09886f10dea00b40598bcd22962ddc09a801105c100b693b829903b20ae2015c01900c60f5c3b99277003e000c0ee8bcd0056452c5bb8135040e0c82015c77300163c52010c01f003200c200fc61b002d007601780aa8033189c00bc029001f1dcc78a400d9a82267c00f8bf28003000430f8ef1000900060908359000200bc00e850700661b9c00785790af602cc369804f00ae00342b986f512e6) (ReplayFast.packedGroup 3 0x4d00523c543078029043e00a40008015008d000600180010049000e006800503a2189c30d800b001207740098003004e0484006800710460e3454982b51f69002e0ee88bc801300140ee800d000a189c30d8003004e0744090914f02422ddc0178bcd1a3e1a12000c7730002001c00b4001803607743b9802d003e00ac007800b0006000400e80110012339a008c001001e002c015802d003a2de400f836924ee01143b980030032008400886f1048e12fc33d81d900b9007693b801f00321e7c1c8846d1d5a00741bd400b8016005a006c0291e29)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40378 : (runProg 6 (evenMask 217) (s40378,get4 s40378 0) p40378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h35 h64 h79 h80 h84 h88 h96 h99 h108 h109 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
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
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s40378 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,Z6857,(R u1 Z4 1)⟩,⟨Z859,(R Z4735 u12 12),Z859,Z859⟩,⟨Z1760,Z5429,Z1760,Z1760⟩,⟨Z2657,(R Z6014 u108 108),Z2657,Z2657⟩⟩,⟨⟨Z194,(R Z4008 u12 12),(R Z6987 u88 88),Z194⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4860 u12 12) u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1961,Z5574,Z1961,Z1961⟩,⟨(R u57 Z2941 57),(R Z6218 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4311 u127 127),(R Z7223 u108 108),(R u65 Z418 65)⟩,⟨Z1328,(R Z5028 u127 127),Z1328,Z1328⟩,⟨(R u57 Z2089 57),(R Z5737 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3231,Z6470,Z3231,Z3231⟩⟩,⟨⟨Z609,(R Z4586 u127 127),(R Z7578 u88 88),Z609⟩,⟨Z1476,(R Z5297 u127 127),Z1476,Z1476⟩,⟨Z2401,(R (R Z5831 u109 109) u127 127),Z2401,Z2401⟩,⟨Z3519,Z6686,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3754,Z6888,(R u65 Z24 65)⟩,⟨(R u84 Z906 84),(R Z4777 u12 12),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u35 Z1823 35),(R Z5481 u109 109),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6056,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z287,Z4062,Z7026,Z287⟩,⟨(R u7 Z1137 7),(R (R (R Z4879 u12 12) u109 109) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),Z5663,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),Z6276,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z469,Z4386,Z7291,Z469⟩,⟨Z1373,Z5054,Z1373,Z1373⟩,⟨Z2180,(R (R Z5767 u109 109) u127 127),Z2180,Z2180⟩,⟨Z3327,(R Z6514 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4631 u109 109),(R (R Z7639 u88 88) u108 108),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1545 126),Z5337,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5847 u117 117),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3568,Z6723,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3808,(R Z6913 u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z1004 84),(R Z4797 u12 12),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1885,(R Z5504 u117 117),Z1885,Z1885⟩,⟨(R u126 Z2816 126),Z6106,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4215,Z7099,(R u7 Z314 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z4898 u12 12) u117 117),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2041,(R (R Z5686 u109 109) u127 127),Z2041,Z2041⟩,⟨(R u57 Z3031 57),Z6382,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z489,Z4494,(R Z7343 u88 88),Z489⟩,⟨Z1398,Z5223,Z1398,Z1398⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5788 u127 127),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3384,(R Z6556 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z703,Z4667,Z7738,Z703⟩,⟨Z1659,(R Z5381 u127 127),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z5866,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3606,Z6759,Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z87,Z3862,(R Z6955 u108 108),Z87⟩,⟨Z1046,(R Z4838 u12 12),Z1046,Z1046⟩,⟨Z1931,Z5548,Z1931,Z1931⟩,⟨(R (R Z2873 u117 117) u127 127),Z6152,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4260,(R Z7141 u108 108),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),Z4977,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2068,(R Z5706 u127 127),Z2068,Z2068⟩,⟨(R (R Z3120 u108 108) u128 128),Z6420,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R Z541 u79 79),Z4547,Z7507,(R Z541 u79 79)⟩,⟨(R u96 Z1433 96),Z5275,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2266 u12 12),Z5809,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3443,Z6610,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R Z4707 u127 127),Z7834,(R u80 (R Z806 u79 79) 80)⟩,⟨Z1728,Z5405,Z1728,Z1728⟩,⟨(R u116 Z2598 116),Z5978,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3651,Z6819,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3713,Z6862,(R u1 Z12 1)⟩,⟨Z884,(R Z4741 u12 12),Z884,Z884⟩,⟨Z1764,(R Z5446 u109 109),Z1764,Z1764⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6026,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4020 u12 12) u109 109),Z6995,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R (R Z4864 u12 12) u117 117),Z1112,Z1112⟩,⟨Z1966,Z5579,Z1966,Z1966⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6232,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z4332,(R Z7234 u108 108),(R u65 Z427 65)⟩,⟨Z1339,Z5040,Z1339,Z1339⟩,⟨(R u121 Z2117 121),(R Z5748 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6480 u108 108),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z620,Z4602,Z7592,Z620⟩,⟨Z1495,(R Z5303 u117 117),Z1495,Z1495⟩,⟨Z2412,(R Z5835 u109 109),Z2412,Z2412⟩,⟨Z3530,(R Z6698 u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,Z6892,(R u65 Z28 65)⟩,⟨(R (R Z940 u3 3) u20 20),(R Z4782 u12 12),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1831,Z5488,Z1831,Z1831⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6064,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z293,Z4086,Z7045,Z293⟩,⟨(R u7 Z1145 7),(R Z4884 u12 12),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),Z5669,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),Z6292,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z476,(R Z4406 u117 117),Z7314,Z476⟩,⟨Z1381,Z5201,Z1381,Z1381⟩,⟨Z2187,Z5772,Z2187,Z2187⟩,⟨Z3351,(R Z6522 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z679 80),(R Z4640 u109 109),Z7654,(R u80 Z679 80)⟩,⟨Z1569,Z5356,Z1569,Z1569⟩,⟨(R u64 Z2460 64),(R Z5851 u127 127),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3581,Z6731,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R Z6921 u88 88),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4804 u12 12),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1895,(R Z5508 u127 127),Z1895,Z1895⟩,⟨Z2826,Z6120,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z318 71),Z4235,Z7110,(R u71 Z318 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z4902 u12 12) u127 127),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2047,Z5691,Z2047,Z2047⟩,⟨(R u121 Z3046 121),Z6392,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,Z4508,Z7356,Z493⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),(R Z5231 u117 117),(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨(R Z2241 u99 99),(R (R Z5792 u109 109) u117 117),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3390,Z6568,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),(R Z4672 u127 127),(R Z7744 u108 108),(R u7 Z722 7)⟩,⟨(R u35 (R u1 Z1674 1) 35),(R Z5390 u109 109),(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,⟨(R u121 Z2542 121),(R (R Z5870 u117 117) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,Z6767,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z6961,Z141⟩,⟨Z1054,(R Z4842 u12 12),Z1054,Z1054⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5555 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6172,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4278,Z7151,(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),Z5000,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2072,Z5715,Z2072,Z2072⟩,⟨(R u126 Z3199 126),(R Z6434 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 Z573 80),Z4554,Z7526,(R u80 Z573 80)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5280,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2313,(R Z5815 u127 127),Z2313,Z2313⟩,⟨Z3455,Z6620,Z3455,Z3455⟩⟩,⟨⟨(R u1 Z819 1),(R Z4716 u117 117),(R Z7850 u108 108),(R u1 Z819 1)⟩,⟨Z1736,Z5409,Z1736,Z1736⟩,⟨(R u35 Z2625 35),(R Z5986 u88 88),(R u35 Z2625 35),(R u35 Z2625 35)⟩,⟨Z3665,(R Z6829 u88 88),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,Z6875,(R u1 Z16 1)⟩,⟨(R u84 Z894 84),(R Z4746 u12 12),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u35 (R Z1788 u3 3) 35),Z5457,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨(R u116 Z2700 116),Z6034,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4038 u12 12),Z7003,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u88 88),(R (R Z4868 u12 12) u109 109),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z1972,(R (R Z5583 u117 117) u127 127),Z1972,Z1972⟩,⟨(R u121 Z2952 121),(R Z6250 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z436,Z4350,Z7262,Z436⟩,⟨Z1347,(R Z5046 u127 127),Z1347,Z1347⟩,⟨Z2136,(R Z5752 u127 127),Z2136,Z2136⟩,⟨Z3318,Z6492,Z3318,Z3318⟩⟩,⟨⟨Z625,Z4610,Z7602,Z625⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5307 u117 117),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2423,(R Z5839 u117 117),Z2423,Z2423⟩,⟨Z3545,Z6713,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,(R Z6897 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z945 84),(R Z4789 u12 12),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 Z1856 116),(R Z5493 u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6080,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z297,(R Z4108 u117 117),Z7059,Z297⟩,⟨(R u71 Z1167 71),(R (R Z4888 u12 12) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),Z5673,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6356,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z481,Z4414,Z7326,Z481⟩,⟨Z1387,Z5206,Z1387,Z1387⟩,⟨(R u35 Z2194 35),Z5777,(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨Z3357,Z6534,Z3357,Z3357⟩⟩,⟨⟨Z683,(R (R Z4648 u109 109) u127 127),(R Z7682 u108 108),Z683⟩,⟨(R u96 Z1580 96),Z5363,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u80 Z2484 80),(R Z5858 u117 117),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3586,Z6743,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,Z6927,(R u65 Z64 65)⟩,⟨Z1023,(R (R Z4812 u12 12) u127 127),Z1023,Z1023⟩,⟨(R Z1919 u109 109),Z5529,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2836,(R Z6128 u88 88),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z325 71),(R Z4240 u117 117),(R Z7120 u88 88),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),Z4932,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2055,(R Z5698 u117 117),Z2055,Z2055⟩,⟨(R u121 Z3059 121),Z6404,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z4524 u109 109),(R Z7366 u108 108),(R (R Z517 u3 3) u12 12)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5249,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2247,Z5796,Z2247,Z2247⟩,⟨Z3420,Z6582,Z3420,Z3420⟩⟩,⟨⟨(R u96 (R u80 Z796 80) 96),Z4684,Z7760,(R u96 (R u80 Z796 80) 96)⟩,⟨(R u65 Z1703 65),(R (R Z5396 u109 109) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z5956,Z2560,Z2560⟩,⟨Z3633,(R Z6775 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z3939,Z6972,(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R Z1073 u117 117),(R Z4847 u12 12),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1952,(R Z5559 u109 109),Z1952,Z1952⟩,⟨Z2888,(R Z6190 u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4295,(R Z7167 u108 108),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1296,Z5014,Z1296,Z1296⟩,⟨Z2077,Z5723,Z2077,Z2077⟩,⟨(R u126 Z3207 126),Z6448,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 Z578 80),Z4567,Z7543,(R u80 Z578 80)⟩,⟨Z1447,(R Z5285 u109 109),Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5821 u109 109),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3491,Z6656,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z843 65),Z4723,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1746,(R Z5413 u117 117),Z1746,Z1746⟩,⟨(R u35 Z2632 35),Z5994,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3674,Z6839,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,Z6882,(R u65 Z20 65)⟩,⟨(R u84 Z902 84),(R Z4769 u12 12),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1818,(R Z5472 u127 127),Z1818,Z1818⟩,⟨(R u116 Z2704 116),Z6048,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z269,(R Z4044 u12 12),Z7015,Z269⟩,⟨(R Z1128 u88 88),(R Z4873 u12 12),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z1976,Z5656,Z1976,Z1976⟩,⟨(R u121 Z2956 121),Z6260,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4363,(R Z7283 u108 108),(R Z461 u12 12)⟩,⟨Z1358,(R Z5050 u127 127),Z1358,Z1358⟩,⟨(R (R Z2159 u46 46) u58 58),Z5759,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3322,(R Z6500 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R Z650 u109 109),(R Z4619 u127 127),Z7624,(R Z650 u109 109)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5311 u127 127),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2432,(R Z5843 u117 117),Z2432,Z2432⟩,⟨Z3551,Z6718,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3801,Z6903,(R u1 Z36 1)⟩,⟨Z969,(R Z4793 u12 12),Z969,Z969⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5499 u117 117),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u126 Z2809 126),Z6092,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4120 u127 127),Z7089,(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R (R Z4893 u12 12) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),(R Z5679 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),Z6368,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z485,Z4478,Z7334,Z485⟩,⟨Z1391,Z5217,Z1391,Z1391⟩,⟨(R u35 Z2207 35),(R Z5784 u117 117),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3375,Z6548,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z692 80),(R Z4660 u117 117),(R (R Z7708 u88 88) u108 108),(R u80 Z692 80)⟩,⟨(R u96 (R u80 Z1635 80) 96),Z5371,(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2507,(R Z5862 u127 127),Z2507,Z2507⟩,⟨Z3593,Z6752,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,Z6949,(R u65 Z68 65)⟩,⟨Z1032,(R (R Z4822 u12 12) u117 117),Z1032,Z1032⟩,⟨(R (R Z1923 u109 109) u117 117),Z5540,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2848,Z6136,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z332 71),Z4248,Z7129,(R u71 Z332 71)⟩,⟨(R u57 Z1253 57),Z4950,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2059,(R Z5702 u117 117),Z2059,Z2059⟩,⟨(R u64 Z3077 64),Z6412,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨Z523,(R Z4539 u117 117),Z7489,Z523⟩,⟨(R u84 Z1429 84),(R Z5257 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2254,Z5800,Z2254,Z2254⟩,⟨Z3427,Z6590,Z3427,Z3427⟩⟩,⟨⟨(R u96 (R u80 Z801 80) 96),(R Z4695 u117 117),(R Z7787 u108 108),(R u96 (R u80 Z801 80) 96)⟩,⟨Z1715,Z5400,Z1715,Z1715⟩,⟨(R (R Z2585 u54 54) u58 58),Z5964,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3644,Z6808,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z3988 u12 12),Z6977,(R u84 Z184 84)⟩,⟨Z1077,(R Z4856 u12 12),Z1077,Z1077⟩,⟨Z1956,(R (R Z5565 u109 109) u127 127),Z1956,Z1956⟩,⟨(R u116 Z2916 116),Z6200,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4306,Z7203,(R u1 Z389 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5022,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2081,Z5733,Z2081,Z2081⟩,⟨(R u64 Z3217 64),Z6456,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R u80 Z589 80),Z4580,(R Z7567 u88 88),(R u80 Z589 80)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5292,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),(R (R Z5827 u109 109) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,Z6672,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z851 65),(R Z4728 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1755,(R Z5417 u127 127),Z1755,Z1755⟩,⟨(R u116 Z2644 116),Z6006,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3690,(R Z6844 u108 108),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,Z6858,(R u1 Z5 1)⟩,⟨Z864,(R Z4736 u12 12),Z864,Z864⟩,⟨Z1761,(R Z5430 u127 127),Z1761,Z1761⟩,⟨(R Z2665 u99 99),(R Z6016 u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4010 u12 12),(R (R Z6988 u88 88) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4861 u12 12),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1962,Z5575,Z1962,Z1962⟩,⟨(R u57 Z2945 57),(R Z6220 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4316,(R Z7227 u88 88),(R u65 Z421 65)⟩,⟨Z1331,Z5036,Z1331,Z1331⟩,⟨(R u57 Z2095 57),Z5741,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6472,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z612,(R Z4590 u109 109),Z7588,Z612⟩,⟨Z1484,Z5300,Z1484,Z1484⟩,⟨Z2402,(R (R Z5832 u109 109) u117 117),Z2402,Z2402⟩,⟨Z3521,Z6688,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3756,Z6889,(R u65 Z25 65)⟩,⟨Z915,(R Z4779 u12 12),Z915,Z915⟩,⟨(R u35 Z1825 35),(R Z5483 u109 109),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u116 Z2709 116),(R Z6058 u88 88),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z289,Z4064,(R Z7027 u108 108),Z289⟩,⟨(R u7 Z1139 7),(R (R Z4881 u12 12) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),Z5665,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z6280 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z470,(R Z4392 u109 109),Z7308,Z470⟩,⟨Z1375,(R Z5055 u127 127),Z1375,Z1375⟩,⟨(R Z2183 u108 108),Z5768,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3328,(R Z6516 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4635 u109 109) u117 117),Z7643,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z5338,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z5848 u117 117),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3569,Z6725,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3809,Z6918,(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z4798 u12 12) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1888,(R (R Z5505 u117 117) u127 127),Z1888,Z1888⟩,⟨(R u126 Z2818 126),Z6108,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4218,Z7101,(R u7 Z315 7)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z4899 u12 12) u117 117),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2042,Z5687,Z2042,Z2042⟩,⟨(R u57 Z3032 57),Z6384,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z490,Z4495,(R (R Z7349 u88 88) u108 108),Z490⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),Z5226,(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨(R Z2238 u108 108),(R Z5789 u109 109),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3385,Z6558,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),Z4668,Z7740,(R u7 Z716 7)⟩,⟨(R u35 (R u1 Z1663 1) 35),Z5383,(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R u57 Z2521 57),(R Z5867 u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3608,(R Z6760 u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,Z6956,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,(R Z4839 u12 12),Z1047,Z1047⟩,⟨Z1937,Z5549,Z1937,Z1937⟩,⟨(R Z2874 u117 117),(R Z6154 u108 108),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z338 7),Z4271,Z7146,(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),Z4991,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2069,(R Z5707 u127 127),Z2069,Z2069⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6428,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z543,Z4548,(R Z7508 u108 108),Z543⟩,⟨(R u84 Z1434 84),(R Z5276 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2267 u12 12),(R Z5810 u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3445,Z6612,Z3445,Z3445⟩⟩,⟨⟨Z811,(R Z4711 u117 117),(R Z7837 u108 108),Z811⟩,⟨Z1729,Z5406,Z1729,Z1729⟩,⟨(R u116 Z2602 116),Z5980,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3656,Z6821,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3715,Z6869,(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R Z4742 u12 12),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u35 Z1767 35),Z5447,(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨(R u116 Z2697 116),Z6028,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4022 u12 12),Z6996,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,(R Z4865 u12 12),Z1119,Z1119⟩,⟨Z1968,(R Z5580 u127 127),Z1968,Z1968⟩,⟨(R u121 Z2949 121),Z6240,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4336,(R (R Z7244 u88 88) u108 108),(R u65 Z428 65)⟩,⟨Z1340,(R Z5041 u127 127),Z1340,Z1340⟩,⟨(R u121 Z2119 121),(R (R Z5749 u117 117) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6482,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z621,Z4603,(R Z7593 u108 108),Z621⟩,⟨Z1496,Z5304,Z1496,Z1496⟩,⟨Z2413,(R (R Z5836 u109 109) u127 127),Z2413,Z2413⟩,⟨Z3531,(R Z6700 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,Z6893,(R u65 Z29 65)⟩,⟨(R (R Z942 u3 3) u20 20),(R (R Z4783 u12 12) u127 127),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1833,Z5489,Z1833,Z1833⟩,⟨(R u116 Z2713 116),Z6066,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z294,(R Z4092 u109 109),(R Z7049 u108 108),Z294⟩,⟨(R u7 Z1146 7),(R (R Z4885 u12 12) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u35 (R u7 Z1995 7) 35),Z5670,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6350,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z478,(R Z4408 u117 117),(R Z7316 u108 108),Z478⟩,⟨Z1384,Z5202,Z1384,Z1384⟩,⟨(R Z2188 u108 108),(R Z5773 u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3352,(R Z6524 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z680 80),(R Z4642 u109 109),Z7666,(R u80 Z680 80)⟩,⟨(R Z1574 u32 32),(R Z5359 u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u64 Z2462 64),(R Z5852 u127 127),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3582,Z6735,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,Z6922,(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4807 u12 12),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1897,(R Z5524 u109 109),Z1897,Z1897⟩,⟨Z2827,Z6122,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z319 71),Z4236,Z7112,(R u71 Z319 71)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z4903 u12 12) u127 127),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2052,(R Z5692 u127 127),Z2052,Z2052⟩,⟨(R u121 Z3047 121),Z6398,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z512,(R Z4510 u127 127),Z7357,Z512⟩,⟨(R u96 Z1421 96),Z5233,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2243,(R Z5793 u109 109),Z2243,Z2243⟩,⟨Z3412,Z6570,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z723 7),Z4675,Z7754,(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5392 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,Z6769,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R Z3895 u12 12),Z6965,(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨Z1070,(R Z4843 u12 12),Z1070,Z1070⟩,⟨(R (R Z1949 u46 46) u54 54),Z5556,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2878,Z6180,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z361 71),(R Z4283 u109 109),Z7158,(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),(R Z5001 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2073,(R Z5716 u127 127),Z2073,Z2073⟩,⟨(R u126 Z3204 126),(R Z6436 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z574,(R Z4560 u109 109),(R Z7527 u108 108),Z574⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5281 u117 117),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5816 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3456,Z6626,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4718 u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1739,Z5410,Z1739,Z1739⟩,⟨Z2626,(R Z5988 u88 88),Z2626,Z2626⟩,⟨Z3666,(R Z6831 u88 88),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,Z6877,(R u1 Z17 1)⟩,⟨Z897,(R Z4748 u12 12),Z897,Z897⟩,⟨(R u35 (R Z1789 u3 3) 35),(R Z5463 u127 127),(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6036,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z247,(R Z4039 u12 12),(R Z7005 u108 108),Z247⟩,⟨(R Z1125 u88 88),(R Z4869 u12 12),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z1973,Z5584,Z1973,Z1973⟩,⟨(R u121 Z2953 121),(R Z6252 u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z440,(R Z4354 u117 117),Z7264,Z440⟩,⟨Z1349,(R Z5047 u117 117),Z1349,Z1349⟩,⟨Z2138,Z5754,Z2138,Z2138⟩,⟨Z3319,(R Z6494 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z631,Z4614,Z7604,Z631⟩,⟨(R u126 Z1533 126),(R Z5308 u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2425,Z5840,Z2425,Z2425⟩,⟨Z3546,Z6714,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,Z6898,(R u65 Z33 65)⟩,⟨(R u84 Z948 84),(R Z4790 u12 12),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1857,Z5496,Z1857,Z1857⟩,⟨(R (R Z2743 u54 54) u61 61),Z6082,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z298,Z4114,Z7060,Z298⟩,⟨(R u71 Z1169 71),(R Z4889 u12 12),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2012 71),(R Z5676 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,(R Z6358 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z482,Z4415,Z7329,Z482⟩,⟨Z1388,(R Z5207 u127 127),Z1388,Z1388⟩,⟨Z2196,(R Z5778 u127 127),Z2196,Z2196⟩,⟨Z3359,Z6536,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z689 80),Z4654,(R (R Z7693 u88 88) u108 108),(R u80 Z689 80)⟩,⟨(R u96 Z1581 96),Z5366,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u80 Z2489 80),(R (R Z5859 u117 117) u127 127),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3587,(R Z6744 u108 108),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3839,(R Z6928 u108 108),(R u65 Z65 65)⟩,⟨Z1025,(R Z4816 u12 12),Z1025,Z1025⟩,⟨(R Z1920 u117 117),Z5530,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2838,Z6130,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z326 71),Z4243,(R Z7122 u88 88),(R u71 Z326 71)⟩,⟨(R u57 Z1244 57),Z4935,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2056,Z5699,Z2056,Z2056⟩,⟨(R u121 Z3060 121),(R Z6406 u88 88),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z4528,Z7387,(R (R Z518 u3 3) u12 12)⟩,⟨(R u96 Z1426 96),Z5251,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2248,Z5797,Z2248,Z2248⟩,⟨Z3422,Z6584,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z797 80),Z4687,(R Z7763 u108 108),(R u80 Z797 80)⟩,⟨(R u65 Z1704 65),Z5397,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5958,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3635,Z6794,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R Z3976 u12 12),Z6973,(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R Z1074 u117 117),(R (R Z4848 u12 12) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1953,(R Z5561 u109 109),Z1953,Z1953⟩,⟨(R u64 Z2898 64),(R Z6192 u88 88),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4299 u117 117),(R Z7169 u108 108),(R u71 Z367 71)⟩,⟨Z1302,Z5018,Z1302,Z1302⟩,⟨Z2078,(R Z5724 u127 127),Z2078,Z2078⟩,⟨(R u126 Z3208 126),(R Z6450 u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z580,Z4571,Z7545,Z580⟩,⟨Z1459,(R Z5287 u109 109),Z1459,Z1459⟩,⟨(R u126 Z2386 126),(R (R Z5822 u109 109) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,(R Z6658 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z845 65),Z4724,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1749,(R (R Z5414 u117 117) u127 127),Z1749,Z1749⟩,⟨(R Z2635 u52 52),Z5996,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3675,Z6840,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,Z6884,(R u65 Z21 65)⟩,⟨(R u84 Z903 84),(R Z4772 u12 12),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u35 Z1819 35),Z5474,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6050,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z270,(R (R Z4046 u12 12) u127 127),Z7022,Z270⟩,⟨Z1129,(R Z4874 u12 12),Z1129,Z1129⟩,⟨Z1977,Z5660,Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z6264,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4364,Z7284,(R Z462 u12 12)⟩,⟨Z1363,(R Z5051 u117 117),Z1363,Z1363⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5760 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3324,(R Z6502 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4620 u127 127),(R Z7627 u108 108),(R (R Z651 u79 79) u109 109)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5312 u127 127),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R Z2449 u79 79) u109 109),Z5844,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3563,Z6719,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3803,Z6905,(R u1 Z37 1)⟩,⟨(R u84 Z998 84),(R Z4794 u12 12),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1871,Z5500,Z1871,Z1871⟩,⟨(R u126 Z2812 126),Z6100,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4200,Z7095,(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R Z4895 u12 12),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),(R Z5680 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z6370,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z486,Z4486,Z7337,Z486⟩,⟨Z1392,(R Z5218 u117 117),Z1392,Z1392⟩,⟨Z2228,(R (R Z5785 u117 117) u127 127),Z2228,Z2228⟩,⟨Z3378,Z6550,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z693 80),Z4663,(R (R Z7719 u88 88) u108 108),(R u80 Z693 80)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5372 u127 127),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u57 Z2509 57),(R Z5863 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,(R Z6753 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,Z6951,(R u65 Z69 65)⟩,⟨Z1034,(R Z4823 u12 12),Z1034,Z1034⟩,⟨Z1924,(R Z5541 u127 127),Z1924,Z1924⟩,⟨Z2849,Z6138,Z2849,Z2849⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4251 u127 127),Z7132,(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1254 57),(R Z4951 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2061,(R Z5703 u117 117),Z2061,Z2061⟩,⟨(R u64 Z3078 64),Z6414,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z529,(R Z4540 u117 117),Z7491,Z529⟩,⟨Z1430,Z5258,Z1430,Z1430⟩,⟨Z2256,(R Z5801 u127 127),Z2256,Z2256⟩,⟨Z3428,Z6592,Z3428,Z3428⟩⟩,⟨⟨(R u80 Z802 80),Z4699,(R Z7808 u108 108),(R u80 Z802 80)⟩,⟨Z1723,Z5401,Z1723,Z1723⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5968,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3645,Z6813,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z3992 u12 12),(R Z6978 u108 108),(R u84 Z186 84)⟩,⟨Z1079,(R Z4857 u12 12),Z1079,Z1079⟩,⟨Z1957,Z5569,Z1957,Z1957⟩,⟨(R (R Z2928 u88 88) u128 128),Z6204,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4307,(R Z7204 u88 88),(R u1 Z392 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5025 u117 117),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2082,(R Z5734 u117 117),Z2082,Z2082⟩,⟨(R u64 Z3219 64),Z6460,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z596 u108 108),Z4582,Z7568,(R Z596 u108 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5294 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),(R (R Z5828 u109 109) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,(R Z6674 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z853 65),(R Z4730 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,Z5424,Z1756,Z1756⟩,⟨(R u116 Z2646 116),Z6008,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3691,Z6845,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,(R Z6859 u108 108),(R u1 Z6 1)⟩,⟨Z873,(R Z4737 u12 12),Z873,Z873⟩,⟨Z1762,Z5444,Z1762,Z1762⟩,⟨(R u116 Z2693 116),Z6018,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4012 u12 12),Z6992,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4862 u12 12),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1963,(R Z5577 u117 117),Z1963,Z1963⟩,⟨(R u57 Z2946 57),Z6222,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4322,Z7229,(R u65 Z422 65)⟩,⟨Z1336,Z5037,Z1336,Z1336⟩,⟨(R u57 Z2100 57),(R Z5742 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6474,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z615,Z4594,Z7589,Z615⟩,⟨Z1485,Z5301,Z1485,Z1485⟩,⟨Z2404,(R (R Z5833 u109 109) u117 117),Z2404,Z2404⟩,⟨Z3524,(R Z6690 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3757,(R Z6890 u88 88),(R u65 Z26 65)⟩,⟨Z935,(R (R Z4780 u12 12) u117 117),Z935,Z935⟩,⟨(R u35 Z1827 35),(R (R Z5484 u109 109) u117 117),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6060 u88 88),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z290,Z4068,(R Z7031 u108 108),Z290⟩,⟨(R u7 Z1141 7),(R (R (R Z4882 u12 12) u109 109) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u35 (R u7 Z1990 7) 35),Z5666,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R u121 Z2962 121),Z6282,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z472,Z4396,(R Z7309 u88 88),Z472⟩,⟨Z1378,(R Z5056 u127 127),Z1378,Z1378⟩,⟨(R Z2185 u108 108),(R Z5770 u117 117),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3333,(R (R Z6518 u88 88) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4636 u109 109) u117 117),(R Z7648 u108 108),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,(R Z5339 u127 127),Z1553,Z1553⟩,⟨Z2454,(R (R Z5849 u117 117) u127 127),Z2454,Z2454⟩,⟨Z3570,Z6726,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,Z6919,(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4802 u12 12),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1893,Z5506,Z1893,Z1893⟩,⟨(R Z2821 u117 117),Z6114,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4222 u109 109),(R Z7103 u108 108),(R u7 Z316 7)⟩,⟨(R Z1205 u20 20),(R (R (R Z4900 u12 12) u117 117) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2043,(R Z5689 u117 117),Z2043,Z2043⟩,⟨(R u57 Z3033 57),(R Z6386 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z491,Z4502,Z7353,Z491⟩,⟨(R (R Z1416 u20 20) u32 32),(R Z5227 u109 109),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5790 u109 109),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3386,Z6560,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),(R Z4670 u127 127),Z7742,(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5388,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),(R Z5868 u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3609,Z6761,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,Z6958,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R Z4840 u12 12),Z1049,Z1049⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5550 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6156 u108 108),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4272,Z7147,(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),Z4992,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2070,Z5708,Z2070,Z2070⟩,⟨(R u126 Z3197 126),Z6430,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4551 u127 127),(R Z7517 u88 88),(R Z544 u79 79)⟩,⟨(R u84 Z1435 84),(R Z5277 u109 109),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2308,(R Z5812 u117 117),Z2308,Z2308⟩,⟨Z3446,(R Z6614 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),(R Z4712 u117 117),(R Z7843 u108 108),(R u1 Z814 1)⟩,⟨Z1734,(R Z5407 u127 127),Z1734,Z1734⟩,⟨Z2611,Z5982,Z2611,Z2611⟩,⟨Z3661,Z6824,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3725,(R Z6870 u108 108),(R u1 Z14 1)⟩,⟨(R u84 Z891 84),(R (R Z4743 u12 12) u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u35 Z1773 35),Z5452,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u116 Z2698 116),Z6030,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4024 u12 12),(R Z6997 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R Z4866 u12 12),Z1121,Z1121⟩,⟨Z1969,(R Z5581 u117 117),Z1969,Z1969⟩,⟨(R u121 Z2950 121),Z6244,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4340 u109 109),(R Z7253 u108 108),(R u65 Z430 65)⟩,⟨Z1341,Z5044,Z1341,Z1341⟩,⟨(R u121 Z2123 121),Z5750,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6484,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z623,(R Z4607 u117 117),Z7594,Z623⟩,⟨Z1497,Z5305,Z1497,Z1497⟩,⟨Z2415,(R (R Z5837 u109 109) u127 127),Z2415,Z2415⟩,⟨Z3533,Z6706,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,Z6895,(R u65 Z30 65)⟩,⟨(R Z943 u3 3),(R Z4785 u12 12),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1836,Z5491,Z1836,Z1836⟩,⟨Z2735,Z6068,Z2735,Z2735⟩⟩,⟨⟨Z295,Z4096,(R Z7057 u88 88),Z295⟩,⟨(R u7 Z1148 7),(R Z4886 u12 12),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u35 (R u7 Z1996 7) 35),(R Z5671 u127 127),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6352,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z479,Z4411,Z7320,Z479⟩,⟨Z1385,Z5203,Z1385,Z1385⟩,⟨Z2189,Z5774,Z2189,Z2189⟩,⟨Z3353,(R Z6530 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z681 80),(R Z4643 u109 109),(R Z7674 u108 108),(R u80 Z681 80)⟩,⟨(R Z1577 u32 32),Z5361,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u64 Z2471 64),Z5855,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3583,Z6738,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,Z6923,(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z4809 u12 12) u117 117),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1898,Z5525,Z1898,Z1898⟩,⟨Z2830,Z6124,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z321 71),(R Z4238 u117 117),(R Z7114 u108 108),(R u71 Z321 71)⟩,⟨Z1235,Z4925,Z1235,Z1235⟩,⟨Z2053,Z5696,Z2053,Z2053⟩,⟨(R u121 Z3048 121),Z6400,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z4511 u127 127),(R Z7358 u108 108),(R (R Z514 u3 3) u12 12)⟩,⟨Z1423,(R Z5234 u127 127),Z1423,Z1423⟩,⟨Z2244,(R Z5794 u109 109),Z2244,Z2244⟩,⟨Z3413,Z6572,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z725 7),(R Z4679 u117 117),(R Z7755 u108 108),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5394 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R Z5872 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,Z6770,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z3915,Z6966,(R (R Z163 u3 3) u12 12)⟩,⟨(R Z1071 u117 117),(R (R Z4845 u12 12) u117 117),(R Z1071 u117 117),(R Z1071 u117 117)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5557,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u64 Z2886 64),Z6184,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4288,(R Z7159 u108 108),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1280 121),Z5010,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2074,(R Z5717 u109 109),Z2074,Z2074⟩,⟨(R u126 Z3205 126),Z6438,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z575,Z4562,Z7541,Z575⟩,⟨(R u96 Z1439 96),Z5283,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5817 u109 109),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3458,Z6628,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4719 u117 117) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1740,(R Z5411 u127 127),Z1740,Z1740⟩,⟨(R u35 Z2630 35),Z5990,(R u35 Z2630 35),(R u35 Z2630 35)⟩,⟨Z3668,(R Z6834 u88 88),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3733,(R Z6878 u108 108),(R (R u1 Z18 1) u3 3)⟩,⟨Z899,(R Z4749 u12 12),Z899,Z899⟩,⟨(R u35 (R Z1790 u3 3) 35),Z5466,(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6040,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z267,(R Z4040 u12 12),Z7011,Z267⟩,⟨(R Z1126 u88 88),(R Z4871 u12 12),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z1974,(R Z5585 u127 127),Z1974,Z1974⟩,⟨(R u121 Z2954 121),Z6254,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z458,(R Z4355 u117 117),Z7267,Z458⟩,⟨Z1352,Z5048,Z1352,Z1352⟩,⟨Z2151,(R Z5757 u117 117),Z2151,Z2151⟩,⟨Z3320,(R Z6496 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4615,(R Z7608 u108 108),(R (R Z647 u79 79) u109 109)⟩,⟨(R u126 Z1535 126),(R (R Z5309 u117 117) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2426,Z5841,Z2426,Z2426⟩,⟨Z3547,Z6715,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,Z6900,(R u65 Z34 65)⟩,⟨(R u84 Z950 84),(R (R Z4791 u12 12) u109 109),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u116 Z1860 116),Z5497,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6084,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z4115,(R Z7064 u108 108),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),(R Z4891 u12 12),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2013 71),Z5677,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),(R Z6360 u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z483,Z4416,(R Z7332 u88 88),Z483⟩,⟨Z1389,Z5215,Z1389,Z1389⟩,⟨(R u35 Z2197 35),Z5780,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z3372,Z6538,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z690 80),Z4655,(R Z7696 u88 88),(R u80 Z690 80)⟩,⟨(R u96 Z1584 96),(R Z5369 u117 117),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u80 Z2495 80),Z5860,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3589,Z6745,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,Z6929,(R u65 Z66 65)⟩,⟨Z1027,(R Z4817 u12 12),Z1027,Z1027⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5531 u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2839,Z6132,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z328 71),Z4244,(R (R Z7124 u88 88) u108 108),(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),(R Z4936 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2057,Z5700,Z2057,Z2057⟩,⟨(R Z3069 u127 127),(R Z6408 u88 88),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z519 u3 3),Z4531,(R Z7388 u108 108),(R Z519 u3 3)⟩,⟨(R u96 Z1427 96),Z5253,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2250,(R Z5798 u117 117),Z2250,Z2250⟩,⟨Z3424,(R Z6586 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z4688,(R Z7765 u108 108),(R u96 (R u80 Z798 80) 96)⟩,⟨(R Z1706 u99 99),Z5398,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5960,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3641,(R Z6795 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z3982 u12 12),Z6974,(R u84 Z181 84)⟩,⟨(R Z1075 u117 117),(R Z4852 u12 12),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1954,(R (R Z5562 u109 109) u117 117),Z1954,Z1954⟩,⟨(R u116 Z2905 116),Z6194,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4303,Z7176,(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5019,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2079,(R Z5725 u109 109),Z2079,Z2079⟩,⟨(R u126 Z3209 126),(R Z6452 u88 88),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4575 u117 117),(R Z7557 u108 108),(R u80 Z583 80)⟩,⟨Z1461,(R (R Z5288 u109 109) u117 117),Z1461,Z1461⟩,⟨(R u126 Z2388 126),(R Z5825 u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,(R Z6660 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z847 65),(R Z4726 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1752,Z5415,Z1752,Z1752⟩,⟨(R u116 Z2640 116),Z5998,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3677,Z6842,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,Z6885,(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R Z4774 u12 12),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u35 Z1820 35),Z5478,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u116 Z2706 116),Z6052,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z271,(R (R Z4047 u12 12) u127 127),(R Z7023 u108 108),Z271⟩,⟨(R u7 Z1132 7),(R (R Z4875 u12 12) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),Z5661,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),Z6272,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4368 u127 127),(R Z7287 u108 108),(R Z464 u12 12)⟩,⟨Z1365,(R Z5052 u117 117),Z1365,Z1365⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5761 u109 109),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3325,(R Z6504 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z652,(R Z4624 u109 109),(R Z7634 u88 88),Z652⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5320,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z5845,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3564,(R Z6720 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3805,(R Z6906 u88 88),(R u1 Z38 1)⟩,⟨(R u84 Z999 84),(R (R Z4795 u12 12) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1879,(R Z5502 u127 127),Z1879,Z1879⟩,⟨(R u126 Z2813 126),Z6102,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4207,(R Z7096 u88 88),(R u7 Z309 7)⟩,⟨(R Z1177 u88 88),(R Z4896 u12 12),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2024 u99 99),(R Z5684 u109 109),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z3029 57),Z6378,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z487,Z4488,(R Z7339 u108 108),Z487⟩,⟨Z1393,Z5220,Z1393,Z1393⟩,⟨Z2234,Z5786,Z2234,Z2234⟩,⟨Z3380,Z6552,Z3380,Z3380⟩⟩,⟨⟨Z695,Z4664,(R (R Z7723 u88 88) u108 108),Z695⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5375,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u57 Z2512 57),(R Z5864 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3595,Z6754,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,Z6953,(R u65 Z70 65)⟩,⟨Z1038,(R Z4824 u12 12),Z1038,Z1038⟩,⟨Z1925,(R Z5543 u109 109),Z1925,Z1925⟩,⟨Z2850,Z6148,Z2850,Z2850⟩⟩,⟨⟨Z334,(R Z4252 u127 127),(R Z7133 u108 108),Z334⟩,⟨(R u121 Z1265 121),Z4961,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2064,(R (R Z5704 u117 117) u127 127),Z2064,Z2064⟩,⟨(R u64 Z3090 64),Z6416,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z535,Z4543,Z7493,Z535⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5267 u127 127),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2259,(R Z5806 u127 127),Z2259,Z2259⟩,⟨Z3430,Z6600,Z3430,Z3430⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z4703,Z7809,(R u96 (R u80 Z803 80) 96)⟩,⟨Z1724,(R Z5402 u127 127),Z1724,Z1724⟩,⟨(R u116 Z2589 116),Z5974,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3647,(R Z6814 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z3996 u12 12),Z6981,(R u84 Z187 84)⟩,⟨Z1082,(R (R Z4858 u12 12) u127 127),Z1082,Z1082⟩,⟨Z1959,Z5570,Z1959,Z1959⟩,⟨(R u57 Z2939 57),Z6212,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4308,(R Z7211 u108 108),(R u1 Z398 1)⟩,⟨Z1322,Z5026,Z1322,Z1322⟩,⟨Z2083,Z5735,Z2083,Z2083⟩,⟨(R u64 Z3220 64),Z6462,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z599,Z4583,Z7569,Z599⟩,⟨(R (R Z1471 u30 30) u61 61),Z5295,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),(R Z5829 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3506,(R Z6676 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z854 65),(R Z4731 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,Z5426,Z1758,Z1758⟩,⟨(R u116 Z2648 116),Z6010,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3694,Z6847,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3712,Z6860,(R u1 Z7 1)⟩,⟨Z882,(R Z4739 u12 12),Z882,Z882⟩,⟨Z1763,Z5445,Z1763,Z1763⟩,⟨(R u116 Z2694 116),Z6020,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4014 u12 12),Z6993,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z4863 u12 12),Z1108,Z1108⟩,⟨Z1965,Z5578,Z1965,Z1965⟩,⟨(R u57 Z2947 57),Z6224,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4330,Z7232,(R u65 Z424 65)⟩,⟨Z1337,Z5039,Z1337,Z1337⟩,⟨(R u121 Z2112 121),(R Z5746 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6476,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z618,Z4596,Z7591,Z618⟩,⟨Z1487,(R Z5302 u127 127),Z1487,Z1487⟩,⟨Z2407,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2407,Z2407⟩,⟨Z3527,(R Z6692 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,Z6891,(R u65 Z27 65)⟩,⟨(R (R Z938 u3 3) u20 20),(R Z4781 u12 12),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1829,(R (R Z5487 u109 109) u127 127),Z1829,Z1829⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6062,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z292,Z4080,(R Z7033 u108 108),Z292⟩,⟨(R u7 Z1143 7),(R Z4883 u12 12),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),(R Z5668 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z6284,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z473,Z4403,Z7310,Z473⟩,⟨Z1379,Z5196,Z1379,Z1379⟩,⟨(R Z2186 u108 108),Z5771,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3341,(R (R Z6520 u88 88) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4639 u109 109),Z7651,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1566,Z5353,Z1566,Z1566⟩,⟨Z2459,Z5850,Z2459,Z2459⟩,⟨Z3574,(R Z6727 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,Z6920,(R u1 Z43 1)⟩,⟨(R u84 Z1010 84),(R Z4803 u12 12),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1894,(R Z5507 u127 127),Z1894,Z1894⟩,⟨Z2825,Z6118,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4228,Z7106,(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1206 u32 32),(R Z4901 u12 12),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2044,Z5690,Z2044,Z2044⟩,⟨(R u57 Z3034 57),Z6390,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z492,Z4504,Z7354,Z492⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),Z5230,(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5791 u109 109),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3388,Z6566,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),(R Z4671 u127 127),Z7743,(R u7 Z720 7)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z5389 u127 127),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R u121 Z2541 121),(R Z5869 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,Z6763,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,Z6959,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R (R Z4841 u12 12) u109 109),Z1051,Z1051⟩,⟨(R Z1947 u54 54),(R Z5551 u109 109),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R Z2876 u127 127),Z6168,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4275,(R Z7148 u108 108),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),Z4996,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2071,Z5710,Z2071,Z2071⟩,⟨(R u126 Z3198 126),Z6432,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4552 u127 127),(R (R Z7518 u88 88) u108 108),(R Z545 u79 79)⟩,⟨Z1436,Z5278,Z1436,Z1436⟩,⟨Z2310,Z5814,Z2310,Z2310⟩,⟨Z3454,(R Z6616 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z817 1),(R Z4715 u117 117),Z7847,(R u1 Z817 1)⟩,⟨Z1735,(R Z5408 u117 117),Z1735,Z1735⟩,⟨Z2613,Z5984,Z2613,Z2613⟩,⟨Z3663,(R Z6825 u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R Z6874 u108 108),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),(R Z4745 u12 12),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u35 (R Z1787 u3 3) 35),(R Z5453 u127 127),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6032,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4031 u12 12),Z7000,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u88 88),(R (R Z4867 u12 12) u127 127),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z1971,(R Z5582 u117 117),Z1971,Z1971⟩,⟨(R u121 Z2951 121),Z6248,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4344,Z7256,(R u65 Z431 65)⟩,⟨Z1346,Z5045,Z1346,Z1346⟩,⟨(R u121 Z2125 121),(R Z5751 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3317,Z6490,Z3317,Z3317⟩⟩,⟨⟨Z624,(R Z4608 u117 117),Z7596,Z624⟩,⟨Z1498,(R Z5306 u127 127),Z1498,Z1498⟩,⟨Z2417,Z5838,Z2417,Z2417⟩,⟨Z3534,Z6708,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,Z6896,(R u65 Z31 65)⟩,⟨(R u84 Z944 84),(R Z4787 u12 12),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1844 u52 52),Z5492,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6070,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z296,Z4103,Z7058,Z296⟩,⟨(R u7 Z1149 7),(R Z4887 u12 12),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),(R Z5672 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6354,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z480,Z4412,Z7322,Z480⟩,⟨Z1386,(R Z5204 u117 117),Z1386,Z1386⟩,⟨(R u35 Z2191 35),Z5776,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3355,(R Z6532 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u80 Z682 80),(R Z4644 u109 109),Z7675,(R u80 Z682 80)⟩,⟨(R Z1578 u32 32),(R Z5362 u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2482,(R Z5856 u127 127),Z2482,Z2482⟩,⟨Z3585,Z6740,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,Z6926,(R u65 Z63 65)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z4811 u12 12),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R (R Z1918 u109 109) u117 117),Z5527,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2833,(R Z6126 u88 88),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z322 71),(R Z4239 u117 117),(R Z7118 u88 88),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R Z4929 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2054,(R Z5697 u127 127),Z2054,Z2054⟩,⟨(R u121 Z3058 121),Z6402,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z4512 u127 127),Z7359,(R (R Z515 u3 3) u12 12)⟩,⟨Z1424,Z5248,Z1424,Z1424⟩,⟨Z2245,(R (R Z5795 u109 109) u127 127),Z2245,Z2245⟩,⟨Z3415,Z6580,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z795 80),Z4683,(R Z7759 u108 108),(R u80 Z795 80)⟩,⟨(R u65 Z1695 65),(R Z5395 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),Z5954,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3632,Z6774,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3927,(R Z6967 u108 108),(R (R Z164 u3 3) u20 20)⟩,⟨(R Z1072 u117 117),(R Z4846 u12 12),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1951,(R Z5558 u127 127),Z1951,Z1951⟩,⟨(R u64 Z2887 64),Z6188,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4291,(R Z7163 u108 108),(R u71 Z364 71)⟩,⟨Z1288,(R Z5011 u127 127),Z1288,Z1288⟩,⟨Z2076,Z5718,Z2076,Z2076⟩,⟨(R u126 Z3206 126),Z6440,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 Z577 80),Z4564,(R Z7542 u108 108),(R u80 Z577 80)⟩,⟨(R u84 Z1440 84),(R Z5284 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5820 u109 109),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3488,Z6654,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4720 u117 117) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,(R Z5412 u117 117),Z1743,Z1743⟩,⟨Z2631,Z5992,Z2631,Z2631⟩,⟨Z3671,(R (R Z6835 u88 88) u108 108),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R Z6880 u108 108),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),(R (R Z4750 u12 12) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u35 (R Z1791 u3 3) 35),Z5471,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R u116 Z2703 116),Z6046,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z268,(R Z4042 u12 12),(R Z7012 u108 108),Z268⟩,⟨Z1127,(R (R Z4872 u12 12) u117 117),Z1127,Z1127⟩,⟨Z1975,(R Z5586 u127 127),Z1975,Z1975⟩,⟨(R u121 Z2955 121),Z6256,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z459,Z4360,(R Z7268 u108 108),Z459⟩,⟨Z1353,Z5049,Z1353,Z1353⟩,⟨(R (R Z2157 u46 46) u58 58),Z5758,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3321,(R Z6498 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z4616,(R Z7623 u108 108),(R (R Z649 u79 79) u109 109)⟩,⟨(R u126 Z1536 126),Z5310,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2427,(R Z5842 u127 127),Z2427,Z2427⟩,⟨Z3550,Z6717,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3786,Z6901,Z35⟩,⟨(R u84 Z952 84),(R Z4792 u12 12),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u116 Z1863 116),(R Z5498 u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2745 u61 61),(R Z6086 u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4116,Z7085,(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R Z4892 u12 12),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z5678,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z6362,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z484,(R Z4420 u127 127),Z7333,Z484⟩,⟨Z1390,Z5216,Z1390,Z1390⟩,⟨(R u35 Z2198 35),(R Z5782 u127 127),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3373,Z6546,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z691 80),(R Z4659 u117 117),(R Z7707 u88 88),(R u80 Z691 80)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5370,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z5861 u127 127),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3591,Z6747,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,Z6947,(R u65 Z67 65)⟩,⟨Z1028,(R (R Z4818 u12 12) u109 109),Z1028,Z1028⟩,⟨(R (R Z1922 u109 109) u117 117),Z5532,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2842,Z6134,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z329 71),Z4247,Z7128,(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),Z4949,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2058,(R Z5701 u127 127),Z2058,Z2058⟩,⟨Z3071,Z6410,Z3071,Z3071⟩⟩,⟨⟨Z522,Z4535,(R Z7392 u108 108),Z522⟩,⟨(R u84 Z1428 84),Z5256,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2253,Z5799,Z2253,Z2253⟩,⟨Z3425,(R Z6588 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R Z4691 u127 127),Z7784,(R u96 (R u80 Z800 80) 96)⟩,⟨Z1712,(R Z5399 u117 117),Z1712,Z1712⟩,⟨(R (R Z2584 u52 52) u58 58),Z5962,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3642,(R Z6802 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z3984 u12 12),Z6976,(R u84 Z183 84)⟩,⟨Z1076,(R (R Z4855 u12 12) u117 117),Z1076,Z1076⟩,⟨Z1955,(R Z5563 u109 109),Z1955,Z1955⟩,⟨(R u116 Z2910 116),Z6196,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z387,Z4304,Z7185,Z387⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5020 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2080,Z5732,Z2080,Z2080⟩,⟨(R (R u126 Z3210 126) u128 128),Z6454,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u80 Z584 80),Z4579,(R Z7561 u108 108),(R u80 Z584 80)⟩,⟨Z1464,(R (R Z5291 u109 109) u127 127),Z1464,Z1464⟩,⟨(R u126 Z2390 126),(R Z5826 u109 109),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3501,Z6664,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z849 65),(R Z4727 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1753,(R Z5416 u127 127),Z1753,Z1753⟩,⟨(R u116 Z2643 116),Z6000,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3689,Z6843,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,Z6887,(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R Z4775 u12 12),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u35 Z1822 35),(R Z5480 u127 127),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6054,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z285,(R (R Z4048 u12 12) u127 127),Z7024,Z285⟩,⟨(R u7 Z1135 7),(R (R Z4876 u12 12) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u35 (R u7 Z1984 7) 35),(R Z5662 u127 127),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R u121 Z2959 121),Z6274,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z465,Z4384,(R Z7289 u108 108),Z465⟩,⟨Z1372,(R (R Z5053 u117 117) u127 127),Z1372,Z1372⟩,⟨Z2171,(R Z5765 u109 109),Z2171,Z2171⟩,⟨Z3326,(R Z6512 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z657,(R Z4627 u109 109),(R Z7637 u88 88),Z657⟩,⟨(R u126 Z1544 126),(R Z5323 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5846 u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3566,Z6721,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3806,Z6912,(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4796 u12 12),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1882,(R Z5503 u117 117),Z1882,Z1882⟩,⟨(R u126 Z2815 126),Z6104,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4211,Z7097,(R u7 Z310 7)⟩,⟨Z1198,(R (R Z4897 u12 12) u127 127),Z1198,Z1198⟩,⟨Z2030,(R Z5685 u109 109),Z2030,Z2030⟩,⟨(R u57 Z3030 57),Z6380,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z488,Z4491,Z7342,Z488⟩,⟨Z1394,(R Z5221 u127 127),Z1394,Z1394⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5787 u127 127),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3382,(R Z6554 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z696,Z4666,(R (R Z7727 u88 88) u108 108),Z696⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z5380,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u57 Z2515 57),(R (R Z5865 u117 117) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3596,Z6756,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,Z6954,(R u65 Z71 65)⟩,⟨Z1044,(R (R Z4825 u12 12) u127 127),Z1044,Z1044⟩,⟨Z1928,(R Z5547 u117 117),Z1928,Z1928⟩,⟨(R (R Z2872 u117 117) u127 127),Z6150,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4254,Z7136,(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),(R Z4965 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2067,Z5705,Z2067,Z2067⟩,⟨(R (R Z3095 u52 52) u58 58),Z6418,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R Z540 u79 79),Z4544,Z7503,(R Z540 u79 79)⟩,⟨(R u96 Z1432 96),Z5270,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2264 u12 12),Z5808,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3441,Z6608,Z3441,Z3441⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z4704,(R Z7812 u108 108),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1726,(R Z5404 u117 117),Z1726,Z1726⟩,⟨Z2596,Z5976,Z2596,Z2596⟩,⟨Z3649,(R Z6818 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z189,(R Z4002 u12 12),(R Z6986 u88 88),Z189⟩,⟨Z1088,(R Z4859 u12 12),Z1088,Z1088⟩,⟨Z1960,(R Z5571 u127 127),Z1960,Z1960⟩,⟨(R u57 Z2940 57),Z6216,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4310 u127 127),Z7217,(R u65 Z415 65)⟩,⟨Z1326,Z5027,Z1326,Z1326⟩,⟨(R u57 Z2086 57),Z5736,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3221 64),Z6464,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z602,Z4584,Z7572,Z602⟩,⟨(R (R Z1472 u30 30) u61 61),Z5296,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2396 u109 109),(R Z5830 u109 109),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3517,Z6680,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z856 65),(R Z4732 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1759,(R Z5427 u117 117),Z1759,Z1759⟩,⟨Z2652,Z6012,Z2652,Z2652⟩,⟨Z3696,(R Z6852 u108 108),Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40378 ok40378)
