import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s35195 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 57349) (lf 57349)) (node (lf 53328528777241) (lf 7896125281440327368728) (lf 53328528777241) (lf 53328528777241)) (node (lf 9371810785588483047582) (lf 100062269603894) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9371954918371161194654) (lf 828744803935240200) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 684626317392527492) (lf 94567060275244) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1368201) (lf 116553870278684) (lf 1368201) (lf 1368201)) (node (lf 963883583311200390) (lf 8265123235300205346880) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1958065) (lf 7231817308207136849932) (lf 1958065) (lf 1958065))) (node (node (lf 10805715081) (lf 119855827861576) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 8265006130714777223212) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 8634058123372137234508) (lf 16040714439) (lf 16040714439)) (node (lf 3162371) (lf 828750302701420570) (lf 3162371) (lf 3162371))) (node (node (lf 2214797335) (lf 6845923339) (lf 2214797335) (lf 2214797335)) (node (lf 105015642841239) (lf 864790091213045812) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120885273) (lf 1144034160576069722) (lf 8120885273) (lf 8120885273)) (node (lf 3326257) (lf 107764488208452) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 1008894837821472912) (lf 963853891194765336) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 141300197630113) (lf 9371900852629469298742) (lf 141300197630113) (lf 141300197630113)) (node (lf 140752589668512) (lf 7305649318299359805448) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 95117487743109) (lf 918833285130780683) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745468587) (lf 116554944118812) (lf 11745468587) (lf 11745468587)) (node (lf 99740291233317385788735498) (lf 1008918473160097864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 999900281742016524) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 954875276826345483) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 8043699245025388494892) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 963886875335639124) (lf 14430150867) (lf 14430150867)) (node (lf 3293453) (lf 7453277323980437848090) (lf 3293453) (lf 3293453))) (node (node (lf 720660063086346376) (lf 774702701744455704) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526453) (lf 918833286741590068) (lf 12953526453) (lf 12953526453)) (node (lf 1558297154224275482) (lf 139646433280100) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 9060286475) (lf 1409392645) (lf 1409392645)) (node (lf 12013887651) (lf 954857684640038940) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 1053942375477198902) (lf 14161600707) (lf 14161600707)) (node (lf 7449960523) (lf 7231979435594699227144) (lf 7449960523) (lf 7449960523))) (node (node (lf 385055) (lf 100064618414134) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 123153356161052) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 117655797940296) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114783927) (lf 828753600833699860) (lf 17114783927) (lf 17114783927))) (node (node (lf 117110136316053) (lf 116554944118795) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 963864885103083564) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 1144030862041186388) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3293463) (lf 8191210140623480274976) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 6715425574329711493144) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466222563482) (lf 963869284357554228) (lf 104466222563482) (lf 104466222563482)) (node (lf 14832853205) (lf 1103469879568367636) (lf 14832853205) (lf 14832853205)) (lf 3342667))) (node (node (node (lf 188423) (lf 9060286492) (lf 188423) (lf 188423)) (node (lf 810742502000967812) (lf 954863182198259740) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 954875284410613892) (lf 8633995066380284166208) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 630829) (lf 5903624713299868942348) (lf 630829) (lf 630829))) (node (node (lf 1695919) (lf 1008911876090232843) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 810742498980167724) (lf 7449485359) (lf 7449485359)) (node (lf 120960037978252) (lf 139646433280072) (lf 120960037978252) (lf 120960037978252)) (node (lf 141304358953199) (lf 828750302432985110) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 118207768879251) (lf 1053962166686400523) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 94566053888044) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 117654590095446) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326241) (lf 891813892429758502) (lf 3326241) (lf 3326241))) (node (node (lf 6375596055) (lf 864774696171208728) (lf 6375596055) (lf 6375596055)) (node (lf 11732696719070564040734) (lf 98964100399156) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025195727) (lf 1103492972131467326) (lf 123710025195727) (lf 123710025195727)) (lf 3359067)))) (node (node (node (node (lf 548869) (lf 3391851) (lf 548869) (lf 548869)) (node (lf 87045020344130017658339344) (lf 918817894920978456) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 175926223028256) (lf 8043699250522946633782) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 5903651732698609958920) (lf 1843297) (lf 1843297))) (node (node (lf 352267) (lf 954857684640038919) (lf 352267) (lf 352267)) (node (lf 12416491657) (lf 128649974579228) (lf 12416491657) (lf 12416491657)) (node (lf 5436416071) (lf 1008911876358930496) (lf 5436416071) (lf 5436416071)) (node (lf 974899) (lf 8191048000041778364428) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 123154631229512) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 918828887084433452) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553310987325458780586000) (lf 1008918474770874444) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3350935) (lf 7305649328194964455450) (lf 3350935) (lf 3350935))) (node (node (lf 1677893641) (lf 8053882891) (lf 1677893641) (lf 1677893641)) (node (lf 7010591510958326464662) (lf 918833285130944564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120868937) (lf 9371999951612480929882) (lf 8120868937) (lf 8120868937)) (node (lf 3473717) (lf 1071965575314260038) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (node (lf 1008911880453030032) (lf 1008889886126374936) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 9445602264933595480224) (lf 963870383869182006) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7181492323) (lf 747672310303211528) (lf 7181492323) (lf 7181492323))) (node (node (lf 774698310208405636) (lf 1008905279020367879) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15772000427) (lf 1008923970718318620) (lf 15772000427) (lf 15772000427)) (node (lf 120410282221763) (lf 112158239719496) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007221) (lf 7231799298206673846292) (lf 2007221) (lf 2007221))) (node (node (lf 29139004465171) (lf 112157031759883) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450129) (lf 8633995055385167888428) (lf 1450129) (lf 1450129)) (node (lf 14698602707) (lf 981901273710936148) (lf 14698602707) (lf 14698602707)) (node (lf 3244303) (lf 1071941381092147226) (lf 3244303) (lf 3244303))) (node (node (lf 828750302635262088) (lf 1053925882802176024) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 864792845495992472) (lf 9371864822732938641460) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 122610379350219) (lf 128650914381926) (lf 122610379350219) (lf 122610379350219)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 864774700399067160) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275619) (lf 1053936877918584860) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 9371999931821271629878) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411962027) (lf 7453367386077380771848) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187979) (lf 100064887078966) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 8053899292) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996941) (lf 119854821228616) (lf 5167996941) (lf 5167996941)) (node (lf 2105589) (lf 1071957876316946452) (lf 2105589) (lf 2105589))) (node (node (lf 954862087250813074) (lf 1053958870366240852) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 29140480991253) (lf 8265123224305089069100) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 9371999948313946046548) (lf 1761367) (lf 1761367)) (node (lf 3244315) (lf 891800692518862880) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305635340) (lf 7822230218754297856024) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1581245) (lf 8634058110177997701172) (lf 1581245) (lf 1581245)) (node (lf 14832804045) (lf 1103490770289606676) (lf 14832804045) (lf 14832804045)) (lf 3260753))) (node (node (node (lf 1237127) (lf 9060515868) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 100062403674140) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 116561924366468) (lf 8265096213702441074752) (lf 116561924366468) (lf 116561924366468)) (node (lf 69826438291503) (lf 6493920523659648335884) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214731789) (lf 105559961894923) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 7822239236948668891180) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 8043735291414593568844) (lf 6376005711) (lf 6376005711)) (node (lf 140204310257855) (lf 7453250300183650320406) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 118209782145171) (lf 123152013983751) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437260579116744491030) (lf 1144008871808794668) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108003719927611542) (lf 1053959967663243350) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227943) (lf 1071957877524906022) (lf 3227943) (lf 3227943))) (node (node (lf 12819112095) (lf 8633941001194523066392) (lf 12819112095) (lf 12819112095)) (node (lf 17114341567) (lf 1144013269855305780) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862871) (lf 5682227753418909384712) (lf 140202833862871) (lf 140202833862871)) (lf 3539291)))) (node (node (node (node (lf 286731) (lf 3309935) (lf 286731) (lf 286731)) (node (lf 106113677910169) (lf 954846690597830680) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691421857) (lf 8633995060882726027318) (lf 106115691421857) (lf 106115691421857)) (node (lf 6510223393) (lf 7453178234893030866952) (lf 6510223393) (lf 6510223393))) (node (node (lf 1400971) (lf 94567328940076) (lf 1400971) (lf 1400971)) (node (lf 1515697) (lf 981896874993221660) (lf 1515697) (lf 1515697)) (node (lf 44535120437257) (lf 105561170149440) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023669) (lf 720652911562194956) (lf 2023669) (lf 2023669))) (node (node (lf 5570224147) (lf 9328951368) (lf 5570224147) (lf 5570224147)) (node (lf 106114751783085) (lf 1008900880974020652) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396644407632368042000) (lf 1144026463994675276) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3227913) (lf 747682205907861530) (lf 3227913) (lf 3227913))) (node (node (lf 101715094462613) (lf 128649974824971) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 98962757976116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510157849) (lf 123153356193888) (lf 6510157849) (lf 6510157849)) (node (lf 3408183) (lf 891820483728162884) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 83570937593880) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 981884782378696758) (lf 4765294659) (lf 4765294659)) (node (lf 128658095751330) (lf 7231916385199915925512) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 918828891447050372) (lf 98965107015732) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1417261) (lf 117655797940252) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 116554944118856) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147479) (lf 6493974571253223391252) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801187861) (lf 1144026463994478603) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 8043735273822407524396) (lf 3557187619) (lf 3557187619)) (node (lf 14698569875) (lf 1008922871475208276) (lf 14698569875) (lf 14698569875)) (node (lf 3178773) (lf 828753601639006240) (lf 3178773) (lf 3178773))) (node (node (lf 85232590831888008332066826) (lf 774702703623634968) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685041835) (lf 8634031088580233429044) (lf 12685041835) (lf 12685041835)) (node (lf 122610245066907) (lf 1103478674856214536) (lf 122610245066907) (lf 122610245066907)) (lf 3211591))) (node (node (node (lf 10000375941) (lf 1008889888475185176) (lf 10000375941) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 918833285130780700) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042054213) (lf 1008911876090298432) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857656139946) (lf 891787498379329544) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695889) (lf 100063611633675) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 810742495758942252) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793849541) (lf 1053965465221333064) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007229) (lf 891794095449096212) (lf 2007229) (lf 2007229))) (node (node (lf 1237015) (lf 1008923973335646294) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 1008900881242652716) (lf 101716973740181) (lf 101716973740181)) (node (lf 7986667591) (lf 8634058128869695373398) (lf 7986667591) (lf 7986667591)) (node (lf 3391773) (lf 7305676355290286866468) (lf 3391773) (lf 3391773))) (node (node (lf 2214846491) (lf 810731502521712664) (lf 2214846491) (lf 2214846491)) (node (lf 12953559213) (lf 1008905279423381556) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701915) (lf 1103492970118201376) (lf 69825498701915) (lf 69825498701915)) (lf 3391829))) (node (node (node (lf 40133852209157) (lf 128651921014812) (lf 40133852209157) (lf 40133852209157)) (node (lf 12282355879) (lf 954868679756480540) (lf 12282355879) (lf 12282355879)) (node (lf 98531217785703672605851654) (lf 954868682172563520) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943823) (lf 7305577262904345001996) (lf 16040943823) (lf 16040943823))) (node (node (lf 3288473609) (lf 105562445381696) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 8633895976193365557292) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 954875279242330188) (lf 7449731147) (lf 7449731147)) (node (lf 1153061708849987774) (lf 891813891356016662) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 7896026202252887867526) (lf 123152148201483) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437512784544503480342) (lf 819754094939258932) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5839167561) (lf 9371999949413457674326) (lf 5839167561) (lf 5839167561)) (node (lf 3162411) (lf 909828291207708714) (lf 3162411) (lf 3162411))) (node (node (lf 14966579355) (lf 963853888912949272) (lf 14966579355) (lf 14966579355)) (node (lf 140200686117023) (lf 8265006136212335362102) (lf 140200686117023) (lf 140200686117023)) (node (lf 122610245099727) (lf 7453115184498247565320) (lf 122610245099727) (lf 122610245099727)) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 3391859) (lf 548899) (lf 548899)) (node (lf 123705863905425) (lf 8265105198911463276568) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197744801) (lf 8265096208204882935862) (lf 141300197744801) (lf 141300197744801)) (node (lf 140752589668572) (lf 7231844327605877866504) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 80999653353768227677749252) (lf 94567329103916) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 1144026463994478620) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 9371999937318829768768) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 828755799320117260) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 9060679752) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 94566053642284) (lf 12953460909) (lf 12953460909)) (node (lf 6107619411) (lf 9371999943915899535436) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 7453250302382673575962) (lf 3178765) (lf 3178765))) (node (node (lf 88520954912905) (lf 139646433280011) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107974297) (lf 7822338320538517733428) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691900407449651839000) (lf 1053965466160939104) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 3375425))) (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 810742494416699420) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 9371954895824997842998) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 891813890416492552) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253963) (lf 1053941278180196404) (lf 253963) (lf 253963)) (node (lf 26941055082509) (lf 119854821228572) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478226456714) (lf 1008923970718318664) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8523800631) (lf 7305631310497920057364) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108257235091) (lf 1008922871206674443) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170915) (lf 954857687056285740) (lf 12148170915) (lf 12148170915)) (node (lf 1531270608053633044) (lf 9371954912317672259668) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162391) (lf 891813892027105312) (lf 3162391) (lf 3162391))) (node (node (lf 14698111123) (lf 8043555118842196099096) (lf 14698111123) (lf 14698111123)) (node (lf 12819259547) (lf 8265105214304626065460) (lf 12819259547) (lf 12819259547)) (node (lf 999920078253801626) (lf 1103490769484300296) (lf 999920078253801626) (lf 999920078253801626)) (lf 3342663))) (node (node (node (lf 13221666949) (lf 1143997876691730443) (lf 13221666949) (lf 13221666949)) (node (lf 12148121765) (lf 1053941275965161500) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115943860034904068) (lf 7822338327135587500096) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 876621) (lf 999873890375827464) (lf 876621) (lf 876621))) (node (node (lf 1433735) (lf 918839882200645643) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 8043591158634331406380) (lf 1433647) (lf 1433647)) (node (lf 120960038027460) (lf 128649974808648) (lf 120960038027460) (lf 120960038027460)) (node (lf 69826438225983) (lf 6272586621870053474326) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517438318590189256710) (lf 117655797940235) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759972) (lf 9371954890327439704108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631447) (lf 1008923971121053782) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178785) (lf 828755801064947750) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 7896026202248525037592) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956079) (lf 98962892423220) (lf 69823350956079) (lf 69823350956079)) (node (lf 105784551419033653416149022) (lf 134702926594110) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211609))) (node (node (node (lf 9740205143286557491204) (lf 9329115164) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1368229) (lf 1053947873035026460) (lf 1368229) (lf 1368229)) (node (lf 963883583311200390) (lf 963875880085143616) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 140203773485263) (lf 8781316788803793485836) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5436219409) (lf 116557292929096) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 7527136367765052981292) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 8634040108973627719756) (lf 13893198023) (lf 13893198023)) (node (lf 17249067201) (lf 7305766419586253045782) (lf 17249067201) (lf 17249067201))) (node (node (lf 18143619768341) (lf 123154362990688) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091735) (lf 7527136372163099492404) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120967255) (lf 1008926171352268890) (lf 8120967255) (lf 8120967255)) (node (lf 3178801) (lf 882809992917844030) (lf 3178801) (lf 3178801))) (node (node (lf 8191210140627843104918) (lf 1053925882802536472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 918834384642572342) (lf 17114325167) (lf 17114325167)) (node (lf 140202699579599) (lf 828743704423596040) (lf 140202699579599) (lf 140202699579599)) (lf 3490145))))) (node (node (node (node (node (lf 90117) (lf 3506533) (lf 90117) (lf 90117)) (node (lf 35736342732817) (lf 8265060162915189489688) (lf 35736342732817) (lf 35736342732817)) (node (lf 1581121) (lf 1053942375476953142) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161129118) (lf 7231799291609604079624) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1138699) (lf 94567328710700) (lf 1138699) (lf 1138699)) (node (lf 12416589989) (lf 119852807815196) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453701) (lf 981890278594658368) (lf 44535120453701) (lf 44535120453701)) (node (lf 17248936113) (lf 7305604284502109274124) (lf 17248936113) (lf 17248936113))) (node (node (lf 11879456905) (lf 123151745351687) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 864785693166534700) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 981896877006602316) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 7305631313796454940698) (lf 3187075) (lf 3187075))) (node (node (lf 1677910025) (lf 128649974808587) (lf 1677910025) (lf 1677910025)) (node (lf 105015642742935) (lf 8633941016587685855284) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510256201) (lf 119854821326938) (lf 6510256201) (lf 6510256201)) (node (lf 3375413) (lf 1071964475802632260) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 1008911880453079192) (lf 981868288362102808) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7121298999747529801888) (lf 8265105215404137693238) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140752589652128) (lf 828753600028393480) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 112709673787525) (lf 918833289358835764) (lf 112709673787525) (lf 112709673787525)) (node (lf 129204361732267) (lf 1053958868151468060) (lf 129204361732267) (lf 129204361732267)) (node (lf 113813212455107) (lf 112156897542216) (lf 113813212455107) (lf 113813212455107)) (node (lf 1728691) (lf 891789697402585100) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 963882476215304203) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 8265060173910305767468) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 8634040113371674230868) (lf 14698586323) (lf 14698586323)) (node (lf 3326221) (lf 855785094605422618) (lf 3326221) (lf 3326221))) (node (node (lf 828750302635278484) (lf 83567715778584) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115288703129) (lf 918833286875807796) (lf 106115288703129) (lf 106115288703129)) (node (lf 1558297154224209946) (lf 128650914381924) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 9060532235) (lf 2483134469) (lf 2483134469)) (node (lf 15235113123) (lf 981879282806915100) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 100063612026934) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 7305766411889671651336) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647199) (lf 954863182198259719) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 128649974808604) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448843) (lf 1144031961552699464) (lf 5436448843) (lf 5436448843)) (node (lf 16577650871) (lf 7453250299084138692628) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136283269) (lf 116555078336523) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466531) (lf 8634040091381441675308) (lf 1466531) (lf 1466531)) (node (lf 1098995421161226388) (lf 116556286443604) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326231) (lf 7305793446681575456800) (lf 3326231) (lf 3326231))) (node (node (lf 18143888187405) (lf 7084360455804573614104) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466222497946) (lf 9371909858729212428340) (lf 104466222497946) (lf 104466222497946)) (node (lf 14832853197) (lf 1103478675661520916) (lf 14832853197) (lf 14832853197)) (lf 3178833))) (node (node (node (lf 319495) (lf 9328721948) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 981884780365135900) (lf 1368103) (lf 1368103)) (node (lf 112163408068740) (lf 918839885153534016) (lf 112163408068740) (lf 112163408068740)) (node (lf 1957999) (lf 6051198665889813790732) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 105562176782400) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 9371756731943835041836) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 128650914381896) (lf 1695823) (lf 1695823)) (node (lf 141304358887615) (lf 828752501456273430) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 100615985504407) (lf 119854821228555) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 1144008871808647212) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 1053959967663226966) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227941) (lf 909828290939273254) (lf 3227941) (lf 3227941))) (node (node (lf 6375858207) (lf 8043645190834743672856) (lf 6375858207) (lf 6375858207)) (node (lf 12953575607) (lf 1144013269855158324) (lf 12953575607) (lf 12953575607)) (node (lf 140202833862875) (lf 134703328395332) (lf 140202833862875) (lf 140202833862875)) (lf 3391835)))) (node (node (node (node (lf 155655) (lf 3441003) (lf 155655) (lf 155655)) (node (lf 87046200935750735069642768) (lf 9371864807339775852568) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1441187619047604256) (lf 8265060179407863906358) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510338129) (lf 6125012661583527231496) (lf 6510338129) (lf 6510338129))) (node (node (lf 614411) (lf 954857684640038923) (lf 614411) (lf 614411)) (node (lf 1515685) (lf 8053653532) (lf 1515685) (lf 1515685)) (node (lf 44535120453641) (lf 8634085138372831739968) (lf 44535120453641) (lf 44535120453641)) (node (lf 811059) (lf 8781343810401557757964) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 6711476231) (lf 1543675923) (lf 1543675923)) (node (lf 1369129474381430800) (lf 954857684640268332) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12396576851988690042896) (lf 9371954907919625748556) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3449251) (lf 6272640667264605274138) (lf 3449251) (lf 3449251))) (node (node (lf 2214797321) (lf 9329115236) (lf 2214797321) (lf 2214797321)) (node (lf 9076653869361651925158) (lf 954862082686779444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5704851481) (lf 1144034160576233562) (lf 5704851481) (lf 5704851481)) (node (lf 3506485) (lf 111063023091786) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 8634085116382599184408) (lf 1335331) (lf 1335331)) (node (lf 9445602264933327044768) (lf 8265123229802647207990) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6913024035) (lf 6494019600652427411464) (lf 6913024035) (lf 6913024035))) (node (node (lf 918813498284261508) (lf 1008905281637974068) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 15772016811) (lf 117654455762972) (lf 15772016811) (lf 15772016811)) (node (lf 129206375243971) (lf 1144026463994478664) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023543) (lf 828747003763834900) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 1053954470104891403) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460881) (lf 918828890037256236) (lf 12953460881) (lf 12953460881)) (node (lf 14430134467) (lf 8634058127770183745620) (lf 14430134467) (lf 14430134467)) (node (lf 3260687) (lf 8781650062872800903194) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 83570937004056) (lf 1269787) (lf 1269787)) (node (lf 12819341491) (lf 7896161325630509187124) (lf 12819341491) (lf 12819341491)) (node (lf 122610379350171) (lf 139646433427558) (lf 122610379350171) (lf 122610379350171)) (lf 3260741))) (node (node (node (lf 10000343173) (lf 83571943997464) (lf 10000343173) (lf 10000343173)) (node (lf 29140078338053) (lf 94566053412892) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 918839882200711232) (lf 1613893) (lf 1613893)) (node (lf 131407411765419) (lf 882780299124572168) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187975) (lf 1053942377423388726) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 128650914381852) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 1144034160575987784) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105565) (lf 7453367392674450538516) (lf 2105565) (lf 2105565))) (node (node (lf 7822230218758660702340) (lf 116557293224020) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 169328347856932) (lf 981879283478380588) (lf 169328347856932) (lf 169328347856932)) (node (lf 5839151175) (lf 1144030862041350228) (lf 5839151175) (lf 5839151175)) (node (lf 3277083) (lf 8781650066171335786528) (lf 3277083) (lf 3277083))) (node (node (lf 1279038238836817932) (lf 7896017195049270280216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1548469) (lf 981883682867068980) (lf 1548469) (lf 1548469)) (node (lf 1008927827197329612) (lf 1103492969312894996) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3293521))) (node (node (node (lf 1368199) (lf 6711115787) (lf 1368199) (lf 1368199)) (node (lf 10847144912193109417990) (lf 1144014369366392860) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1630279) (lf 954868680830386240) (lf 1630279) (lf 1630279)) (node (lf 13503516619794991923246) (lf 828743704692031500) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473613) (lf 1053947874981527616) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 7896026213243641315372) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 8265096220299510841420) (lf 7449747535) (lf 7449747535)) (node (lf 140203773386943) (lf 7231916392896497319958) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 118209782210711) (lf 123154362826848) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437512784544503578662) (lf 7084369478396991160372) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568553853078) (lf 117655798071382) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3260711) (lf 882796791798988838) (lf 3260711) (lf 3260711))) (node (node (lf 14966595743) (lf 864774699392434200) (lf 14966595743) (lf 14966595743)) (node (lf 106115691372719) (lf 7527136373262611120182) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025162911) (lf 5903588682303826657288) (lf 123710025162911) (lf 123710025162911)) (lf 3162463)))) (node (node (node (node (lf 548875) (lf 3342703) (lf 548875) (lf 548875)) (node (lf 123705863954585) (lf 8634031073187070640152) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691389105) (lf 918834387595395126) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457250336) (lf 693629114774667272) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1663115) (lf 94564845453323) (lf 1663115) (lf 1663115)) (node (lf 1450121) (lf 112156897542172) (lf 1450121) (lf 1450121)) (node (lf 4899512329) (lf 1144019866924908608) (lf 4899512329) (lf 4899512329)) (node (lf 2007267) (lf 6272631652368769122316) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 9060532296) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 94564711465004) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1053954470105104460) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 8191102050933888303130) (lf 3260681) (lf 3260681))) (node (node (lf 88520954929289) (lf 9060679782) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653868811560468630) (lf 1053941275965325364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967193) (lf 1144037459110953056) (lf 8120967193) (lf 8120967193)) (node (lf 3424567) (lf 999906875724660804) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 1143997876692353048) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 1008906378800791606) (lf 5033730115) (lf 5033730115)) (node (lf 6778806309) (lf 7305703361494888349704) (lf 6778806309) (lf 6778806309))) (node (node (lf 139275) (lf 98962757812235) (lf 139275) (lf 139275)) (node (lf 26941055131685) (lf 1008926169741606940) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 1053958868151468104) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121147447) (lf 828750302298767380) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980732527781374738436) (lf 963886877550231636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557187603) (lf 8265096202707324796972) (lf 3557187603) (lf 3557187603)) (node (lf 8043744303020015894674) (lf 1008922871609426004) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195157) (lf 747685504442744864) (lf 3195157) (lf 3195157))) (node (node (lf 10404368998033136959498) (lf 7527046284777389129752) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12685041819) (lf 954862085102796852) (lf 12685041819) (lf 12685041819)) (node (lf 122610245001371) (lf 134702523547656) (lf 122610245001371) (lf 122610245001371)) (lf 3227975))) (node (node (node (lf 11074117765) (lf 83571944390680) (lf 11074117765) (lf 11074117765)) (node (lf 11611185315) (lf 954862082686615580) (lf 11611185315) (lf 11611185315)) (node (lf 55531042086981) (lf 105559827742784) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857655943338) (lf 8191246156226359771144) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1302667) (lf 100064887242806) (lf 1302667) (lf 1302667)) (node (lf 846773498580123788) (lf 7527082324569524437036) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 112713566560397) (lf 123153356161096) (lf 112713566560397) (lf 112713566560397)) (node (lf 1810621) (lf 909808493958610964) (lf 1810621) (lf 1810621))) (node (node (lf 30238650343447) (lf 117654589980683) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916265447573) (lf 1008900881376870444) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839052823) (lf 981902374564741206) (lf 5839052823) (lf 5839052823)) (node (lf 3440925) (lf 7453250307880231714852) (lf 3440925) (lf 3440925))) (node (node (lf 2214846487) (lf 810731503863889944) (lf 2214846487) (lf 2214846487)) (node (lf 12685058221) (lf 8634085131775761973300) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701911) (lf 134700912476192) (lf 69825498701911) (lf 69825498701911)) (lf 3490133))) (node (node (node (lf 9739988966106397196292) (lf 128652189450268) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 819750800901554310) (lf 981890277923356700) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768226848774) (lf 9371900858127027437632) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040943791) (lf 7453151215494289850380) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957257) (lf 1144019867529101376) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 819749698234925100) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 9371900864724097204300) (lf 6375989319) (lf 6375989319)) (node (lf 1153061708313116862) (lf 101165136740374) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 7896026205551489900678) (lf 1053965467167572064) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107957927) (lf 8633895980591412068404) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120885333) (lf 1008926170010091610) (lf 8120885333) (lf 8120885333)) (node (lf 3195179) (lf 882802289357127728) (lf 3195179) (lf 3195179))) (node (node (lf 12819095703) (lf 981868287690866712) (lf 12819095703) (lf 12819095703)) (node (lf 12819292335) (lf 864791190724673590) (lf 12819292335) (lf 12819292335)) (node (lf 140202699612375) (lf 630578719991365640) (lf 140202699612375) (lf 140202699612375)) (lf 3342687)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 963853889852588056) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557171361) (lf 954863183272247350) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709958095008) (lf 7305631303900850290696) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 81000833945388945089052676) (lf 864790088797028363) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994466657705893576714) (lf 963886874261880860) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99739700883462732043010058) (lf 954875276826345544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 882806691430170636) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 9329115208) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 1144008871808401452) (lf 11879686289) (lf 11879686289)) (node (lf 5839151171) (lf 1144026463994839116) (lf 5839151171) (lf 5839151171)) (node (lf 3195149) (lf 828759098794573850) (lf 3195149) (lf 3195149))) (node (node (lf 101715631349909) (lf 128650914381835) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526455) (lf 7896125296833490157620) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 9371999954911015813216) (lf 1794139) (lf 1794139)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 864785690750451740) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 1053942375477182518) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 101164197216264) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 385035) (lf 98965107179572) (lf 385035) (lf 385035)) (node (lf 3288703013) (lf 123152013983772) (lf 3288703013) (lf 3288703013)) (node (lf 8634058123378647646346) (lf 117654455763016) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986798679) (lf 720657309608706068) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283283) (lf 1008922874092453972) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 9371900847131911159852) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 116555078467668) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211543) (lf 909828290536620064) (lf 3211543) (lf 3211543))) (node (node (lf 981871590588432522) (lf 8264916047727113371672) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12819194011) (lf 963869283015376948) (lf 12819194011) (lf 12819194011)) (node (lf 990912328639266970) (lf 1103492968507588616) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162443))) (node (node (node (lf 13221798021) (lf 94560953008139) (lf 13221798021) (lf 13221798021)) (node (lf 11611185285) (lf 98964099989532) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289283) (lf 7896125303430559924288) (lf 117111747289283) (lf 117111747289283)) (node (lf 876589) (lf 1071931485487497224) (lf 876589) (lf 876589))) (node (node (lf 1695879) (lf 954868679756480523) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 8264952087519248678956) (lf 3288719403) (lf 3288719403)) (node (lf 112713499443340) (lf 8053882952) (lf 112713499443340) (lf 112713499443340)) (node (lf 1720444884563640414) (lf 7305604289999667413014) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 84023517546408279848181766) (lf 119853479051275) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857885867424759956) (lf 1053936877919043628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 8634085150467459645526) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211553) (lf 828759099599880230) (lf 3211553) (lf 3211553))) (node (node (lf 4228112411) (lf 819738701776470040) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956063) (lf 1053941275965554740) (lf 69823350956063) (lf 69823350956063)) (node (lf 105785658228184424395685918) (lf 134703329247300) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3227993))) (node (node (node (lf 9740205143287027277830) (lf 810742494416699403) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416589991) (lf 105561169854492) (lf 12416589991) (lf 12416589991)) (node (lf 113263053914246) (lf 963875880219361344) (lf 113263053914246) (lf 113263053914246)) (node (lf 140203773485231) (lf 6125012663782550487052) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9731940489) (lf 116557561364552) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 7822284272944942678060) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 963882478497087564) (lf 14966972619) (lf 14966972619)) (node (lf 2105569) (lf 891795194960723990) (lf 2105569) (lf 2105569))) (node (node (lf 13745439023113) (lf 123153356161035) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107859607) (lf 7822284277342989189172) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510272537) (lf 9371954915616207143002) (lf 6510272537) (lf 6510272537)) (node (lf 3211569) (lf 891817192172601406) (lf 3211569) (lf 3211569))) (node (node (lf 1318945) (lf 83570937364504) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 954863182198407222) (lf 17114325151) (lf 17114325151)) (node (lf 140202699579551) (lf 7231790284410349322248) (lf 140202699579551) (lf 140202699579551)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (node (lf 53330676293661) (lf 918817893578801176) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 100063611781174) (lf 35738356162593) (lf 35738356162593)) (node (lf 9371954918370892693662) (lf 7305586267904576503816) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 106507) (lf 918828887084204039) (lf 106507) (lf 106507)) (node (lf 11879620745) (lf 123151745351708) (lf 11879620745) (lf 11879620745)) (node (lf 4899528773) (lf 8634058116775067467840) (lf 4899528773) (lf 4899528773)) (node (lf 17181819056) (lf 7453178237092054122508) (lf 17181819056) (lf 17181819056))) (node (node (lf 11879587985) (lf 123154362794056) (lf 11879587985) (lf 11879587985)) (node (lf 35737416622125) (lf 8633941012189639344172) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978770998051014) (lf 1008918473428697164) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3227907) (lf 7453205266386399789082) (lf 3227907) (lf 3227907))) (node (node (lf 18143619751945) (lf 8053882887) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505322663) (lf 864790092555223092) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120967253) (lf 1144034160576086106) (lf 8120967253) (lf 8120967253)) (node (lf 3391797) (lf 108863999836230) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079184) (lf 981868289704280088) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933595545776) (lf 963870382527004726) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859683) (lf 7231871349203642138632) (lf 1859683) (lf 1859683))) (node (node (lf 112711552868493) (lf 954862082686615563) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234467) (lf 116556286296092) (lf 11611234467) (lf 11611234467)) (node (lf 120410416455883) (lf 112157031759944) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108019663920054450) (lf 5903633724897170210836) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7748434236364146507923) (lf 1008918473160097803) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 918828888695078956) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 963886876543598676) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 8191246166121964421146) (lf 3162383) (lf 3162383))) (node (node (lf 828746454143238280) (lf 954846689523630104) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622745) (lf 8633995059783214399540) (lf 12416622745) (lf 12416622745)) (node (lf 1558295504352788506) (lf 1144042956669141092) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 83571943637016) (lf 4630618117) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 1008900880973791260) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 1144014369366786102) (lf 14161633475) (lf 14161633475)) (node (lf 13355938164155175485482) (lf 855758701360300040) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 647215) (lf 1008906381149601846) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 8053882908) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 1008926169741606984) (lf 44535388921869) (lf 44535388921869)) (node (lf 139654554370230) (lf 855785094202769428) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 810731505810817156) (lf 1053958870097805396) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466515) (lf 963864886311043116) (lf 1466515) (lf 1466515)) (node (lf 9003002017000365523092) (lf 1144030862041202772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162395) (lf 882793493264105504) (lf 3162395) (lf 3162395))) (node (node (lf 10477894764999764770828) (lf 810731500642664472) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 103366039781530) (lf 8265123228703135580212) (lf 103366039781530) (lf 103366039781530)) (node (lf 15101305045) (lf 134702523645972) (lf 15101305045) (lf 15101305045)) (lf 3211601))) (node (node (node (lf 581639) (lf 112155286536203) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 1008906378532012060) (lf 56628540203047) (lf 56628540203047)) (node (lf 116561454579844) (lf 9371864829330008408128) (lf 116561454579844) (lf 116561454579844)) (node (lf 69826438324327) (lf 6124985642184786214924) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187857) (lf 105559827677195) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 819749695013699628) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 1144042956669141064) (lf 5436465227) (lf 5436465227)) (node (lf 140204310388959) (lf 7305649325995941199894) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 118208171548823) (lf 119856096542810) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307680295) (lf 1053936878858616876) (lf 34638307680295) (lf 34638307680295)) (node (lf 999917328870719638) (lf 117655798054998) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162407) (lf 101166210482214) (lf 3162407) (lf 3162407))) (node (node (lf 10805829787) (lf 8265006119719660945432) (lf 10805829787) (lf 10805829787)) (node (lf 12953575599) (lf 1053941276905127988) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195679) (lf 134703462613062) (lf 123710025195679) (lf 123710025195679)) (lf 3440987)))) (node (node (node (node (lf 548871) (lf 3457387) (lf 548871) (lf 548871)) (node (lf 87046201075363972919820304) (lf 7896161310237346398232) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 175926222913568) (lf 918834386253217846) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510338081) (lf 6272586614173472079880) (lf 6510338081) (lf 6510338081))) (node (node (lf 1155211) (lf 981879282806915083) (lf 1155211) (lf 1155211)) (node (lf 1351817) (lf 139646433034268) (lf 1351817) (lf 1351817)) (node (lf 4899528713) (lf 1008911877701107776) (lf 4899528713) (lf 4899528713)) (node (lf 679987) (lf 828750301761896460) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 9060515912) (lf 1812111379) (lf 1812111379)) (node (lf 1369129474381414416) (lf 963864884029227052) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 12396644407632502292496) (lf 1053954470105088076) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3178761) (lf 828753601236353050) (lf 3178761) (lf 3178761))) (node (node (lf 88520954929301) (lf 139647037456484) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651925142) (lf 963869282075738164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120868889) (lf 123152148234336) (lf 8120868889) (lf 8120868889)) (node (lf 3522869) (lf 122058139484240) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 1008889887468552216) (lf 2617548835) (lf 2617548835)) (node (lf 9445602263833815416992) (lf 981884781036519478) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15772442819) (lf 7305676339897124077576) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046280383705464964) (lf 1008905279020367883) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15771984035) (lf 117654589980700) (lf 15771984035) (lf 15771984035)) (node (lf 129207314784459) (lf 963886874261880904) (lf 129207314784459) (lf 129207314784459)) (node (lf 8523817079) (lf 7305604288900155785236) (lf 8523817079) (lf 8523817079))) (node (node (lf 46731190542357) (lf 112159246712908) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 9371864818334892130348) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 981901275053113428) (lf 14430134419) (lf 14430134419)) (node (lf 3293455) (lf 828752502127362080) (lf 3293455) (lf 3293455))) (node (node (lf 50029859676187) (lf 6641602569237720039448) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819341483) (lf 8265096207105371308084) (lf 12819341483) (lf 12819341483)) (node (lf 121510733373595) (lf 1144042956669255786) (lf 121510733373595) (lf 121510733373595)) (lf 3342661))) (node (node (node (lf 11074084997) (lf 954846692946640920) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 819754091852234780) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 954868679756546112) (lf 46734412161093) (lf 46734412161093)) (node (lf 129207851638955) (lf 8191237149027105013768) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302673) (lf 1053942377691824182) (lf 1302673) (lf 1302673)) (node (lf 103915460010125) (lf 6715425585324827770924) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448781) (lf 123152013983816) (lf 5436448781) (lf 5436448781)) (node (lf 2105533) (lf 882786896194338836) (lf 2105533) (lf 2105533))) (node (node (lf 954862087049461892) (lf 116556286296075) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 169328347856916) (lf 981879284820557868) (lf 169328347856916) (lf 169328347856916)) (node (lf 6376054855) (lf 981902373222563926) (lf 6376054855) (lf 6376054855)) (node (lf 3326235) (lf 828753601907441700) (lf 3326235) (lf 3326235))) (node (node (lf 1279039888305586188) (lf 8043591147639215128600) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1548461) (lf 9371927873127721943092) (lf 1548461) (lf 1548461)) (node (lf 1826911) (lf 134700107169812) (lf 1826911) (lf 1826911)) (lf 3342673))) (node (node (node (lf 1630343) (lf 9328951324) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 105557948629020) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687899719) (lf 954868680964603968) (lf 56630687899719) (lf 56630687899719)) (node (lf 110621361574202983892762670) (lf 7010429357724455305228) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5435957261) (lf 105562176946240) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 8264961094718503436332) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 954875277900152908) (lf 5302214727) (lf 5302214727)) (node (lf 1153061708850118878) (lf 855785094336987158) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6715326495144419672198) (lf 123152013983755) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512784544503578646) (lf 7527091336166825705524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798001593970114710) (lf 1144031961552830550) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3309863) (lf 891803991053746214) (lf 3309863) (lf 3309863))) (node (node (lf 10671579287) (lf 918817891968155672) (lf 10671579287) (lf 10671579287)) (node (lf 140200686117047) (lf 7822284278442500816950) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202833862863) (lf 7231754255613330292744) (lf 140202833862863) (lf 140202833862863)) (lf 3244383)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 123708011454623) (lf 954846691940007960) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389089) (lf 9371864823832450269238) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025212065) (lf 8781343808202534502408) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1155085) (lf 1053936877918584843) (lf 1155085) (lf 1155085)) (node (lf 1515657) (lf 1053954470104891420) (lf 1515657) (lf 1515657)) (node (lf 5436416009) (lf 105561170165824) (lf 5436416009) (lf 5436416009)) (node (lf 2007251) (lf 828752500785184780) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 6845693963) (lf 10403094675) (lf 10403094675)) (node (lf 1450159) (lf 94564845682732) (lf 1450159) (lf 1450159)) (node (lf 5839167571) (lf 112158239932492) (lf 5839167571) (lf 5839167571)) (node (lf 3293449) (lf 6494019610548032061466) (lf 3293449) (lf 3293449))) (node (node (lf 101715631349911) (lf 8053899275) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115288719541) (lf 98964100153396) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120770585) (lf 1053965465221382240) (lf 8120770585) (lf 8120770585)) (lf 3309887))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 1053925883742339096) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 8634085132875273601078) (lf 5033746499) (lf 5033746499)) (node (lf 6778560549) (lf 792708306576998408) (lf 6778560549) (lf 6778560549))) (node (node (lf 139271) (lf 98962892029963) (lf 139271) (lf 139271)) (node (lf 26941055131661) (lf 119853479051292) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 116556286296136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523800679) (lf 7010483405318030360596) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980840614172431630340) (lf 981901273039798283) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282405043) (lf 954857685714108460) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 8634085149367948017748) (lf 1744981) (lf 1744981)) (node (lf 3227925) (lf 828759099197227040) (lf 3227925) (lf 3227925))) (node (node (lf 10671579283) (lf 7822194189957278826520) (lf 10671579283) (lf 10671579283)) (node (lf 12684976283) (lf 9371900851529957670964) (lf 12684976283) (lf 12684976283)) (node (lf 999920078253867210) (lf 1103486371437723656) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260743))) (node (node (node (lf 13221601413) (lf 83570936971275) (lf 13221601413) (lf 13221601413)) (node (lf 12148056227) (lf 981883680853491740) (lf 12148056227) (lf 12148056227)) (node (lf 97926090784102505085681668) (lf 1053947873035092032) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129207784521898) (lf 8781541966586139164680) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695883) (lf 105557948628999) (lf 1695883) (lf 1695883)) (node (lf 846771849111306380) (lf 7822230229749414133804) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793849485) (lf 1144037459110920264) (lf 121509793849485) (lf 121509793849485)) (node (lf 140753864720572) (lf 999880487445594132) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 47832447000599) (lf 117657073139798) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 8634085127377715462188) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 9371927891819419615318) (lf 52232641372183) (lf 52232641372183)) (node (lf 3490077) (lf 855785095276511268) (lf 3490077) (lf 3490077))) (node (node (lf 4228128799) (lf 9371756720948718764056) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 1008905280631341108) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 134702523793446) (lf 69825364451415) (lf 69825364451415)) (lf 3539285))) (node (node (node (lf 79791760533807327459983364) (lf 9060679708) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879637157) (lf 1008911876090232860) (lf 11879637157) (lf 11879637157)) (node (lf 98531217821735768159698950) (lf 8043744292016778559552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114718415) (lf 666609716033650700) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288604689) (lf 1144019867797536832) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 9371765739143089799212) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 8265105227498765598796) (lf 7449731143) (lf 7449731143)) (node (lf 2105599) (lf 999900282413105174) (lf 2105599) (lf 2105599))) (node (node (lf 7896026205551422750854) (lf 1053965465221333003) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957911) (lf 819754096281436212) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839167513) (lf 1008926170144309338) (lf 5839167513) (lf 5839167513)) (node (lf 3244331) (lf 8191237171017337569328) (lf 3244331) (lf 3244331))) (node (node (lf 14966579351) (lf 1008889885857742872) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 8633941017687197483062) (lf 12819292319) (lf 12819292319)) (node (lf 122610245099679) (lf 5682263782215928414216) (lf 122610245099679) (lf 122610245099679)) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 123708011454609) (lf 963853889986805784) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557105825) (lf 8634031089679745056822) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564941984) (lf 720650712538939400) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 81000834017446539126980612) (lf 98965106786356) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 981901273039798300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 963882476215304264) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023603) (lf 909828289194442764) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 139647037456456) (lf 12013723795) (lf 12013723795)) (node (lf 1450157) (lf 7822338316140471222316) (lf 1450157) (lf 1450157)) (node (lf 6107586627) (lf 8265105231896812109908) (lf 6107586627) (lf 6107586627)) (node (lf 3244301) (lf 7231916395095520575514) (lf 3244301) (lf 3244301))) (node (node (lf 101715094446217) (lf 139647037456504) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 8043699249423435006004) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232909840411) (lf 1144037459111116896) (lf 52232909840411) (lf 52232909840411)) (lf 3440961))) (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (node (lf 12013854883) (lf 94562832187420) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 100063612010550) (lf 15235326147) (lf 15235326147)) (node (lf 13208400238163494748198) (lf 999900281473581064) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 647179) (lf 98964099989515) (lf 647179) (lf 647179)) (node (lf 3288702989) (lf 123152148201500) (lf 3288702989) (lf 3288702989)) (node (lf 8634058124478159274122) (lf 117654589980744) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798647) (lf 8191075026037589147668) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516071190661) (lf 116554944118791) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499315) (lf 8265105209906579554348) (lf 1499315) (lf 1499315)) (node (lf 121510330671253) (lf 1053958868151599188) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227927) (lf 101165807829024) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236565) (lf 774702705502683160) (lf 18143888236565) (lf 18143888236565)) (node (lf 12013887643) (lf 963869283149594676) (lf 12013887643) (lf 12013887643)) (node (lf 999919527894007962) (lf 134699301863432) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195211))) (node (node (node (lf 1105927) (lf 98959536390155) (lf 1105927) (lf 1105927)) (node (lf 12148056197) (lf 1144013269854748700) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289221) (lf 8265060184905422045248) (lf 117111747289221) (lf 117111747289221)) (node (lf 827469) (lf 5534689831825006821388) (lf 827469) (lf 827469))) (node (node (lf 1433759) (lf 963875879145439243) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 810742497637990444) (lf 3288719399) (lf 3288719399)) (node (lf 120960038027404) (lf 139646433263688) (lf 120960038027404) (lf 120960038027404)) (node (lf 1720444884563640382) (lf 7453178242589612261398) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84023517546408279781031942) (lf 119856096378970) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002839869819446395028) (lf 94566053871660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 1008923972329013334) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244321) (lf 855785095410728998) (lf 3244321) (lf 3244321))) (node (node (lf 6375596059) (lf 8633895965198249279512) (lf 6375596059) (lf 6375596059)) (node (lf 69823216672815) (lf 98964100382772) (lf 69823216672815) (lf 69823216672815)) (node (lf 105785658223678075989245982) (lf 134703463465030) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277145))) (node (node (node (lf 10268778629) (lf 864785690750451723) (lf 10268778629) (lf 10268778629)) (node (lf 1450151) (lf 1144019866924613660) (lf 1450151) (lf 1450151)) (node (lf 117661100425350) (lf 8634040102376557953088) (lf 117661100425350) (lf 117661100425350)) (node (lf 1144045712696787118) (lf 6272586616372495335436) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10805715085) (lf 117656804573256) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 7896071249239915102252) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 9371909871923351961676) (lf 16040714443) (lf 16040714443)) (node (lf 2105537) (lf 6125039693076896153626) (lf 2105537) (lf 2105537))) (node (node (lf 1677910037) (lf 123154631426144) (lf 1677910037) (lf 1677910037)) (node (lf 135802102669479) (lf 8043645206227906461748) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120885321) (lf 1053962166686482522) (lf 8120885321) (lf 8120885321)) (node (lf 3244337) (lf 891820490707484740) (lf 3244337) (lf 3244337))) (node (node (lf 35736342749213) (lf 1143997876692123672) (lf 35736342749213) (lf 35736342749213)) (node (lf 140200551833775) (lf 963870381587365942) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371954918371161194702) (lf 7305577260705321746440) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3375461))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 286725) (lf 286725)) (node (lf 53330676293657) (lf 8633995044390051610648) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028272) (lf 7822338321638029361206) (lf 175926223028272) (lf 175926223028272)) (node (lf 9371950412022486253726) (lf 675614716265152520) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 221195) (lf 918828887084204043) (lf 221195) (lf 221195)) (node (lf 1450149) (lf 6711476252) (lf 1450149) (lf 1450149)) (node (lf 40136939708425) (lf 981890279936835648) (lf 40136939708425) (lf 40136939708425)) (node (lf 974947) (lf 693631313797922828) (lf 974947) (lf 974947))) (node (node (lf 792721505079361672) (lf 123151745351691) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1369121227842879504) (lf 864785694508711980) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53331750395977) (lf 8634085144969901506636) (lf 53331750395977) (lf 53331750395977)) (node (lf 3318163) (lf 720660608143589402) (lf 3318163) (lf 3318163))) (node (node (lf 2214797333) (lf 9060679780) (lf 2214797333) (lf 2214797333)) (node (lf 135802505322647) (lf 9371810779537410097204) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510256153) (lf 1053962167626055770) (lf 6510256153) (lf 6510256153)) (node (lf 3424565) (lf 999907981276201030) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624741008) (lf 9371927857734559154200) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933595545760) (lf 8634040096878999814198) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6913040483) (lf 7305658325498614562824) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552835717) (lf 981883680853491723) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204227498147) (lf 1144030862041055260) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206509478091) (lf 1053954470104891464) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007253) (lf 828744804740546580) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 112156897542155) (lf 1220629) (lf 1220629)) (node (lf 1581233) (lf 918828888829296684) (lf 1581233) (lf 1581233)) (node (lf 14295916691) (lf 8265123246295321624660) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 8781541976481743814682) (lf 3211535) (lf 3211535))) (node (node (lf 828750302635278472) (lf 83569594826776) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526425) (lf 918833288083767348) (lf 12953526425) (lf 12953526425)) (node (lf 12765570287405265141786) (lf 139646433427556) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195205))) (node (node (node (lf 4630683653) (lf 810731505138958360) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 94564711235612) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 1053942376416755766) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962059) (lf 7305793433487435923464) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81605370723245044590002182) (lf 100062269456395) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059277) (lf 139646433263644) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336231399437) (lf 119853479051336) (lf 42336231399437) (lf 42336231399437)) (node (lf 25233924214) (lf 999900282278887444) (lf 25233924214) (lf 25233924214))) (node (node (lf 954846693886673028) (lf 1053958868151468043) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1482805) (lf 9371909854331165917228) (lf 1482805) (lf 1482805)) (node (lf 1098999269653250196) (lf 1053958869091172436) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3195163) (lf 8191237162221244547104) (lf 3195163) (lf 3195163))) (node (node (lf 1279039888305635348) (lf 7527082313574408159256) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 104465551409306) (lf 981883681524891700) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101305037) (lf 1103486372243030036) (lf 15101305037) (lf 15101305037)) (lf 3244369))) (node (node (node (lf 1122439) (lf 119852807454731) (lf 1122439) (lf 1122439)) (node (lf 10846928735012479320070) (lf 100062269456412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 954875284410613892) (lf 8043735284817523802176) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438291535) (lf 6272559594774731063308) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1140957193) (lf 105562445217856) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 7527091331768779194412) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 139646433427528) (lf 5436465223) (lf 5436465223)) (node (lf 140204310388927) (lf 828753600967917590) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 118209782161559) (lf 1144034161448697946) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307581975) (lf 9371999926323713490988) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568553951382) (lf 1144031961552814166) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211559) (lf 999900283486847014) (lf 3211559) (lf 3211559))) (node (node (lf 10805829783) (lf 864774698050256920) (lf 10805829783) (lf 10805829783)) (node (lf 12953575583) (lf 9371999930721760002100) (lf 12953575583) (lf 12953575583)) (node (lf 123710025162959) (lf 5460866824533992112136) (lf 123710025162959) (lf 123710025162959)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 87046201075363972919787536) (lf 8265096191712208519192) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691421881) (lf 918834386387435574) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332689952801) (lf 7305604282303086018568) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1269899) (lf 94564711235595) (lf 1269899) (lf 1269899)) (node (lf 12416589961) (lf 954875276826345500) (lf 12416589961) (lf 12416589961)) (node (lf 5436416069) (lf 1053947873035321408) (lf 5436416069) (lf 5436416069)) (node (lf 1666396739890462770) (lf 7305631306099873546252) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812127763) (lf 6711476235) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 981879282807144492) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502259728) (lf 112158239916108) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3211529) (lf 7231871359099246788634) (lf 3211529) (lf 3211529))) (node (node (lf 84122774184073) (lf 139646433263627) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 1008905279020531764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967241) (lf 1053965465221365856) (lf 8120967241) (lf 8120967241)) (node (lf 3359031) (lf 7305793463174249873470) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 1053925882802765848) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 981884781170737206) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 828759097586614280) (lf 15772442787) (lf 15772442787))) (node (node (lf 918828891648401546) (lf 98962757812231) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8633859947400709554314) (lf 1053959967663112220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509461699) (lf 1008922871206674504) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121147495) (lf 693635711844433940) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801155093) (lf 112158239719435) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 7896161321232462676012) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 9371927890719907987540) (lf 14698569923) (lf 14698569923)) (node (lf 3326223) (lf 8191093047033168429088) (lf 3326223) (lf 3326223))) (node (node (lf 10404098780955983101962) (lf 7084324427007554584600) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819341467) (lf 954862083760619572) (lf 12819341467) (lf 12819341467)) (node (lf 122610245066955) (lf 1103469878763061256) (lf 122610245066955) (lf 122610245066955)) (lf 3162439))) (node (node (node (lf 13221568645) (lf 963853892201398296) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275589) (lf 98960878764060) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530505183301) (lf 963875879145504832) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857656139978) (lf 7453376393276635529224) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433745) (lf 100064618807350) (lf 1433745) (lf 1433745)) (node (lf 846773498580123812) (lf 7084360466799689891884) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5167947789) (lf 123152148201544) (lf 5167947789) (lf 5167947789)) (node (lf 2007261) (lf 8191237155624174780436) (lf 2007261) (lf 2007261))) (node (node (lf 954862087250813060) (lf 981902375571374166) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 169328347742228) (lf 9371927868729675431980) (lf 169328347742228) (lf 169328347742228)) (node (lf 6376054807) (lf 981902373356781654) (lf 6376054807) (lf 6376054807)) (node (lf 3375389) (lf 828755800930730020) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 8264952076524132401176) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 1008905279289163828) (lf 12953559221) (lf 12953559221)) (node (lf 53332690034775) (lf 1103490771094913056) (lf 53332690034775) (lf 53332690034775)) (lf 3375445))) (node (node (node (lf 1122313) (lf 6845333515) (lf 1122313) (lf 1122313)) (node (lf 12282290339) (lf 918839882200645660) (lf 12282290339) (lf 12282290339)) (node (lf 98530627489893313900199942) (lf 8634031095177303195712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114718443) (lf 7231790286609372577804) (lf 17114718443) (lf 17114718443))) (node (node (lf 2214731785) (lf 105561169854475) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 819749696892747820) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 8634031101774372962380) (lf 6375989323) (lf 6375989323)) (node (lf 1153061708850118846) (lf 882806692101259286) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 7895918115861830975622) (lf 123154631262304) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437512780695877238806) (lf 8264961099116549947444) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510272597) (lf 1053959968602800214) (lf 6510272597) (lf 6510272597)) (node (lf 3326247) (lf 828759099868315690) (lf 3326247) (lf 3326247))) (node (node (lf 12819095707) (lf 954846689523990552) (lf 12819095707) (lf 12819095707)) (node (lf 140200686117039) (lf 8043645207327418089526) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862815) (lf 7305541231908302716936) (lf 140202833862815) (lf 140202833862815)) (lf 3277151)))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 106113677861009) (lf 9371900836136794882072) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691323553) (lf 8043735279319965663286) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490593) (lf 828750301493461000) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 42334217805837) (lf 94566053412875) (lf 42334217805837) (lf 42334217805837)) (node (lf 828759099600830600) (lf 112158239719452) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663051) (lf 1053947873974894656) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 828753600296828940) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 128651921014856) (lf 12013707411) (lf 12013707411)) (node (lf 12953460911) (lf 1053936877918814252) (lf 12953460911) (lf 12953460911)) (node (lf 6107603027) (lf 1053954471044661324) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 828755800259641370) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462601) (lf 9329115238) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639157) (lf 1144013269854912564) (lf 12416639157) (lf 12416639157)) (node (lf 12691792315561036808216) (lf 123153356210272) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 1143997876692516888) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 1008906380142968886) (lf 13356277955) (lf 13356277955)) (node (lf 1603336999258325028) (lf 882806691161735176) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 253969) (lf 1053941277911760948) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 1053962166686400540) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 1144030862041055304) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523800663) (lf 7231844334202947633172) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516071190675) (lf 1008922873824018516) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482931) (lf 8634031084182186917932) (lf 1482931) (lf 1482931)) (node (lf 5704818709) (lf 1008922872817385556) (lf 5704818709) (lf 5704818709)) (node (lf 3277077) (lf 882806692772347936) (lf 3277077) (lf 3277077))) (node (node (lf 14698143899) (lf 7895981166252251250712) (lf 14698143899) (lf 14698143899)) (node (lf 12819259563) (lf 8043744285419708792884) (lf 12819259563) (lf 12819259563)) (node (lf 999920078253867162) (lf 1103489669972656136) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293511))) (node (node (node (lf 11074183301) (lf 1143997877296545816) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499043) (lf 98962757812252) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 105561169920064) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 909801896888844296) (lf 876645) (lf 876645))) (node (node (lf 1302663) (lf 105562176553024) (lf 1302663) (lf 1302663)) (node (lf 846773498580074636) (lf 7896017206044386557996) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793800333) (lf 6845923400) (lf 121509793800333) (lf 121509793800333)) (node (lf 2089087) (lf 6125012669280108625942) (lf 2089087) (lf 2089087))) (node (node (lf 84022336846697872777953286) (lf 117656804851798) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996881045) (lf 1008900882584829996) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631495) (lf 1008923970986836054) (lf 122609976631495) (lf 122609976631495)) (node (lf 3522845) (lf 7305766427282834440228) (lf 3522845) (lf 3522845))) (node (node (lf 6375612447) (lf 819738699897421848) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956087) (lf 9371954894725486215220) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451359) (lf 1103492971191943216) (lf 69825364451359) (lf 69825364451359)) (lf 3178841))) (node (node (node (lf 9740205138888510980100) (lf 8053293067) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508069) (lf 105559827677212) (lf 12416508069) (lf 12416508069)) (node (lf 118211393151171) (lf 8265105220901695832128) (lf 118211393151171) (lf 118211393151171)) (node (lf 17114718383) (lf 8191020978444014092300) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436088337) (lf 112159246352456) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 864785691287486508) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 963882477154910284) (lf 7449862223) (lf 7449862223)) (node (lf 17249067233) (lf 1071957876451164182) (lf 17249067233) (lf 17249067233))) (node (node (lf 1253401) (lf 123153356161031) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 9371765743541136310324) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510272585) (lf 8634085152666482901082) (lf 6510272585) (lf 6510272585)) (node (lf 3309867) (lf 891809488611885104) (lf 3309867) (lf 3309867))) (node (node (lf 14966841503) (lf 83569595187224) (lf 14966841503) (lf 14966841503)) (node (lf 17114325175) (lf 9371810780636921724982) (lf 17114325175) (lf 17114325175)) (node (lf 140202699612319) (lf 5903624711100845686792) (lf 140202699612319) (lf 140202699612319)) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 864779649745617040) (lf 8634040080386325397528) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 141300197695649) (lf 954863184614424630) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564941984) (lf 7231862342004387381256) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 81000834017453136398098442) (lf 98965375221812) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 10994736874783047434250) (lf 1008922871206674460) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99740291233316286277107722) (lf 981896874993221704) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1859795) (lf 101164465651724) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 139647305891912) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 7896125292435443646508) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586579) (lf 963886875201421396) (lf 6107586579) (lf 6107586579)) (node (lf 3260685) (lf 7305703371390492999706) (lf 3260685) (lf 3260685))) (node (node (lf 6789122479188201341064) (lf 139646433427467) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639129) (lf 8265060178308352278580) (lf 12416639129) (lf 12416639129)) (node (lf 1558297154224275530) (lf 8053899364) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 105562176487435) (lf 4630585349) (lf 4630585349)) (node (lf 15235080355) (lf 918828887084204060) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 1144014369366769718) (lf 13624729795) (lf 13624729795)) (node (lf 1925227) (lf 1071957875511640072) (lf 1925227) (lf 1925227))) (node (node (lf 385031) (lf 98965375615028) (lf 385031) (lf 385031)) (node (lf 3020201997) (lf 1053965465221333020) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 1053959967663112264) (lf 1679437) (lf 1679437)) (node (lf 17114783959) (lf 8191093040436098662420) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108257235077) (lf 116557293060180) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388643) (lf 963864884968865836) (lf 12282388643) (lf 12282388643)) (node (lf 1098999269653364932) (lf 116556286427220) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3277079) (lf 999900283084193824) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 774702706844860440) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466222563498) (lf 8634040095779488186420) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101305051) (lf 1103463281961631756) (lf 15101305051) (lf 15101305051)) (lf 3244363))) (node (node (node (lf 73735) (lf 105557411463179) (lf 73735) (lf 73735)) (node (lf 99517413499013) (lf 918834384642424860) (lf 99517413499013) (lf 99517413499013)) (node (lf 116561924366530) (lf 918839883811356736) (lf 116561924366530) (lf 116561924366530)) (node (lf 827437) (lf 5682263784414951669772) (lf 827437) (lf 827437))) (node (node (lf 1695903) (lf 981890277923356683) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 8633886968994110799916) (lf 4228259887) (lf 4228259887)) (node (lf 990904631520952460) (lf 8053899336) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1720444884563509310) (lf 8781343815899115896854) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 100615582834835) (lf 119853613269003) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 1144008871808630828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068439) (lf 9371954913417183887446) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277089) (lf 882806693175001126) (lf 3277089) (lf 3277089))) (node (node (lf 4228112407) (lf 819738703118647320) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893667069982) (lf 1144013269855141940) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025195735) (lf 16443179088) (lf 123710025195735) (lf 123710025195735)) (lf 3342681))) (node (node (node (lf 10268844169) (lf 94562832187399) (lf 10268844169) (lf 10268844169)) (node (lf 1515687) (lf 112155286896668) (lf 1515687) (lf 1515687)) (node (lf 117661570228358) (lf 963875881427320896) (lf 117661570228358) (lf 117661570228358)) (node (lf 2105583) (lf 828747003226963980) (lf 2105583) (lf 2105583))) (node (node (lf 11879456909) (lf 117657073008712) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 8043645201829859950636) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 981896875664425036) (lf 14966972615) (lf 14966972615)) (node (lf 17248821441) (lf 6272613645666841002010) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143619768329) (lf 1144037459715145824) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802102669463) (lf 8265006135112823734324) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839069209) (lf 119854821310554) (lf 5839069209) (lf 5839069209)) (node (lf 3309873) (lf 909834889216999492) (lf 3309873) (lf 3309873))) (node (node (lf 35736342732825) (lf 7822338305145354944536) (lf 35736342732825) (lf 35736342732825)) (node (lf 140200551833759) (lf 1008906378532159542) (lf 140200551833759) (lf 140200551833759)) (node (lf 8265145767599913156766) (lf 666607517010395144) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p35195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5b2875c3d3059d0c2616f80f5080a0c22874c03504c1439e3e1850c88f7009c019847a890301b424050e583d6181a871c6030c0a14a42dd50e18cde1e5637a86f288571fc43ca442388561b3421147c18f2e1f023a2c82d0e89437e03581e706f605b286ec1e701c5436e0af81248ee71dcc14f408180ce0202846c0f920d509a603182688e57037484640c78e56031a86cc06306ce09aa39bc80f0e6d40963d7870c8e4b031c8128724862b0c5407150d7832a087a86ac39f07154296852820e9aa3174c6a8426b84d6031a81bc2e3206d1ef641787bca1a7024417780e28973024c25c50d180be031c392882d0e1a01dc0039038a19f0c8c0715061820a08823d9c0c720c20562394c0c70e4a1ca4416881d0e1a1ecc03a800908dd4336180867ca18f031c3928729105a207438687b3218e11ba25ec0930979432e3e1850ea1931244284407b80f6422c10750c383b6021c86150c7801201da536c40514d943161b3876ca187043c1b39086a18300e404e503da07a031a85fc2fb0cf91cbe39780c6a17b031c392882d0e1a01da85dc05f02fe05627d4c60f1f5142e684487c6a16f1c940635039a07209a285ac19b028d206641888190d1d42be02f90aea16703bc858c05f00f542be01e8072a0d305fc07782dd0ed9416e202830aa093183c287476d80be416c3f8876d04ce00540039048a0b7017c38a874120d109ae82d826aa09b031c826820ea15b1cf43a447778fe21dda3d4c81d0f51414608990508f731e5c3dc47278e4e031a7d4c0c70a1e3ea439250ab80be039c04c80752153422438e50a78a32173c2d0429b81120a6a852c73d0eb9428e3e687970e45412e3bb87f10e410b2604680ff0592412a850c8230f391c1e38387cca13f427c095812f1545427e50981311351427641b87e390621f8a411c82510451cb639680c68fa320c43e8509b84ea0e2a84cc6b70ba61b7a84bc327084942562ca8c02a127197c647509181fa4162419c835106640b2399c733105e1c3a847c5030c051c2607d8708a06703340699032a11b037c33e505180d207cc1bc816c8ee7031c82887728ee320b43b84769903a1da2845c75d21132074388507f80c641fa843c061018e41840ae508588721382841c34b20cb40a4363471ba0ca1c6a840c77320cb41941834fd380963f4a83fc03b00e540ae81586c6a0fb03d4835507b905e1c6a83ccf9b0ff941de170906aa0bf20bc3b9505ba0be1da23b2c0eb05720c1a384c08d009202a2383c0c70e121cba381c7650eda1c0c383870d0f6e416a83ac729018d416e82d8076a0e720743d950718eda1fc43db506f8efe0c1a836c415043d41ae06387250e061de4183506980e600140ab50678e364196417877aa0c74184063505da0ba031a39ec81d0e79418639e905f903a1ca282ec72b1f9e055a3bfc7070efd416e0048470a0b302348194739905a1ce282bc073206b031c81a870c8e97203c3a55045a08a1d9282ac1d902ad414e41687648e8f20bc3a347af905a1eba828c82f0e4d413e3ac820aa07b40f4396504da06a1d62825c05301511dae089816c8e7f1cfc407876aa093055c03990478e724116416870ca0871d6c820c82f0e6540fe193842c9f87024c7e1503d84ce40ee383876c901320c440450398eda031c383872ca06f08c41335035905a1c92819c051015140c627f86069f3b1ab47ce423f8d5a1b1a11ec23d047e1a92817c167071d40b635686dea0570d34814c8210f0b20c43c250238d52408a385c8230e161e7420350278606101a812c7030f86142a811c33506b54086093834ca03f1a341a6501d8f32404280dcfc7006d406635381270a81405e3cf8408a02b1ae436f5013840e10223c7c8350f1d40461028408a01f1acc36347878f0e1024385879ca01b20cc41a8782a0170cbc1a650098d4e0cdc0a0835aa00f170c36a481b90361a3a3f0c7e1106a1d3a802c8350fc1400e3f08835103d40061e083c306860aba7ffc7531ffb20943c34ffb86560c5e18b80e29ff300c401986309fef090c17d82ae9feb0bdc157451f8a2e147c22a801b0f4a20b43804ff38b8612b426c4ff18d720f5c1b54fef804200cc2304fed846e08d41e24feb87820f14048823505f20aba7f4c3e907813e9621f8fa49fcf024c27c843f09793f9635483a1079e0d627f1c18d1fc3044c0a24fdf879a0f127eec4ff03ea15742ff4fdb8df23f661e886d49faf034406f82209f973edc7e585689fab01b423d4fd380ce04040cc80809fa31ed47e7c80f0e7d3f361e5833706b13f2e0f58fb70d7e180a7e4c0d501b600da7e3c23704721a922b2c5651f8b01b427c847a88f301b427c84789f8713ec25e4fc18202079c0c9821e9f7f140c0714fbd823214ca7ddc5c709b93ee634c869f0acd3ede0f585fe9f6b13942864fb38ba2184a7d8c10103ce064c110435583360d540a747eb905a1faa7d7c18d1f5b044c0a34fab8b8e1382114c0cb01ae0892111c229019a088a7d4c82d0f853e9e09b8257006d3e9604984f9096915ae2b5869b0ac91806036843708f517f630080df0bf91ffe41887fe9f471a547d0c5c70da93e7e24c85a49f3b1b1c36e881f1f3720d44194123824606ea7ccc5250a4e00da7cbc23b05ee09ca7cac5cf18ef14642cf4c4f989e15e42be8c50989f313c2c78c7698ff31fc646857718ad) (ReplayFast.packedGroup 6 0x196449480a51f7546c632f8980a35f0f341da88930ca6196c4c851ad8b760f041e688930cc2196c8d5c929095a26428d4c32d066e22d28d3c3d50781467e3a8919ea34b170c25685b4a3471b0c0b38566a343163c48a519f810e02148cd519d8ba2168a8cdc1cb10dd40fe37e903ea3331c143e251978dfa1b522d3c6f50b4d22d61a688b491d3148c2da45a791d225c48cb85e90b4e254a867c313219d169e2d387e51046265435886c6a32f23a44b891970b8e1714494894323321bb435f89530ae626528ccc66f0cb226428cbc5a70fd21d5c4748971010e021443781c903f618728cac3cd0da9464e33b80e2a323428420445a791d225c48bf8619010e022c2e685e30bd2257c4a985190b4d463e09881caa31b0ebc36a517f810e022c2df85c522fd23a64748980a2ff257c8bd894291d346348bf80870116197432b89291322170c2e4866f12be21bc4a186ef22f61fa43ab918107d223a28c6c9810cae197c4c888930cde0f3415486d50d2619428c5c2a90ca14626802917aa30f0aa41df5185846a0aba8c1c31908494606043808522f945fe35f89530af226528bec205039145ee28b85a4a2f3018c3db9073207641d40088268a2ef023407e80e2a2eb1b4c26c51738b8616ea8b8c055015545be25c84bd08723eaa8b6d07b0f6145ae238902500ed45a60f285b087bf0b7c20283dea2cf409403a51658b7e171c0dd80210155458e02480aaa1db046c8765161804e06ea8afc5f122bb14a42da45b18b62048a310c6210d96186a88fc099223e082a8adc19102d945660ef836702ad455e23385c10a8145560d4816ca23710dc88d515381da0114265809ca07b021c03182e903b640f2897d12f1f8143be31790eea2a318c4352514f820a087a220c44308821a928a6c7b908dd1dce04482e50ee5452e82f829e8843171c26c441d8842107436a47fb8ff61f942cf51498bda1bdc8a3c6750dd9451628b859ea08b08b4857904504cd450e19a8358a28313a43dd513f81fe416289ec06903e6038a89dc6bf0dee17a437851398072124426580752152026a89bc1f502d91a0e34186d4a26b19e4376504f8e72413a899c66f0ca544c60c6821ea25f0c6438450dd80d24372896c5c90da944ae200833d078944a61f380e29f7f07dc7df51278c221422892c43108dd448e33880e2a243044c0ba511fa0f61d6a88ed07108c9446e27f91009f7f0c047df511989fe157423f51178e6a1c7288ad0b121721422825c4ff09010ade15b904aa227132c04d51118b921502887cfbb08c14436308820a859b0b3436a510b806a118a836c1e920d91cc60ac87390e61442629b8132a20f0cdc1a28144a20b19543178260a20710dc24051018aba120287fcfc704c143f68448076a1f71404300505b81e2125482d50f98d1e1e0a873c7bb21cd43de15880a8a1eb1afc37650e983e6437e089816ca1931f0c28450c380a603f416680a8a1831bac1808400a177422485850b7a11201ca855c43708c942060a2803104c141be8378714a097010c117809920960a72838c43d08761a92834c1dd0f75416e275850aa0ab0c043718400a0931bdc35f85e90dd940e616d82b3045e420414e4fc5872205ba7d3c17f20a90e46361838a87130e2434e839098ff41c42384c4f809203ec040407b80be01ea41ac02521d1147e031903884d7018c135451d8a3a147a381c0650e0520c621f8fc4905f04f47d3482d81e64322412c4e92091207616f905a90370ba48614817810a42aa40acc4f18fd204e0e990ba9023074c834480f810a43021aac05706a901de02f807680e7017c039407980be01e203ac05f00e906be04381ae84cf018c133409d810a027214ec089053906c604381b08367021c0d9447180ca11c204cc08501311276045849c88df0194237447580ca11d2239c06508e509b6031826c82bb01840ae415980c205620adc06102b5055e03081568937022c24d449f8116127a04dc0850135027e042809e853f022414f44a181161282406c19521bd1fee412881a8f2720943c9475190621d4200dc81d00351f6e40e87da8ec720743b14735903a1cd23ddc82d216d1c0641687008f4720b43dd47a18f461e823c6c7a30f191d5e3d187568ff31fec3fc47e78ff61f9a3e9c7fb0fa51d563fd8754900f20544064805902a201a400c81510011a3e41a868e8fe720d440247978f2e204a3f8c7970fe51f7e3cb87de8f9b1e5c3e647ad8f2e1eb23f7c7f110211f7640787ee8f4f203c3ee475f901e1d7a382c82f0f4d1a3e40b868e80371c1400d47018e02006a81bc063206d4156087806120a940261e590089fef02447fb4ff581223fd225ac093096902c604680b0815b0234056435d8d520d721afc6a906bd12de04984b68977024c25d427380d609ca157c091055d1506353854082db01a40b6417380d205ca0bac06902e902ae04680aa8153023405440af811a02ba0b8c06902e105be034816e8a8f1a9c2a345438d4e150a29fc6a70a7d1516353854486b71aa41ad43618d520d821acc6a906b1048e04781228377023c0dd447d80da11f223fc06d08fd41460c890509f9b1aa47e64479887e11e27cbc06b1f2d43ce0c5820aa1e301a40f3819502d91dae0f38069031a1daa03dc611092a01ea877c62d006d1c46388881d0efa0c2a83fc0f120fd43b603481e70326)) (q (ReplayFast.packedGroup 6 0x5123fbc609133a24b406d80d700da01a4033858f0b0616442bb894b10a6255c2b58df50c0646ac46787f71c720e9c72d48cf925a264c3fbc58f0b0616442bb88531296255c0a0929b11761b0c46786130fee402a960c69f0d3215a24c9c99d1325396e43a820511d9264e496806b00ce36f4714858f0b0612144a589931c9614f431c88751cb6081433f923d11d94aee17490c4933b4aec06d80d700da01a42c785830b2215dc4a5885312ae1a9c0a0856b1bea4a6c45d8603133a1b0c2e088cf20161e0c7cd901507ae23b495fc6fd24794a5e0cd9296a57b1e141a752bb925a01b42468ed0a573172445a492d80da019c244892d092a38e288bc1c3222d3a3e95c8f0303823a3a95cc1c3037a3a0a95bc6f50da94ad6014801d08c524b624a892ca5671ab436d52b1895a193a831c36705d2418a496c4890a0e01b4033858f0b0616443088577125a255c4a588531c3617240cd88b4a50f08b494352af886a126a956c1d923d9458606b9160a55700a400e84649c130a443424df58d7e4a6a6f5c785069537a66f48df71bce06fc6fa4de99bd237ac0e08e089bd3070c0de8de8a22f026c88b8132a2d70064003916aa553170c43752a78e1a1ebc237516da2da026a7c3c48b1f0d4a96857870d04ca1eea951c06d00d6019c24484951c4d4a86950856f0b0623f2950c9050ae2254294fd0f906954a7694e929f12a2164447e529f8af615fc482529d90a2212c2bb884ea53701b403485210ad14a660c08e008e7f1cfc0bf81851d4d1cfe759817b1dc10576136873f02b94a5e06b80cb04414a561eb9015080e4a4e3d0883c8fef3ff43fb529187961b52947c3e9079210a2946c7130f6a122c945c46f001201d21efc1d507bd4a263618440a50f0b7428f47038e0609a2942c69f0d460912941c2af25030cf493fc3cd078149f6218848508dd49ee116927985d609a293bc50921fb43f43e35275804a00a401780351f32150a939c4e50982126c22a92718f521efa937cfc91fa949b62808fd4a28f1bd48a3526b81a2033c375867ca4d3134c933c4390969499636086eea4c716740d9526183b2043c0ae525f80c20784396525d81fa02a292dc52b24b3111c3525257831a05ba92ac5b31f49494e0ef815ca4a3170c252915ea49f492c352524da2ee45ba925c4fd0c8e111c25b52498bd2491e37b8618a3530f248d45245a48a491c4d3812f1541491e0958131142149164e88a57025a2eba921c06902de00ac07152418b4248fe3f081c8a47b0f2436a523b8a4248e636186a49fb31bfc7ec52378d86159a908c6c107da484291ac1e9237948ce3618562a4630cec09d835ea45f17442cf4f8987ae10227c1cf831c7e121c7c4522d9eb23d8c3218f68a4570f3c1ac522985723a62913c5c72439489610d842ca443024c046802f003e4882911c6630db93aae7598eab037e39aa910c46509bd224632e8890a43f0cbc095834ca43b024c04684dca43712642cf52158126023c2e09214a4331e343ea5217811a024416952158a4616ea909c08d01220b52908c6f90de1482e1e8920aa41f0c74169520b811a0244905520d81260244899520b86320b4a437c6a910dd48262f4861ca40f17442d05205807201d4854880ea407070c0de8e86932b0f444ca52018cde1a128ffd04702ad47f60b385210a7e159c8fdc56923f313fc30051f78f0a0afc1a751f58482090c35251f38d4a090c1e251f181120b6c39651ef8c7211ca8f6c10f0f6547ae25b84bd0b86053a8f4c08b09de1eea8f3c2e903c641d28f2c60d0c2239628f1c13d06c1478630585daa3bf182c3088f46a3bb04148edc1e901c5476608291d783d6038a8eac50108fd2d866cf865f16c120ce419881ea39701a48e551d3a37a038c04783c4a3a313142608e6ea39f459c23751cd8306397284ed09d0b41472e036856a86e303f473a436986d21a241b850398c8640e28e4c4c50135471e2ce849aa38b17a411151c383b2043c0d751c1a172142a8dfd0a9013144260239108a37b024417c80e28e67124c29b873300e946ee085810f1cbd1cce3998132a3731e6c20447b380c21eca856c10b038207640d790ad02b146de02d8036a36b1bdc37651b3863e0f448d8c0a505a546be16d822f05660a728d6c1ed023605d2831c1d320c6056a3cecffd0f3946a61f1833d077d1ff63f987fc932b0c64216498184b20d624a9c14107460d6a4a1c5c50da924a62e2853e829f14a42db4149829e00840a445a785f21002234c5a71329117e22f802508d1245602a84d3087211822d3c5a72352250c49485410a4224542be8952925346a44a189810b92197449451ab8b82148c2a051a98b1224528d0c3370789467e2918544a3370e8c1b0517f8d8615b24ccc6c307192646290854292e31bfc30c436d865e0f5c1b6495f8b8a22d6290854090df0f3c36a45a7824e021c042919b0b4e257c093808701161d4c3a78ffd200a1694346886f1169224e3618167071921be3a780870b4e257c045900522f6250c35391a112e245fc1e585e490870aa47ef45a78b4e148c29489430ae6254a2f2c6fb0da9169e8d089710b7e049c2d385b51302195c32e91aa8b4f169c4cc85cd0d5a467c41b86df07aa1b6c33185e10bca16fc4218083010e021443781cb0ea63ff48d491ad0b6646bc1df91b111260aa4150899101c6) (q (ReplayFast.packedGroup 6 0x79c07e91309c7313ec2d986029c6718b4255864e9c5b044c1ba915a9c5708cc1394e2785520b3a710c2c31c2701540544e07891e132c02280ed09ce10c4703927d0f6241cc38287c708aa161c2844e07891e132c02280ed0aea15ec22a91990a11381602780809bff08847ec821e933b189c3b1c99d0d8d05ee31c927880bb05ec02e848d00d2019c2448e0684a31c743b182509bfb17242a24df387ae20ca4bcc5b30375255e0e980f50f65253e37a86ec91770a6c3bb91f080bb05ec246805c90eb01a4036856b01b6035c45d405d82f601740938067091212142a98e4b10ea391406d80d700da01a4014801d0ad625e423088bba35637d4301487582f6121424480671c9601740be8553129e42d40338dbd024e01b4034885312ae06842b5895f0c2e21d44a586d502620f2c45d494f82f6121424480671c9642d402e817d0aa6049c2c48f431bfe049c06d80d7019601a40338027003a213c499894f034215040dd8e13215a37cc93480a90156395c1e6859d1f46185c72c4979a5723b442c1858912f137be06b80cb043d21160f082cb8aaa05620bdc2cb00da215c165806d052205ec24a8f7682f7381402e82cb01e237bc0bd8e211bfa0b7483f87150efe2112710cdef02f603c401d806d1bfa41fc386870f0e7241ec1458e21092a3a8a710c029003a388425f84629c4301b404d809d03823aa415a8e211e120eec7a84def80da01a46f74e2180da01a47728f5702164562702c2cb00da12542498f90908b032c00e88449bdf125477d48518b861372422d0f7060d0b2e036806700ba38e471082ca8e77070c074809a8e631b0c1c942cb80ce01b40348e05005200740be87310a6a160c29b85891c8e118439d82cb0b8e25e239dc06700da01a4702817d024e035c01381a1108a213c4288e0f0ad6177c0dd42cb80ce01b46dc82cb0daa107c114861707c3472c4ab42cb80ce01b40348e05021601ac71380db01b247940ac873b0e82417c215903b0596383c1d783b51c8638b4174836707c208c414f826d0dae199431f867d1ca90b2e033806d00d2381400e806b1c4e032c04390ad1bde24540548e4f1ca20b1c16584e51c6638ac07c91ec8e63019c036812701ae009c7a187310376383a398c06700da01a4702817d024e3d0c3988def021636e406d80cb003a07640ac873b0e8e02ac05488452186443c499854724d2393c1e692630daa394c30b8fb6a21f01b4034856b079a1b5420f86170451430e036806709ae39442478e46908b019c03680691c0a05f40938e1b034206f4422473180ce01b40348e050216458470781d90e6247f27a1c06d00d246ac499856b0bbe3b4649b858f1295388602e806700da01a47028127019600a400e8f431ca205f42a7857d0ae2123c7298e47216a445c3118ed12386390c7108e0f22c246ac2d983cd0152443a710c06700da01a4702810b00d6389c8ac873b2082417c17480cb003a47f46f790c301520b1c71082b11c5a08b414d51fd8082070409951c380ce01b41d78e0f00ce01b40348e050216032c00e83cd015237bc02081c1238604cc39a8748a3cb019c03680691c0a077c0ec8e43075e383a768d0b500da019c768511780d2019c30b81a110a542d6014801d0b8a4b2a768cdb90da93ade02080e9222d386670c8e1d0906386a715c2dd05c638aa754c2b9013938de37d861e93273aa40bf8eb692a317643f8874291e70d8c13548ed8faa1e341a747f78d3a15b230dc61b1c72124c7be461b891a121471b405d8c3601742e691cb11da264c479929712a21fdc03680692542124c24a8f911df614f42a7893292a3173447991cb00ce4a8424684890a9a1214499853d1c9523ce013801d0c42171485a461b80ba23b44c991e51da217348e580670912153430d929d12a2066c479461ba396186a768c06d00ce17348e580691ca23814305854f12a2186e768861aa3cb23b42e691cb00da01a424684951df6060c2a7884f0336255c310858f12a1418e07882dd0f761ecc386800500e53d0e2bb857d12f139164a8858f12ad23ce3068e1c91db01b49648857891a12547c247f78b9a472c036806900ce386c8f28e050a9e254202ec05d091a1fda424c2310a3d1fde4c987f700ba1bec0368493092a3e447c28de5259a4b3a41fc6c323f901763fb899300da019c964805d1ca2123c72386fb00ce01b49668db9259d017696480671e86036406b806b00d212242428e291c0e392c2a992d10dfe1bdc30b82911c3a38d40c0884910ae017441f88ec90af036406b806711e620fe202839f0802391202ec0f500ba1ab411f881f1f361b6c36f84f5080a20fc83148499092215c4298405106720cc11f52d1a59a019c6de92cf8c461b540cd8027003a0d4c0a252cd8052007429e92cb8b8e1182964c06d00ce4b1e71c84891c754b1615c906aa5871acc951d06520153db6014801d0d4e11927a1c06d00ce394c2448e589da3066c427859512ad25fe72b84c71be5231679e848b1e7122ae7a1848b1e891fde3fb89791156162449b48ab8fee25e44c985950afa21444a881411bea4a6c455897f0d8608fc46288211cb71e148054dfd80da01ac9518f6c9327264c03680671bfa12547684993891a264a6ffc95f25552676347881e9327019c2448dfe925b25ac32b8972919f1ed48398fcf20ea003c0ac486f90de) (ReplayFast.packedGroup 6 0x30746958aa3202217443cc8f9b2539296652c92d326564d341028657178e2f7c85f8bd90ba219947a54a59979229645c18bd317b62f9c2e882051e5e18d47a341f9854a0f34150927f25064cd40fc869d269e326475f86571d9e34c46c8858d261e05945144ecf916e2a846948d411e82306a75fd2d5116e4ba264ccc85193234d46cc858d261205945154c99916e352460e8d2b1e822a8a642cc6f193229e46458c8f190a04c42e88ebf0c6a3b3a9a7d34b0ac64cea9a6c8b714a54d2e5e48a5917062f4c5b98f4117cd4ca61e686fb1c6e1b5491a9328a693195c8df8ac50af22aaa8dfc131237e07329a3cacb0af22aba9a2cbd317ca15e45df534381f21c92758c31d1d614d0620690a10d8d3ac675a8eb117632ec48b78657267f4cfc6988d3f0b1e32c299fd2fb1b221624666533d8cae31aa96ac65719112ec65d883cd05ae06ac8b78247092e4b5469a8d470b1e32ca96ad2f9157e35dc098917b069e3ff43f24bb1a2de12f401981bb03ca4b545d84f418ba208141eb8f40a677195c5e78bdd0af22eea96ac3cd05ae00cc0dd81e503da00940a6828d05164b5432b819f179e161c4e84bb1a2de12f40198025029a10e45d888b717a53ac675a84bd006606ec0f281ed039e0eec1de81ab004a053421c8447088a4c9c1e684970562025426a932f266a38dc75887e18cae477c99c8d411a622a843f08d28a6734ce48c788b715754ce63a7900522f622dc6b951df991229dc6498c6b2672320a758d33523be1b24352933b1d6234ac5518d351a921f868be87e123393ac699d86ab1d62462655b8acb22f6400c3634eb1a31e3ac43a791891aed4cee53c8c8b193231bc6429339a33a4cde3f0918ea66b1bd4999c6f126631a4436a532fa3be1bd437d9241a65e4b5432b8bc717022f7c52b9241179d4cbe5d88bc914b22e0c5e98be72483145c10285d124814cae32b8bcea64f0f3415086fd06424c5c25e802900664c9c99582d71d464cb41f490bea65b1bf419083cd05161092995c321262e024c05284d501c64c6c1f393298d2e49fa993c3bb03760794214531789fa3a8a87bd0f7034d3ad675a9316a64b195c68f53238c52199432253218ae6369a98fc5851aad4c7618c82d6a6370f448cb53178b8616dc34a814f079a1b5437d9316a63335c42b98daca62f4c2c32b9315a61e4c4e68f8d3f0af234c2987d30f2623355c2b98d90a61f1614986c56f1ac94c2e98492eba5d634d2984cf6d260f1614982c56f1add3b266d685851b353b1e5e98bb10ade2efa75ad3011d693b167628ec90db23b1a981c823047d4c0637d85c30c314bfe1908ea2a5fb016c16b52ef848e0d3a7b6ccd10ae2356a75aceb525de3db297dc5830b0a336a97cc5830b0a338a1f0c5850ade0f8297bc20113cd4bd67ff834ea5e728c432b8a3490c3017443052ef8b86138436684a509524bba978c05d11f14bbe0498465003a016c18d908ca5db08140e352eb996615dc69152e998d64b9e32b8c6ea5cb08147a552e38cae32fa970c131040a370296fc11502994b762c185850ade330296dc65724894b660f282249edb3ad42e184a50952024c1e681b9054a1b547b6908d006e138402d831b86360b5a7b6cf6d09c13ad62e184a50952024c26980a7014a3ad4496908ca5af34c432b8d34a11b0a840db80e29d6b3ad484651dfa3be1b5296acbaf0cae2ec2846c09303720a9401b89451d7b195c49f4eb5858e0b0c0dc814d25aa1bf496b4eb18262081475d8ebd1d4a3ac475a84e900c20b7c84652d7836e089445b52d58daa0eec8efc6910de23e4e85f86849e8b017448b8657121922de45b860b0c22477c29b8ebc916f22dc7c9860d1e892dde35686b316ed4b4e32b8b80913b017444e4ed58b0616145ca48b78a6e3b543068eba916322c432b88b6a4ef03cc93b515780b6455a88fc0e9223d45560fa91548ee7076c3b9407b81e601ea8b0c04722c13c260798f08a51b03cc9465273886649ca968c0f90615479e03191e6a1e703bc87951e189d24782754c0431d51498e0ee9262a4771a9c91d51ef89ea47ba889c0ed2225477617991dca4131bdc904513981da44e2967c2e505354b3607b8824903b03d440e48178072205a72cc4e51cb138e60f88e38a59707c44bc4e2181fe388243ac95f10e91cee020873aa5931bf44ca52a18b8e488292bc1e724ad254e1e78952a53b0f5c80a50c183ee4302407c0e7101d3fa61e48fe887db1be41f648918cc222422d8c1f10b613fde3248ff6a3db02ac02a91eca52f118c29f52798c721c0a8fec5b70d460f128f6c02500a2467c25d51e5819e03441578035096d470e28182fb01c546fe7ff834ca3331a741df516b867a0e2a8b1d2330ed50fb61f69264a2c314dc09a47298e52000c00991cea2b705fc95d51318d460e3a88bd04700e9443e19b83cb078143de0b991210351430e15983088e0745ac38150b58a0607dc3758602a0ff1afc29485f30ac540c62f9814e9feb015c0a64f778b8a150235dc6bb0d621adc6d5473f8e7e380439f81811c2d0b061e282c11fd53d5e5c88cb102622a1a7a8c6c30aba0e3a729c0391ca53d0e2ab90309e131254308850e9df703ec8b14ee58096044c0c781469da3148c2db4ea38dfa1a1272cc4330982126a72bc40107920f1272ac23b1fe9394e07391bf00e5393e35f85629c8b)))) (q (q (ReplayFast.packedGroup 6 0x350469d8f8319612f266958aa318de352465985d1040a231471e4763916e2f2432b8d731b22363428b8762979335dc7648d991b1e365428b86ad13392ec635686b51b3d24de1e680bd07c224b47f381ab03764dd40198345097a0efc070901d07aa1004801893725d62e0e5c186571a612e0e5e4935894b315e468f49458cae364249bc497017a00cc25e84fd126e35444a2865719ad251618e82d3012a195c8ef4937a68a3b54995492d879a1bf419082cf05a64c5c26a82cd097a1a5c0198fdf100f0efc3f0c1ef03750f8605e83cd0b8647f40db81b90356129425480930fc2201c9a483e1125a24dc438492d879a024c4968ebd079a024c867893f059e0b4c11b8095077e0f5432b8aa118d640448be87510f3524b64a2887087c3170c9a48a5907c224b252cc093017a12942e183cd23fa06dc0dc84a910e10a66867829912e70c04342496d812a45f249fd0cf006e23ae05382d290e3433c16782d3014e094c01b48078b8612941e6931b0d2e0efc1f2867d25fd1f861e685c3094a02f40498ebf0dea4cd41fc919507d21a542db8299003a4b7c30c822911621f8432b893f12d621a497088e28fc308a4438894511d64b844b94299a19e46c407141f9a66e45ea05ec1f9017a4c049a985c71a9a4ca4052916e83f302f498093530b8e0a8471b8d4d03ca493205ecbb11d6a3f9c14c80bd1a9a07e425e80a5210902f60598013017a021c04284bf09aa13447418e871d123a04241850b0f8e41cc2a6846e83f32ec49938eb526a60f341508299010e021404984971a9a12f40718033004a10e475f814d09c20b140fc81e90fc229620fcc4bd006600940a6935301260a840718439088a3f9c0fc927f065a12f422293531fce021404981fb1e96201c5c18657190a25b25d8ceb5265e1b2c5d88033097a4dce27e92e497634cbc26a8eb503760c7406f8bb0a65f3ad49b992df264e4dd41dd83cd0532021c04284971a9a4cd425e843909c20b0c99787e18fc225d44a3858513354c9e75a9326a2c7458c2b5537b8d7e1a9298ec20503fe28a27a2c3d1263915962e486a7079a1b5437d82a501263d149a993791f323d14152937926f6159286dc13921b54dee9a985c9012614fc2a08439006e04e432b937f26f54bde97b8a76a6ff4df4666859514514df62c7859313ed4dee6c88cdb0b2228c22b2cf45054a15929bcc5c908ba029c270537781be10022b2d3530b92024c29f854108ba10e401b8113027215949bb49a9840a26a29bbd37726d633442c989f8a6ef338c6cc85771add4db6049936d0a7d4dd60f282250376034401984bca6db10e49b68036a6e7008401293718376037c25e536f822a05129b6c1150a813d162e485231e8a16da9b5c58f0afa356a7a2c4a50952024c7a2908ca6d3017448c536780ba235a9b2c05d122d4d8e09392eca11b06e415285c9211a00dc052845d09c14d8606f816ca6bf0f541b5535d8d1a16929a9c02926a54d6e2958036a6b3195c69f5357863a0b5a9aac6b907ae1b729a9c0db09794d4637d92e4a69f433c34247638c521abc3b1534d8b8e4d2637d8618a68f208411f5029a05208fa981d30310714cee0b3856a9e8f16147a350f9865e43e4805533183da046c0dd53258f0e402a990c40124fd4c662b985631ac54c4e41086c6a623496c25e530d840a0732984c131069d4c161fa838ca5d30a2414782d69f0719947c142999d6a0a6427e8d4d0d964b9618e8684a5a715e42c78caca4834af441051bf8a2e48ba758c1311d61335e98885831976335c5438cdd0ba619949725189806e0d148bfc52d0d49353627e84a301be034406d831d1a9923b64768538a03b451c37a93309a9b0f3499382a51fce024c24b86850d921bd437d8225203a13840538d4d006d36261ea88329a9b0d1404a82a5054218c46c4927f07aa10048018d510cae35349894d51a5d64c646a88d771b324b4c6ad50038a5a05a48bf4d8983564b7c09186a50d5649043f08d891a6a35246a38d2b047e400c8ce4d89a312463c3a9874f104640148bd8d87047e36226a6d1bf1a9a36446b98d5725a717544194d4da61a15bc41985d11a9946fe9908d669aa34c1441985d11aa1407626982d71e5f016c2324299863a0a62767cf2f1b313ac61028c99a0161e742064299854a3ad425e80251d6200cc0a68439088e111499382a105320b148b78c99044640748df86cb1d9e1a14146828b217e06940ba83f7250546fe84284bca03b138436586cf0d0a42fc35f86a5076e1bc27a5c2a101c648d40f387f724fd326616284bd087200a415080931932038c76784e09e8f16246684f418ba220ca797c5d11b0d3b3e3658685217e0fec378869d24fd3afe1fd933499330a340834299879a3ad425e8eb1088a00a41508fe701260b5c04a80a509aa038c994829903f648d40f3927f065a1a742b688071706195c64293111a61321632b93491a7e2f262bc932497074bac7b691bf268d201e99d93448533125c75a8fe7264e12f40148445087200cc012814d1d620f3416b84d501260a8405280e326520a640fc83d507f60fd452c8b831d7e195c5e48d311b262aec619813120161e2440393231b192f2645b8d291a82306c2e8929d1f3640745504b83990a2e0c69a8abf1b1e35dc6cc8d9b186a04c428b86ad065e402c3c1868f0c4e36525c1c8b71a92) (ReplayFast.packedGroup 6 0x24c471887090d3170435384a509523fa429185b7036e3d2c049896b131a195c1e6809310d221c24b5c657079a024c4b58870931b170435391950dea0f3429185b7036e3d2c1028657131a40642c9858f0af227dc65d91a3180126364c68870916312942e083cd0a46024c45890cf05a6134c29f4447a3be0a6405e8447225602f43538fe92726195c45b93bd25c14efe09391aaa77b081480c93bb8cb2303280cc5c10a4640649805393817a170435391950dea3a82223d12b0b821a9c8ca86f51fd23a849708657116e0cf41e69393077e421422383d5107a48ec84c865919ed4e4e19e82a5203a48ec32c93878af233da983c2051f11469e2e085232127016c695c0570a891f962e887e51072467466bd02d0356469a05eccd71a5634f405e865f166d02f605e8cd71a564c2a7b6c519165d3a26181870b8e161b1a743c401077d396e3318e4f86061a12695c6571a5535f619e83c69a57335c8cc865b017a2cd266bccd70dea3a1c9d58cd71d0e02f49c38d7d1a56424c5824d2ba70e3a1c05e8e89272634ac66b93871d0e02f49c18fe71cb612f42228e4f0b0a3db272dc6f51d8e13f48a38f830f2a1afc18183d5260e396c55f5321849a2bc2743d3871a56335c37a9321165135f637a8d2b07d235f437980bd1d0d4dce37a93729d0f13f425c4d7d8dea0f241f486f307c213f433b8e87097934066be865d1a014ee632b8ac4a6434dcc25c53198cca1ad436d4e87806a0aba66bd38719ae3a1a987c20526013a1e9ca8b291d0e4d3498752338b0a2d52743d34d1d0d3af66d2865f16cd335e05e9387249a34ac9c380bd097213f497f93b5097600cc07080df037611147f38ebd0df63e0c1818cd70c4207ec11f882b0f4219742068c6099af335c98c92330d3a4c8275ecebd1d0d4ede32e8bdaa76b369432e8d18a76300c415753ad855e0efa9c3d387275a02f49c65387a75a02f432b93b1270d4ece19e83c5179206ea9c3d3ab270d4ec637d9386a75f16145a853ada3be196432b858919453a8632b86591a21025e04b8ea0a757171c30c53398dfa4ce425c476383761d8c1e153a98ba61b6a9d3c1b707f616dc34d86f08fe71fcc40f53a58c4e1af635e90f8a7470cbc35e868ea7434774342502787aa409a994cc6b0cbe2bea695cd2b26524e7e9cf93a10cbe34f29d0c65b273f2cd49cec657166d4e6e32d8ae0a7134e249cbc657272d4e269c48ac2a73304bc4d153978cbe29229c8c6572713196c5235329a65234ac9c49391272b368c9c9c65f16c94e462e1939126924c3e2c2930ea723162466c538f864e3a8a9c4cd2b27124e3632b938b8cb62d729c4cd2b26524e2432b85c30c324e1a9c4c6fb0cae4e1e2c2865b16a14e169c0938395be197c5ed431586520c529c0c6570cb62b729a5d34b16714dd635786c6a6b3198c34240b180a602c29a5c24d268b0cbc1a553299a564ca45945259888a496299cc3271f054cde2c28b58a65334ac994531f8ae64c7a99ac65715414cbe9948b289a1b0f2419e83e307812ca6686865f0cba2ca2686cb5b0cc23432994c6590cae196c59253279b1e4c3e32f8b54a3fb014c0555003865e400a695cd2b017a47f4985ccef0cba34f28fec0bd1a564662842c78d0f420f34102840b081a0cb418190850695466632c865719d91fde91987f69a5734ac8fe47f78fee158c2009198a6030f5c992440b8eae1e8410283cd1fbe0efc0d583d522fa102c04a830305a547f605e91fd25c24bae6c7865d1a0d4b8632c86571a0947f605e91fd0b0a49366a68da29a7734ec5614e379c6e323a8fec0bd0b0a477e32c86571a1d44ae32c865718bd421612382ce888f111c80e84b7004608e406880ab05a9407622386309cb704c42c28407186a396c3cd5003848e0d2a7f4c6fb0b7e46527c1c4fd0d093d2e29881b90b6d3b2634e8fe89d8f0fdc36086f09d7b197475e4ebfa03e14e275ecd171d6b16146834e899b463a1e2c28d8e9d0333b432c8d3c9c6f19746304d518ae6162465f4d4d8cba345a69dc65d152934ae37d85bf0c31335e6d185731ac52e0e32c8c5e926f10fc27c84b6925b195c6ab48b78cae196454942998cb2195c5d040bd817a0f3414c84d5241d1d8e0dd912a87c346643784299817a0f849a983cd01261d8c37d8e37232a335c34b83bf26e60a623b1c3cd017a0f844968fe70ec6037c75f84bd088a2f2445b893717061fde69581ef03e61fdc1e24d2b877e0f0c34e81ed0ad9321660b83d71a5d24de6958d471a6a31bc6a48c1d0ba237ca45bc0bd079a1d8c66b83e101be12f421c8033004a05342228fe7092e24dc64288b699af07940f483c2990b0f342708095190a07bc0f983c50d3a15b432b930e990b0f341e181ab19092aa62b98aa8990b195c99c48b7817a0f8406f84bd006600940a688b697930cf41fa83be916f037c25e8445079a3f9c45b81ef03e60f1434e856d261522de1e6892d01be12f421c84451fce0efc1e1869d26ea07b42b688b71ed924de1f0876301be12f40198025029a10e422283cd017a3f9c5e481e903de07cc1e2869d0ada24dc7634bc9879a3afc06f84bd087224b41df83c3067a4dd49a58937916e4caa3b1c3cd017a0f844968fe7126e0f0c1e2832d0d2e0cf41a2919520aa1bd420080cf01c20c4c11284bd059e10e47fa828b051a1d8c96b8bc90cae)) (q (ReplayFast.packedGroup 6 0x151266bc5170b43208440f87e31f36335c2d053e58736425e37e9096a7c7095412e8036a7c30e9c81f538d8d864e329efc65b191d4f765ae865b1b454f6e851850896cb197c32b8b64a7b317e437648bb85b622ea83bc0f920ed4f5e32b8d98a73b197c9ce5219a43214e29eac5190baa16829e9c0c70fba1762907c33d241e45aa94fc32f253d4f4635b85190baa427436f4cf58baa33d29e7c34505f14f3694e900d268932fe2e88cbea3e747cc17c479da0261e741a653cb89f617fa9e4c4fd24b212f29e3c44109014f162b3856909fe180a9e1c0d10c094f062c88cb4a77b13ec25c53b98a561a929dac1ab240d4ece24b917a9f3f06ac7cf45a7878a169c1e0539b8d6a32f27e4c3e91f914e4e27d84b6a71b0e7c817538b8e021e9422b53798d3a1bba9b9c6bf1b294dc69b886610cb22bc29b8cc110cb62b9a398c1670e613e7e28b8f9ea40f145c9035353a6a64b729b0c5850b1216344fa53538b0e162c66953499a72163c65b5347986e160c6024c4d989a31a29a0c6af17c53b5676a8b9517aa160c5d94ed5a6823b542c78b8aa6832e3c2c48bac989b163c6265327983216245ff52dd945a27ec2c18a14a5a7129426c4d1d80ba212a622cd1d25ba4b4c62252eba03e0efa68ecd1d264e4baa68ecd1d1a6e15f465753278ae6162465c52eb99a615c46ae4c459a4a15dc65a4bc38d5a1acc3578c44976f2edc5e685cf17852ede2e985d1176d47b61c486c4a31b0f041e18091203d44ae0478091078542362818fb6a10b164c2bc858f13e1286650c85810b2a32e250cc9f50afa2862810c0d10bfd407e1a18345006d3f261e183c101221a747e450199fce12e49b0856c9d933b246ca501787d2109a800c2ef055d3f2637c83e920020f0c75ec2fb0ddd38de07085fe9b370efc7fb86a49b2b1be41f486f09a03407c2d049378a261a3449b4cbf8ba631d25edc32d06952ca62ea92b295bf14042404937a04215123fbc24721051f9619786dd1bd620da3cac33d07ee0f022b2c79b0819072e15d9344817b02f480c8565039649343fb856509721e540e592eb26e6072c3fb8d0103964ed43fb84b909fa072c24b92ff079a38dc2e8823f1066208c1eb87e5067a30ec32e8c108f2b15940e58b288acb1fdc0e580bd0b9224dc5ed865f15be4de42b28795210924de0e580bd0fee172435389370dea465436a8d9b0dea1afc8a39016926f02f43fb912b039602f475e93950fc2172449b93270af2164c2c7854113f22a2465f812718aa468c1029301180524de29093270af2358c32f8b428f2b4d4c0498795054a3e623fbc0bd0b824d243fb48718402071a3fbc0bd0b821a9c95f80bd039621c42e086a70fee1bd48ca8b288fef072c05e88711b2a49341e689370b82148c7a586a725d615e48d5853f00b210e425b80e101a23f248f682a505aa0b4c3fb8fc706062abc63e86ab1fd136560e58b2910e302f42e085230b6e072c3538d950dea21c48ca86bf1b374c9c99c93949b2b072c05e85230b8216dc9b284a50952024c6ca8d9b09a642348c653398af2163c65f518da72a163c66c865f162d42360db83cd219e42341694d9b916202f26cac5230b824d946cd8d991b1e14fc35686c710421ffc25284a90126112c2698d950c4e18dc32f8247231a2d52582c65f160946361e6908d05a9111e1eb9098853304ac0ff9300839702f480c82990396477a14cc447017a0a64895c5650b921e54842429983964e6c0e580bd05321a9c37a85c9232a4e324c3c5d125390a6632b8447039602f414c85650f2a46341e687e10b9215140938ea11b4e36446488ac5261e30f214cd38b0397261c0e58298930f072c05e86a70b92261c37a91952701261e05e87e1088e44ac0188035097a038406f8987079a0a943b1520f9caa0efa895c0bd088e261c2b285c901264d4c9bc8f99210b463429f4ea1867a4ecc08a83c485f30f141e082f9055d261e9c081cb888e02f40e593390fc31a9c2e492be83971f840e588b68fc3195c4c347958d46149c3ca87e11fbd261e05e89870b92072c3538ea10dea46549c84ea1839629dc22381cb092e2aec9c883cd158e2ad42e8823f103e208c7cd87e5253a0cf45334b83867a48ea0e5c65703951e5635185250a4e4dc41e341cb888e02f40e584b9097613f480c8ea10dea451c3ca8f830d560f54181870b170540662e293489d4310e4222853f0d963e0c1818ea10d5a4b848958fe9840a4d020e5c0bd0d4e125c2e48fe9232a1bec37a856520324634907823f104220ac3f181cb210a144c9178c82a41f35cc9a387e30396144c290859f0baa355a8c6c3cd09a6483a0e5c7850ea217242708545012a049c1a681cb065a06ac7ef517d8d420efa80ccd930b1e337280bc4bd0de20eac92d4fe9817a261c32d8b510b1e2c4a4c6c57d1aad261e2e49348888f02f435385c1257e111a4b5c5c10a4614fc8d58945887224fe02c84629163148c2e0853e90e31bd48c686f0888f195c223938b088e02f42e086570cb62c4c2c7934916a121a62be8b3e888f21a422384a5095202f42e086a71fd2148c2db81b703563d2c2b288710cae3242438c9452772024c32b8205079a261c867893f05a60d0c04a83bf22fa0f543aa901690d3111c25284a9017a170429185b7036e3d2c2b288b110d20f3432b887091c70cf41f983be90e3) (q (ReplayFast.packedGroup 6 0x1072a43c0f90a1542f602f90bc8f0303e4183850b0f9a1e02a2bc03b021a06f407781b128ae01d2a42c1e10a9e510293ec4f324f9520e273855324f95206276843508dd51fe08681d1036143ce30681d721e51cce08d92ca883300ec39944118832104436a547d8862121429b8454a8f719bc3284ed18b823b4295ac5931095422e078807691af1bd4378441f8d4e4afa06dc0db120a4da42c788d7120a4da42bc841f120a4da42c786c30d7e472c2e6891d1be623024a5c4970c9d240632584b690a724142bc841e883704c480540db81b6106c20fc05d11f9106e482857926d108260778209211601d206dd3690d36036c20d841f109b172429f441f81b61afc02e891d120a1a4447b866111020f4437e92ff0daa198c2e093030ba2240220dc691256a01742e4890d0cbe4c6c44040db920a036c20d806900ce009c00e884d029a107c0d2484d8b0a213220fc585074e213220dc9050b26036e06d86bf01ae472c3018905129651ec20d858710a5106e8e586910d3a01a403381a1034a105420d841f078216ac36a547b804e00740a6547980d601a43508699071d51de093902a920b017448254758b821b52a38c6f524c9461e1e69186a8d3462c154917ca88f0f4c19a839906b54a36273928ca5a30b84968537182f24dc280bc6f9202d4fd637a93f4a80f0f3ca034e27879a389a754c0eb1d51508e1e59446a4af044c92b53a18b8a4922952c06325494176030905c919f01844674c7f8c7231fc0bd537183a651028e7c491007e01d2409c17f251a122c7e78813002e00148e752ad810e4ab22b2c04d20350c7e15e91f70ac90c4618f831101c54c862e286229fdf313c39f4c2780b23fbc0a3498187a62602465cc471806232c2be8589184e30742e292089d7b0f4c36a4b7380b211824b9c5ef0c3d233637782fb1d7a0f0c09081ba91972dcc37b88cd11964c8460e89730bde4dc4377947123254dc64b985ed0dee233446586eb274125ce4b99246a64325cc37b86190bda2dcc37b88cd11964c849d086eea64325cc2f185ed0bde1a9c37b88cb0cee45dca11919526e12dce62386bf16e651a2620c21923252dce6208b730d36311c35f8c271eee05042c089dc9883311c4b9869b0d223104a3a937510421e1499081271eed4c869908c3aa8eb1bdc8ca5191a3221b1aa39c6f70da9464e33a919292e7171460e861512e651cc8a386bf184e15cc62349738c2a171460e89730dee233446586f3188e16344ee8213043219d407154738c2a171460e8973119a232c0f480e328e308644ee858d188d51be14582d692e71bdca3782f312e551be37b86770de551b637b894287e30bd48ec43ef87e20fbc071546b843a10a280bc3c9202d51a660e8573184d519e7a38cb30b1e34d2a32c5d12029518e046809309bd518604780930b75517e0b48569287e159aa2ec169071d45fe9a9917ea8b71a6c34e8124815b03ec056545984de0912a2bc7470e1d504e3569412a8ab145c29c53478d86059c2b44bfb97f64d1aa29c33d2771506619e902ea7731b0c9dc46bb8d765062a28cb4f0d09513e978805d0b0a2412a25c67328961a12914c6730ca115b67ea86030ad93dbe047809107893d3e7b792291e9d510e0499442a89b07dc1e05239a6a648e20a7c5cd029d48e62949238a1c7438c2dc544b85de0bd4328544983da05ba889c0452225511e19b835aa88b07b408d816ca88710e401b544182160562993c44509692fee993858f17f51e1e3c3834aa7f303349fc54138d76504aa1fc4ff1fa90db635c836ca87b1554956543b8ad63112a1cc335247150de25484d89f8b3f141c4543597de17445f848c5918a385a25ccf8309712fee5fd8bff0b0a3012842c437285d28668428a18a867047c352517f8d8645faa18cb110b0a2c2aa17c339067600da9a9c33f26a550b658c8b570b062ce2a14c1f5034d4f0606f8fd4969f033c068867c968f2d645a785cf168d4d4e1a08036995f4d4c4f78593195d4d4e2c6858513e9418e0319062a5bb4d4c96e93c11a6d4d26361852d06821a926cecd9d28524d22a15c167234615ac2958fd4a05f1b0c8175347a68e307a626cc4d18ae31c42c18c8c989b31342c4858518a136766738d4b0b063672a14c5890b0a3352394c0650e5120e664385d119191e4e3c98838a84f045c08c86a4a84b08c43b954198d5e35b29a0c6c7047e4d02981d303256544a61f29128a82f5064a0b858b0aea3302251c4a31f75508e26e84a3a2de128c7e15421939216545c5541fa83e16242c689b0a83f2c2c2ca89b49427284c2c4858d13f1284e6598595142528362c4859514195076a0e8b0d0b2a26daa0ec57d0b0226c26a8cd51196615f4691541b869214e2a0ccd25142a15fc65a541793f615c451054158ad244dc2b15321869a0d3c19793209ca70ae472954138d6a35aaa08c0cf019a1002a07c26f071d5036595824d174d502e2609276a81310dc23e5407874240faa02d3e306b1500e1eb8406a7ef114c9fb540187d244ea9ffcb99089e2e2a9fec279071d4fee3de87c4a13b1adc2ea8519213a1b6a9fcc0d10c0d4fde2288ca8a7eb0fe433b86eea7e717b43794f6d8a2e3db29f8c65f16993af61fc8ebd077d4fbe32e8b20a7db19745ce5019a77a4062596c65d16594fae37e8ffb08594fa62ea8b3c8b4317542d053e788b6) (ReplayFast.packedGroup 6 0x56ae0798076ab5339a4ad3c28f1cd5569607c850eab470dec73555a1a78e39c2222c4fb0889567e1bb8e6a90930224424559d9cce566e1dd8e5eab33564cac755978c7213d4839876908e2565600c817aab2703e4175848b24f156462738e74ab1f379c144c2891cd5431672e91cd2189563625f958d1cda076c0ef8e5f0e663972ac6c4fb016e030437590cd0c7e192c2858e6722961f12ac5c2b31cd54a2e73482e101f2122c93c91c59cca459e13f8e6aa0db122473a4c7f9cd61df60cb848d1bcd105618086eb2ace4332159c1cf056639848788195023605cc72f81dd03b639dc736841520da4714a0842b383a2075c0ea8e5f1cee39b4a2291ad02ee065c2a4855d1bce39c424682b320e6422494542b38776399c3ba877d18fe399413b827b1cc639a4117829b85660a6a63fd1ad0aba0eec7338e71288a065c6f3848d0a9205dc63f8e792182100c209830b1cd131fe63f91ef0012459aa8fc17b1ce14d8614a8e6aa5bb1bd4a8f520f8d821bd41fb83cb0dde19bc9074cafa5ba283e65793610b2a163c5075589ab1226f43308a04965b197c59655898cbe19744d955838b1a164c69854e1a6ea1fccac14eaba9c23aaaac3c5570ab608f2ac2ce1703063b82ac1c6270c793a960c1818903163a92ab5c3cd2ad5527e32e8b2aa93b5274a4f55818ac21a92abfc165034947468e8957f148204bc51c557f825604b456a51d1936a268409889ac82d705ac91b50fd8dea53e2769d1d11d9925264a48ed3098e39d24a4c4cb098239ca45cc0f321fa52aa439c873129204c445c557d83a6154c0ad557b89ce1844244850ea40b039c902557980a20532abbc4c12956190c3e287bd093955d602c814ca9571304a555559aab20b52ab9c0f3092a143c85c8074aae3428c285556f8f66233cab6c01708dd55ae7ef81ef077d55a610986208c3b084c30e55678d42192472b5565863a558e1238e26aac3180c06a80e2aabf14dc24289eea7371adc9cd45a98cbe197458444d189a216a4a6a529f8d664a7aaaec0930122023c1e183c70da61a8c2dd555b8056007c0a25559803e00b4aac5543882a550a75cceb92539556618e8260a1c71a7caa640d581aa034c049808f21c5555e04680910d9a0b52aaac33d1edd554e048808f1d5b0cf47ef4e8f9d1e3ab2aa8c6050b7e16eaaa7c091011e0fdc6be554d8126024432a554b837e082aaa4c7b929cd551e1e89182aa8b024404783cd0785550e048808f07920f0a8d0c091011e0f2c8d05541879a0b0c17983c503de038aa9fc03703724632a9ec2a9079a389c199c2d501fe02aa094c33302520d326f5c7ff1bd61a2c31b553b882a4302a9cc6b320ca4d12a9bc7af0fad40968129480aa6b19745044de3892612546f15533a0f61ceaa98c0a505ad54be3d787a4aa5b189c9d1516d81da5204262916caa57077ca2051cf81e6473aa94c4c524ed549e10d93e08d9f1b3c36482130bd61872a92c6cf0d92179c30c52298d2648a29ffc6a70d524ffc5d755238d664642a90c1a1052a068a8a3c5f9228d547e8c98684aa3b123493c551b9a7e4bec6c855199a6e04c456055178cae351aa89d513196954564f78b8b02562a02855c04f2155544e0988a8aaa231974654550f954a04bc52d550d8cba304aa85c65d174d54260a881a4aa0f163450d55058432188aa3ec04728f9540e1d090969d9307ac0f28ec8aa030ef42d88d9a888b11142d784bca9ff0fa421254fd854a3f7a885c023221553ee0808220a2ff45fc01b43f18a060fc2a7cc6bf0bf61bc2a26c1f1289953de2949326a9eb0cc41a6420d8c1e0832a79c05f01e20b6c06350db8a460cf40dc90daa9e314849a354758d4e51d2959c5d1256549c62df81ba88af10cc24e927108ad02b602480aca34714848d154ef92be1714a75c0590a7d486e28c921aa9c70aa41e183bf0d4204849658654a9c353aca7094e2a9db045408c85b6a2870e5c8a154eb8386538a93cc4f524f153a60738076a9cf075407b872ea9cb17242a34eb9a5263e22756ce711d7206fc75654e39d1a06f473f4c7f846213d463f54e183823c02128c0430572094475454df807a01d294cc18b253153760178462813300e404c54db821e0562a6cd4270289535e27d85b324cd535627d9266a9a7166c0dd54d1887a118aa67c5530b2d533621a84ed08e1532e01c8074873b257c37f85c5035218740d08541073a07d4a64c11f02e9531601094c4a98f07d40b94e7d8112021c73e54c58066118a852c1d3214a055aa61c1791cd53dee7b083671ef553063d6872295072a3454285d11505443607b910ca893046ca244fe180963f82a5fd17908e252f6009851f8032147a893c489224d52ee21c93928cdb13dc33654b987a20c6416754b7989e0a5a28dc73d0036146ca2054b587a252ce1d39096a96312b48b954af8b7e178c2db41718322044c0b850318b8240c2a56c167034d41be078906f00ed52ae272850aa953016c13054a7a85e00dc09b835aa94b0f2c1af54a389f612d2a50c6a30d3a159aa4ed49d137616144da549f96722d5c2c389bea93b164c2c68b32a9373e0c338864ea9331b4c2a0548f879e523aa4bc66325fd52561d082591f99524e2968568a9230e54811548f872a450aa46c3d106421bf4214548b80b6510aa44c59d1e1949368ef864f24991076110821f0b8e))))) (q (q (q (ReplayFast.packedGroup 6 0xb0601982e321b25734738851f0236397c043801b03b604947328063023a047c3ee872f0f821cb43bb83d5006210d425082c11cce08c4967865b0ee51286031815d1b7e18fc250859b222e1a943248848a22f1b942af8606a1b30b8c28f811b1cbe04947328033023a047c3ee866d0e96042473b80c51cbe23cc56fc4bd096e170c2db48f380c618fc3258849a84a399a3eecdbf0fba39dc27984ef1ce239cc56f90d92b011f76ae695911ce119b6171851f0236397c0ed81251cca018c043801b0066031c3368e771cea139c2728e711ce61df62ae84788cdb13cc9368e7085c70b8c28fc2cb1ce90b8e73c811b1cbe076c0928e6500c6021c00d88cf018e41d43ee907305c615243368e710c72147c23a466d8a92046c72f81db0aba39dc36c91e11ce90b8e08d8e5f010e006c0ed81251cca018c467872d0fde00cc3be8e7705c618e423e8e7085c71b6400d866d0c7e0b8a3bec8cf0066412c7388e6b024a399431c80630236397c043801b03b641d484490731092531c0bb81970efa55f46f34849824a399431c811b1cbe021c00d81db11e50b8e08d8e5f03b60f540928e65023a006c01882c11cce233c42442c1a4fe0aba092d5a3006209ca00dc2d90062006c139801b04f639a416f959e818b498c73940bba4fe39541e3401b85b2009c015803102ba399416e82e31cd2399c00d80bb219e0aba05dce6505c6399c1748e6d077600cc01580270042407c00d82eb1cf200c40ae8dbf0c9202ec73b80bf0a5a46242af8124817f1bacaa885310c0d02ee73282e31cce0bac73c864b1ce618fc1748e6d0776397c16e8e690056006c01391dd1cc239d406280c1021200cc307859d24c61d343e087f10942176421a854915be39c200dce6505d639e427e8e730a0239c421a85031cee009c1718e6705ba39a41748e6d018a02fc05d810900660084015901f07760eb472f859d24c61d243a687c1094218fc1608e63045a006c01e95a6a1b313f432391eaa1a303040f182b306f239b2852d0b92b493ea630584e92ae53e9e0eb8fa8919f13ac73a482589d60bb483a426581de062c03a41ed919e11ba0aed5dd02ba073e24a8e7482bb39d4165815d09d239dc0e7915b1bcd073e8b38e651cea05742748e7703ee39b40fa8e5d06ce07ac73081f123760b2c308818121b242920aece750596073c7d38e6102ba39b40f981ef03ee39748dd8e770302153c0ac87430f9a20920aece75059609948688de702ba3e9c73091671cca018c0e782e9018e1d7c0f68e5d03ea39dc30790d92bbe083a86cc4052b5107b68b38e651cea0b2c0ae81cf05d243620aece750596459c73280870176397c0f681ef03e239747368e770a9e0572868cfa71cc239d416591671cca43440438003001e397c0f681ef1cba39b40bf911722b143467d38e611cea0b2c13291671cca073c8ad90d11cee0ba473695eb216257a638b95db8f9a4b327d3ce75059609948b38e65039e4d840f281e91bce397c736808705d24342165c0f32bb90996aee82cb22ce399417482651cda57acaf68fa685970b2c73880df2bb6180473755db807e576aabec075001211c265cc48322490b2e73a82cb1cba079c73081f51cee183c31095df091215344fa81651971206e14a94c2859739d427391671cca154c1658e6126c207940f48de71cbe39b4079881a859739d407b82cb0e861f34abd42cb8302459c732957d059657a2ad3d5a71bcd57be1438e62abdb411c85855eb83d207cc730817f1cb9576eaed91671cca018c0e79057010e397c0f681ef2bd5456e8b38e65039e07d40fb81eb1cba456c73655eba18a39b2af4c3671cd9456e8ad8e60abcf47346f355e581e25772af1cf971ccd0b2e0e781f303de07dc72e91bb059639daaf0c2e106153e9e0f481f303de39847d38e5cab3f567c73655dfabb657769b08de6abb747340c581e71cc157662aa84729f4f3e9c72f427b84f639aaaebc0f3217957560f98174a1bb041486e55d389ca10cc24e426d9cd20a44735415d83be01841b3815d20ea421c3b4801504d90576007801102b957466718d990b06351aa19c11d2865573e73a84e509ce13a42758e731ce239dc73c843f2b9b157456f55cb9b7e139427384e91ce639c473b958708f1104e20990c0ab9305dc0bf95c782da3972ae2c5491cc20684308855d1cee13a40eb85da85370b6c14d52438a92155492155b3ab66379aae1c03105fa567c1394fa989d23ea2ae0c18b216155460fb86eb0c96554430355bf9cd609dc73142898512398aadec0670206038a8f3ce770a9a39dc63f87af2b6a05dc072846f00260024735807506f60de48448e6523ce39b2addc1d505be1eeaadcc08905ca41d2adbc1951cd556d673a816709ce139473884791ce556c6735837b1cc946de83891b6a1db07d40b7503d845a0b74273806501f2140c27e8e771ce6022c81e8e6103ae41d483984892b6140f604584e700ca122481e87b720e640ec83a826703c207741b18e5d21da397aad9c4891cd203e401e80770e1a1ebc9458e790a0613f473b8e732b631534a4055af82020dc46f395ad891200f4ad5524382ea397281ec43509da5204238903d1cf218e41408e64a07b1524ad685531cba079c0808193289205cc9218e5f06c60bd418082fb05fe39a47368e671cca39d407c8231207956b6281854d1ced) (ReplayFast.packedGroup 6 0xcca40846f1ce600642d9958d0969047e73a87671ce20494732851f00364d8408f4125816e39743b38e710aa64d846f3828f05e239a4af280b71cba0bf473681df05ee399c044801b02490a3e05b8e5d00360424018851f05120a3c73c826b04e60d8c84381df2b8639b2147ce750502379c3b38e7104f64a2a144c7671ce202dc2a98e5c82f70bf413940c5a38a147c3b38e7102f639e431c80b71cba07842aa801b018905ee0bd8e69016e39740f087671ce2155400d810902ba147c13587b3210e0a240bb83671cc239b420b914e84d702fc72f803304d50a260bd8e690a3e02dc72e81e10ece39c42aa801b02121ecc0bf94c3051e379a0bdd5dd2bca02dc72e81e10ece39c42aa80bf1cbe006c01980c50c7239e40bd826b8112022c7338e7309fa192c0dc84bc82f702dc72e801b03c21d9c7388555024b04248e687b2818b45e4a5e8474817f02fc0bd8e7922ce399405b8e5d03b2021c3b38e7100360424013802b02ba0bd428f80c501c656f40828de71cc239d40bf84e71cd650f482e8e7706c60d9c2098e6c818b05ec73c80b71cba076404387671ce2018400d84e309fa140c3978e731cee39d43dc80c4817f05ec73c80b71cba076404387671ce2018400d8e692bca1f7439787b9017e13f42818e731cee39d4062c4350aaa122423740bf9cd2579405b8e5d03b2006c04380610fba1cbc3f8872720be459c732826b1cd60d9c7368363024a05ec73c81ab28b600cc0108027005605746df80bf1cee0314733828922ce399411887671ce202dc72e855503b2006c01986d70bba166c2ce8e73097a18fc14f40c58ece39c405b8e5d1b7e05740d5945b02f639e4734812504d60d8c8b38e6506ce39b473580bf1cee1554015802701c657940ec801b010e01843ee872f0fe21c9c3a381090066031436b85dd0b361674739864b097903165a7864b018902fe015802701c600cc010803124d6430420a840f203e462405f83c48fbb02dc72e91671cca09ac1b38e6d06c639a4092817b1cf206ac3b38e7100660084013802b02ba138c27984ed01c639dc73986eb24d6192c144d01f1cad09ae3b38e712b2239a4af287dc824b57940bd8e7922ce399405b81ab28b639740ec87671ce2006c084803302ba038418082fb1cda399c1b381250fba06cc27984ed0b3639dc73984bd0cf6524c303417b8a3e1d9c73884f522ce399431c80b71cba0764043806100361cb4397903b0f7209ac4798e69051205ec6f38019000e11d40aa905691e702dc72e91671cca39ac3b38e7109ea076400d808700c21cb481d8639050649ec731426b8ece39c427a80b71cba076400d808722ce399431c826a90931bac9fc47dd8ece39c405b8e5d010e0764084801b0aa6421a3b3c0330ece3f52285c03f059622e42858e73097e49523bdd5ed02b11dce1dd8e668ecf02dc72e801b0212138c27f84f91cee39cc73a81e101160b2c3b382ef0f651d9e05b8e5d09fe153c73b466dabca42c223dc47b00ed1286845847b800e099a177d3612bcd0b8e13d8e64858313fc27c8e770b3a39ca159c27309020d8c2a49260824b1d243b48231018f0d9c13340b7818e02dc73c82fb0602046c08e83c6816f02dc3b380c7024a39a41788e6505de399c11882b32a3d02de08d8e5f018e049473482ef1cce0bc47328231016e038400d81090066417c3a3829f036618fc321859b097a39ca092c125056639c2092c1251cca4d846f3805f0236397c06382fd1cda579405b80cf010e006c0ae84f50e5a1dfc1608403080a398486b8e6a85835794af04125abca02dc06380e10236397c0438033024a39dc27b82c11bce0a247ea8e708513579431c928705110b0605b80630236397c043801b20ea41cc396903b02ba0acc738863902f609ac00c800706c611d482b854902ee05ca159c0c701c211ea092c8cf2bca577405b80630236397c043801b20ea031c0708033220239c42469596816f031c07080cf0236397c00d8033004e00ac05b81dd03b639dc7368fbf26c20bf473c8de71cca4404a8e8e70818f0acc063847b1ce1031e0638e790056009c0ae82b301c603940928e650236397c00d863909ea0b0473081d109410b06072936106e2047e24492791bcd031e0ae82c11cda0494732811b023e047400d8dbf018e19b431f82e30d4a1924ab38e6706c608c481b914b0ecd0b8e06382b31b7e057408d811d023e0b04736866d0ee639cc015802701c6039472f801b02120e1c171840108063fec734830b0ef61d1c9318e770abe02fa3b9c6470c960b8c352466d818e0acc16090cd1cd9128683694be818f00ac013815d0566038c07282c11cda049473280630236397c043811f023a006c08480331b7e1b9c37586a51cee07742508e7309de031c3a592628943191c56f447186f239aa171c6e7070e395a159c51f09c60b04736801b05c639ac1bc82b285c7138c0928e6500c6046c72f80870036031c39690750e9640ec83982e31cf2128427c8e711cea18e4aca84e3091211c2250c11b1cbe021c00d84e3024a399403180c70e960b8c73c907520e6042473992631cee13fc7388639086a41b423842e382121282160c11b1cbe0424171866d0e960b04250c50309fa031473b42c18cda1d2c171851f0236397c0ed81251cca047c08e810900661f7486c82c11ce623cc7e1859b0365)) (q (ReplayFast.packedGroup 6 0x669b08de7039e065400c8e710aba39dc9b08de71cd2031473280b701ca0a3c3e38e7509d2182c2874019832a1524092870d0f5e41b473480c51cca0b749b080b720a6006c73a810709ce11bc00c826706c643c47354125a6c2379c05b80e500360574092816d02ee31fc8584125a6c2379c73480c51cca06542a480b701ca032c064801b1b7e0d8c36181b31cee156424682f100ee42c4731803f024a3f1c8db8e6e83670b749b08de7016e13cc0d981d71cc20dc4244837b094200248a6876e836702dc07293611bce017c73a848b0365031600d815d018a568c0b641b3a18e000c1bd40c582ee39a405b80e526c2379c73582771cc603148574195803605740ba95b1046206cc738801b02ba05d40b78177016e039406893611bce098c13586391cf239d4083848b04320654858870d23ce181437586c122d509ae1188e6905ba4d846f381b31ce2006c0ae817502de56d405b80e518fe1c0a118c01b02ba05d411884711cd908c605b801b02ba05d40b7817706c603949b08de70462399417490452bdd08c600d815d2b4605d20d9c01b02ba05d40b780b701a24d846df81b31cd204140d4837f06ea4f1a0d9d361003605740b780b7060656dc08340b784da57941448e71016e06cc11884ff081e39da118ce75051239c49b08de70c0209aa0d9ce75016e0a24738806d04da459c73282dd26c2379caf2801b02ba08c47338091036639bc01f8491082a42f438687150116004482987eb0efe39cc23c826709f20d8c8de80e31cda0bec1b38e791cd63974968816d21e20f5cae241b3816e0a24738826d22ce399416e93611bce579402f8437036641d41448e71011639cc27c860083670a247388fd50ed20a24738847d26c2379c02f826d2bca02dc8b38e6505ba0a2473884f91ce6022c393874709fe39dc8f487790616100c07082311cce05742a4829f1cda11d436b840106c60eec1338e5f002a0b040d944758a9209b48b38e6505ba57949b08de700be02dc1448e7109f239cc045872f0fe239d427f91e11ced0a7e13691671cca0b74af293611bce017c05b82891ce213e4739808b0e5e1fc427f8e771cea140473c86d923c108c673a80b7051239c413691671cca0b749b08de72bca017c044823123e241d43bb9089082a39bc21b883124da39cc73c8643053d105601f84912b55049600d815d02ee05b41ba8e6a816f0a2473880b71cf213c409240b7882a39dc13691671cca0b74af293611bce11d408f8e6d051239c403680b71f7d11d61448e710036057428f847502dd147e1448e7100360574ada817508eb157473b841589d239d20a9c363003605740bb81532b8d0a2673a846b04da459c73282dd26c2379caf2815d2b260a2424584e71cf21054733809105f6038c0348e5d08ea210402f87bb20ea42f4863870d0ed2001c858815504cd11d60ef851f1cd910568b38e6526c2379c13682dd0916564c73c846b051208c420a8e6d060211d428f8e5d227a023c72f81dd1cee1bac866828f0c7e1dd414f451f803605746df81d903c2397c73b867f075e1b5423dc5ab037511d68b38e650462022427393611bce122c13682dd2bca017c00d815d0f7641d4863870d0ed21524858826702ee055423a4415a2ce3994118808909ce4d846f3848b04da0b74af2805f0036057420a87bb20ea431c38687690a9242c4133817706ce11d60b78e5c882b139c9b08de7091609b48b38e6505ba579400d815d03be397420a82670ede414c386908b216200240bb816f0a92453220ac1df1cba09b48b38e6505ba57941b1958a881f39ac86881e11cb90dee24595aa85fb572473042f780da038c0178fd485970b8483a42b389ce074c0c084890aa60acc009956e8567060424481d30aa607b2144ce711cca0a2473182b31cf2564caee428985ba019416584e300360574acc8e7909fa140c7398e77011610d424482890e5a1eec83a903b0e1a41cc237924306c611ecac74289803605740f08e5d26c215346f394810f6e1ee481d8717216211ec0bb828885670c0c81e95b282b709ec24a84ff00d6017c0ae8dbf1cd20dec240855d2b0e39748e6866d0e1a422439c82f70566397c047815b01c50bde16582fd05ee0bfc7368e671cf2077c044882486f710dc737803f087e39cc24a88b882b7103c00d815d1cd239ac0628177239a0dec0b640c584ee398c38a877f0e1a1dc400d84151cda056c72e837b101a03140ea8e6082b71c343b884151cda09dc73187150efe1ce40688dbf03be03141b1837d06e6056c2a485532b41031607280cf018a09cc7cb95cb1cce0dc48618e60882b033c13b8e6306ee09cc7cb822b0536399a207d5bf05e300f40728076851f0b74af2801b02ba42243b490b1094205dc8e6828986c605b2135ce6f007e125445c8125906239ca08fce5d03be4312062c05f1f2e38ac7338e6301120b9401e9056817f4aec73240b7803600b400f802f012639cc276926f1ce1006e3b38e712b2239d408f8e7904d6147c14487671ce202dc72e801b021202fc73081d310261ecc40d8de6817f047c73c826b018a39dc28f8289024a39943b38e71016e3974030801b004e00ac9b083f10912379c73490c7017e1edc3dc903b0e2e12840a990b0817f1d9c7388489023e39e40628e7726c2379c05b8e5d00360184144851f04d6431c28180bf1cbe) (q (ReplayFast.packedGroup 6 0x51220ec10508391ede3579082884f1be4213842507e21bba3b9c06d21091dbe72584c51c911db604a82b51e9d1da60118031028d1d9e02c911c8e9703f4057474780aa44723a0c6ff24791836279860d0a9a11bca9b859682e305c40c8905129f205b239ac187221a410c884471f89de471a388c37b09ce4a9a069c0c901a60892381c26f205d1b6608c935a8cdb42fc86683be8c87197432c8da48bbb0f44a3a45db822a07940dd45ab81fa168602880aa8a3f19bc285c6bf0dea1bba25ec6610cba2d2a250c65505aa13f49344475895a44ca238c62f02b511b615483cd05a910ae37d8fa088271bec4a1440f84b64d5a1efc66f0ddd0e569a2900d26a90dfe0b1833d26090dd6339912286e711746fe4371879e466a1aec3cf291e015ca484301866a0e6409e835c85fb0cd41cc902e85971abc35682cb1b090bc61e9825922850bbe1e78335291e0e5484d842485d7138426e843909790b8e10c862085971abc6ba86af0d6630bc3588d4f058317a437b8ec6853f00cc01281448537024c27d91d6851f07c49e5428985123a9c0c48e008513060c0be8df88507194425e427ba9a2193a136c6f7229254140714269a5325612133c5c304bf1aa475e42338a321682118c4b30c9d08b639a8132839f197c5ac41b383ee18120cac2a90ca9057601b862f055a056e256865482a7097c0a1835e824b1b2c26c411f83ca02fca1140c789d2078c3dd40c58602476a05fc115037502de07a82ca80e313a407684c50b3a06c43a6874b0f821c7c24d80090135006e07b9140802b0f3ca484011a38a39ac00882dd052239a2008c011016e03949b08de7002a01c405f837109d213ac00d8e771cf2399408f8e6b2a7639b205fd361017e041c05b40bf80e2005406180111cba02dc07293611bce04144678e751cc239e4274801b02fe39dc7328e6b08264aec7364071802a0d8c0388e650186004472e80b701ca4d846f391cd0ed901c673a801bab2239c49b08de709d2056c73b4019866e529200ac019018a04943868771002239740ec8e5f002a006c73280bf00e239a41dd8e672b7e08bc14d40c5802a006c73280bf0022397405b80e526c2379c02f9057000a00f482e8e6306c606ca00dd3611bce006c731822d016e039400a80c70e1a414c13381530ee20314734829b1cce09a40088e5d017e0eec95281d91cbd054e00d8e63045a031c386905304ce005405b80e526c2379c02f8153017e1eea063c01b1cc64d846f3803d002202dc07291cd00e5006e00893611bce473405b80e5018a39a400d84030e2202dc07293611bce01cc0928003018d006e0628e69002a004472e80b726c2379c05f80c703b207840e98e5f1cee39841b881250e1a1c5c82987cd003639c4ac98e7921820d8c81b8772803702dc0088e5d03a639841b881e11cee076472f80d1019603249b08de7003636fc8b4815d032a142c737419580b610dc01b8fc70ab6440a0aec0b7002239740e98e6106e24d8424a8de6824b02dc0088e5d03a639841b880e526c2379c24a90b0818f031473480111cba02dc07280d126c2379c02f87bb20ea415c831870d0ed2001c2a490b104d211b423f8e70818b005403880bf8112021cace40718022397405b81051cc2074c73a80e526c2379c02f87bb0e1a031200ac0111cba02dc07293611bce39b40ef80151cd20414730817f02ba02fa00ac0b701ca4d846f3805f0022397473681df032a41d43b4873d0f761c3409280d1039e39bc0ae8e6506ce4aec25080c71cea01c400a837b24a639c42a4910282bb04949b08de702ba00f473181b3846602dc067827282bb04940088e5d1cda077c9b08de700be02dc07281950f761c340e78e6f0036057482b95c91cc239ac13b81b31cc5073e9b08de7007e02dc07293611bce006c0ae841500e60dc417e4195802239b405b80e526c2379c0ca811f1cc9065609280892bc5049673681251cca06540e78e6f00360224733823b011639cc05b80cb2916398c0078363002239740ef80e526c2379c8e68156836702dc06881b282af055c82390ae839f0654007800306c6004472e81df016e03949b08de7039e39a40828e751cc212440bf91ff00e9073e0ca800f06c6004472e81df016e4d846f381cf06e239840bf81570e8210ac1ef41cf86060d8c0088e5d016e03949b08de70922041c0e7873902ae05dc11887150e2e1dfc3e695a506161824201822284634d8420a8de6839f4d846f3870d082906560088e5d03be02dc07293611bce017c3dd870d1cea065420a8e6e832b004472e81df26c2379c02f80b701ca1eec38680d10196032400d8dbf04f6041c735837306fa065473181b3ab5e18047384195846646da092c0111cba39b40ef80b701ca4d846f392bb00330bbc008c0b726c2379c00c81051cc2062c00c82311cca004417581b2802308c4732812520a6073c1b190371cce02dc00c81950d86573c0828e6101ca4d846f3805f208a099c731801105061eec8b581d12b3509ae30785da8463568c0e7c01905c6057400d816d024a1fac05b8019020a398473a81950a92039406793611bce073c738855d035239dc0eb91e10dae0e9c141840100f6398c73683d907ae41120e7c1250f5e006473a81950a924d846f3848b23de06ce3408e78824b1c3405b8019020a398473a80e526c2379c062c4952b81) (ReplayFast.packedGroup 6 0x4d9c034806706ca0f541b381551a3a40240d281a7113a049c0fd932486cf0174460936726d201b4035806900ce3bc47008ee70b02153468e8ef5201206940d390c1113a049c0fd8ef31dee564c64c436580ba23f49b4806d00d601a41b3891d1de23b9c1b2854b133a244a48ec06d00d6154c7bd436780d23be42a98eec81b30174460936926ce37d448e83d7222e472a014d36900ba230406c80d700d601a4014801d0a6a11947af8eef06ce3de4200944f256223e647c85890afa24ca47cc8fd0ae623e277cc06d00d601a47bd8ef8a577171430c52b18bd2472a957d2b10d3e4692952c3cb085531fe15683c492a7148c0914773877a1a92213c3c907d244ac63f43ef87de109a192c3a706490cee0a083a306e2468419d437180ce01a40d2433b82820dc44a986a30a86016c3b983a306761a741e7902325494a9e66c865b16254a969f09097042e0a340d295d50ac63efc9c7529b8cba342294cc66307294a2e1ff90fc9d770fdc1ef4e91898a203a5dccbb9038206fc75d4bb9802206f4748442188423bea5dbcbb717722f12943d1d728593a166bf85d11b2107b6ab7801303d916be042808b1d0913d62d784fb264d11ce27a8472a4fb0f341df527b89ca131428490a3013949e62e28546a4df3e642a2517fa77245fa931d0630a85498619a8399071914c6298852f006d472602081c123914956275850ea4a7188c0f58618a487135c8b8523d832a13f48c55223814a47c28ffc62f054e19423bdc1830ef547c61e682a905a547be0dd83c6920313f448051c38122470a834c08720d147ae2a78e6897732f5c2ea8bb8a3d317442e78cc2a3cf18b43179062a25b1a9c89651e187d2476e1e483bea18b02f44744fb9a18a3ee28ebc5890b0a2c428e6c57d0b122cba233c04f08cd0e0e1c1817aa1c7438ca3051c789d64d0a8e2d01f0b4d3f467e88e6880e700ec077818500e546ee04482db20e9466e2a48a1919a615ec4fd518389ba03fc70951799432288466085911ab9384e26e8e1309b1459e8b38d0f22d319845ae51678cbe527a5b2cb6527b9456e153862f28b1456632b8acaa29f19bc376514d8d6a174436f514b8cba340a175c6d305d5451ea7891f9234526660b3839f1331419e0e682df0ecb3aa48338764a283148445a94f120c610dc29f5131a6a600dc317923aa247007ca6e51018da61b3430c86230b9a440288bc5cd106544060fd8eb8a1b301744608eb9123905ae2f5816aa1af1024850d0a1047d3a9601581449bef07fc7528df6a1a300cc012814c9e2b007401380671e29431e165902aa18b50fc96050c38bce1802857c65717253c560a681a49e17094c12d80369a03148449441c7838e1d4c3a78ffd200a340277fceff2a1e04b40958bb29dff28544d5813113a53b6635794e09c1b3c5477f8f0b1db22044706509baa36195cae8508b9452195c51550878cae3462842cd0b0b0a33ca83bcbcf14ae08145c04c8ba5aa322a174c5df26990b9617482e51eb1036e06d929a935326a46458abf03fe28aa267c4cf039941b608e95d4a0c704e409f80369aef35cc32b8d769cdb07447364a7d8d6a29f23eec1d10fb905c60898170a0bb13ccaec42b381ee0aca82bc0f72af5414e35b93a8a0a30f34a715047811253ca1cec21b073941162759486a08713b4957503d8982574a2eec6fd0bb932e62738cb887bf1bd41ef415387a6054a81dc5c927cd3f860c78fe0847308e4a54503781ce532a80dc03929d140360be94849f93153493e4fc5837a51fa7d0c6d7282523a62e088e89f231afc8a34e7d810a39f27aac52129dd23361fc88cc8acb019c2b24f4f89d641da4cec6af133901ee0c5807a9dc7170ca1b4ebd8d5250e235dc6ad0d7527c64f894169d4f0f247e44e798b864b4a73bc5f7274d25464a894409ceb11e426e4e7381fa45c2738c0fd01550a3e2d9828e9cdf015c80d4e6d81d2552a735c145029201644584e6983b2536a04cc2b50131399e02a843909a6118a732c0eb258911ee0f8811508f539462d98fc29c970bec32591849c8f1a6c89849e993d2123424484851c9527a64f48493091e39424f4cf91092a391a4d4c9a90402081c53c49a9935227a2731c14111692f962e98ba497a70e9c80b48eb877a23ac80f4ba5840a3ae25c9cbe517262e942c78bd29cc30cb440c4e5f854a0f1272ec38b071a4cc405d4e578b8e51ca724c5c723292efe30f86fb042608648c986ed0d22187c2e386fb232a02f421084dd00aa49725d2cbbf0df64edc9d58ba497cf1a9c209461f8df6171c30f4bbf8df62efc342831d27052efe3318be50b9a39245df85e926062f9a724cbe50afa2e4a716c0a5094538ae1e886fd230537e67e2816c960b195c5824a7d8c52199431d4a0d98e604c453e49f193e215f450649f193e216042c68cac93e327bc2b989f0848b0ab41224de79e623b9c0bf8e229b7f05ec14b4da583de10026c2c657162d353e29088b50a7e01642318033087a10dc2b1856903ea06440b68e2d247531fe1f48427884e3652192c217064930be37c83c929fd2d6629491a495bf1f44a0d881891e718cc40c48cf808a1154a60809a8d0f189434392230ca122e60ad869f2961210641e86de904b43bc32a481b9e9a3d541b38ee2864b0c94216481389ce204a406c1d304151f760c294568f830a7c3188ff90046)))) (q (q (ReplayFast.packedGroup 6 0x212a967c5152742171437a86a7259e46547bd865f0b022c3291fd23f0b494b3e28a93a102ee4ad2962c3a72a8d0fbe19283ee9eff0aa42054e9d9a3a150274dccdb26fa3332735d4ed1cd537c62fc80e292ff4b144bf84c509823a6a4bfcf7f09963a7202ec05d12fe13042658df0a58b3a7c7c584c71f014236378908d0ddd4ad666d89f70b0232ea958c581193925ae4b588e8997b333c2bc8cbca50f336c6299523180149be37c85ef1b3651ac8c94ef9825a4e626f7c76906bd366e19586f91bde464c9f94c418b6206ec1a28d9a8a2b1454658865f0cae2c2c77b8cb28a2b145477c8c410cbe4a1c77b909a803b007493751c3803a470a1f7c01d07dd14c600e8530884f0074213517f803a45fa931c01d24c5479e00e91e6a28300748a05131803a44c2737c01d1cdd3c2e00e8f0aa0c7007483151c5803a47125dfc01d177d23ae00e88ea862b007418a4825803a209214dc01d05351b6600e86d884db00741364375803a0dd28dbc01d236d4aae00e948a818b007406252a7803a4b72952c01d2a81491e00e953ea4730074ab05189803a462218bc01d062d48d600e92ea86230074188521b803a529a8c9c01d23250fc600e83f0a3bb0074a2151d9803a48e2894c01d2251474e00e942ea39700749a951bd803a4faa8dac01d27c5407e00e901ea31b00748c6519f803a4db28cdc01d2469434e00e90d2a2ef00748ec50cf803a46f27fdc01d23a53f7e00e91dc9f7f00748674f99803a45da7a3c01d1f7d37be00e8ffa905f007441740e3803a038a01bc01d006d347600e8f9898833be432f91d70cae3bdc7a3491baa22336a427c66f0552213a3c6c66f0dea462c15486a10d3244cc7ef828f0dd914e635492a48a2b37bc68e919f1882246c5ca951305c6330428a85390f1a178c2f68e2d1ef51f560fd81cc8f1b1bd47638cdf274a301229ccca9123214e2171c01d05c514e637a85150a721f3c3ea90050f1a402c60286c107ee3b1c1ef85cd0bc6338c90d8cc8988337bc8cd85c72492197c6208573161946961438684909f213c376519b8dea37dc2d4866f0c8e0aa48c5884f0d321bb268ecdef1a3a197c4d88c41233534766f7858d1a3a197c6208b18a33f0f2c354842b1a39466e32e89ec9a3b37bc32e8df7195219bc2b98d1c9bdf00744888cdb0b1a27dc6f782e38bd244ec82483fb05c6464a096c131025a27121c6d449071945f619b83a5130145e619e83f7133144d6482918aa22f0f2ca3948759bee21d2877c661162537de32e8df69bdf336c2b98cba90eb37bc65146478cde178c43a864721c21a6ca3d83bb295d38b600e92270dea17bc86786850cde38b48c950d999b63dee32f8b189ef30c8478ac66f1d453be697d8ccc9def1bd433792e49deb3bb49534eef9c263bbc0544ef18b8e4d3431184a301fa49747098eef804a3f0a776c65f1b09310600e92270b8e1bd49a692530c4649242f690cf13e231043424edd87aa551a700c01d0dea45249a7484fa266213ca3d4df78cae329a6fac65719c537be32c8cd89bdb1a6c99384f5226934768248c9c99330f44216415d88ba0572499c01d296206e48d284ad077620943298fbf0146214248ec2a922fa065248cccb527ee336a323c5bf0bc61a7c34c85b50c8e21d248bca4f049a2a1a0aec01d08c652c40dc815c92272414352490d840a27d2482c01d21dd23f62f1924691f342243df4881826e21ba43ac5e3236921be00e940490a70a3c327484f8c5a528a425d19b22f11dbe5c48c9b026229fa2b0c3a708450e760a091aa851300740469579006e3e640abc45b109901b6078815680d715842404069822605ba033d43302dd01763b78dec8053051414440278862115200ec06900ba00749b4895f00ce00a41ce806a803b01a402e85c500521bfc013801d0c46086c437406b80d616542be884e80d7212c2c088fc80bb4da4034885300ba01ac95a890480d34da40368069004e007443a8881028d21d6a27936880db00a497883a70b1a3472034c06900ce0694036806900ce0a2442592ab13d101ae035887491ef04ac81548c18d4e51b244ec4871e912206014806900ce086c0d348618b7e17921b8c5c1233d0d9e1ea914c86cb0cdc2d340d7821e035a0aac4e708dd03662cd84b481af166c0d840cb8116021c76e4029805201744894029a6d200a402e890c80530554065836500520e5c06b805d06ce197447b40d78b1a4bc2065d36701b2035c065806900ce009c00e889d043e21840a2812b1bed0d9e01486a901ae22c442694e50b921a8c1a980bf0daa1bd42d343658c4e4dd441087ff089618dc32f8657048e0174440891704530c7471341559a3a0366014839f00ba246401480d900ba230402e890d0cbe220418e80db0cae4d9206dd5632a7103661d2889c80d7050406d402986ca035c065821f00d600a41b3406b805207ec9b4936702aa08a2014c05d0052230406c8370805300a4225806b00d2391c494822880534d9c9b4805d00da01ac034802907120f541b288f9123a53c447e86b103f6464248ec8f900520d9e034836726d123e66f7836486cf4bc41b38f1486cb01a4033836486cf51e4034806b1c8e017475e857311f900a602e802912190d960d382691a39055647c91cb0b9a17a486c40d9824e4da4359814125462272014c05d00524bc406c88fd1182) (ReplayFast.packedGroup 6 0x3002a74c6f50d093be60968ef9149d538e28a8cb693cf195c4f354e197762aac90f8a1aa9bb34741529284a9b7144c2a054b7859e0b5c7cb94b6a63b17148ca52f78cae276a7fdc3d317cd269e4d3931d25ee3222727c6a31ff5220619b8880836b00ac0da4e2d87ea393a2f1c5e31c59534637d8684a39303b48e4525581f2495204cc0e7013109ae274826aa24f03dc893420d81ee0832409c0ef102524761e6891ca85b17acab44cdd8a2a33721ffc6f707fd16be04385aea0db0e04836503b8a4a40ea28dc3bb2a010446088851a8943128432848eb89ca55da1d9c3b311d5471e17091c6a54b023495248cd81ba2332388c48b0e211db6181876ca48f03d4add401b83ae006a135c1d704d501c60ee8070a46b5574923512789ce449a106c1d7041910660c48418a3af475ca164c8ba25648d24d4c9a90cae269c98e92f71915269e53b89a7040e2aeaa65c6a7298f1714a18c6fb23293a1e1e68e86a3af50c48eb858f16652aa655485850af22a6aa61c0a7081d287e2ca857d143d0c6e052831aa983029c02c84e0a23b07fc7c44e87aad63a1a50bc5890b2a285a732c0851cc90fbe2fc83ee8ecf0cdc354911d0ece097400c4ffb86723b1c1b991d287f30fec1fc8ffaa64b4c947e65491806e038c1099490a4370e948e9921b006221ba1f7c6f90d7e0fbaa5fc6cd059d52f60a0895ea95f069ca4895d491030e941e588812845529e1e8831925c9529660d949f8ae63092a48c1a90226069aa45c3cd0b4d41be16e906ea0ab07bc82a50f58bf643d2a43d2e11b1d16f60db85bca90b06dca4285b90d465132a42c1b70b7506d61e68033004248d48c682a1036a038aa3fc165289a15aaa3cd0fd0375405e80b8c2f1d924182a39c0bf1fd54c7e37a94f92326142a52cd31f14b143f61fd90fca4df1bac93753cf83724f3a9efd58327bd51b6019852b2829308661c8585184151ae0fb81f30ad52bc6a358aef0cae2bc2a35c65b0cbe30ea6d2c33707963f34a358da51fd551ae19b83cb1f9a46141df546980ae00da6f7c3391bdd4bae1e492eaa8c3177c95d545f81fa0b4a4b5c5cd12d5516e4af829f26a531060f88c40a8b317ac95d54578a4217240ab944fa0c622d2a23d36316a1510e35686dc9fe31e0c3c78ff0a8830f34a0bd417059d347e2be85891a3d50f629c932ea873075c83e51bd8b2a162450843a3879e0e8c1f39129042e46f2a1bc11321d938de06e8e3684db0ff437a86c10b8a0ffc1365433a84e051a33bc52d28350ff61fe867728e145762f9915ca85f14c42da54259a3a418c7bb416b8a4205aa0b1c16307ea0e2256bc34b1736198456b4aa995522a7aa0dc6c328bd505e8fe82d2a82713ec70954059ff2509a1ffc6c107fe17bc37850efa1de328a9fccb5f0cc234429add35b2a0e347a523ca930cc2291a9fbcb350cc233b29f9c66119454fae3319470a7cf19645024d138cba195c68953499ff24d229f2c66116054d8e3308d04a21f443ca1181ab26c54f8e9d58e12a7bf28a42c28a108b7b14c42de53dd85520f5493e53cb8b7e1b529e1c3c907c64f9299cd33919a14ee634f85b4a76f03340688602a75703349e153a98d4e148c35253a7809615129d2c6431a21296652c8d30a7330ff40715383854a0b3a9b6c05105ad44f61f983f501c50e2e1c5838f07e644f28cfd361233d3b1e0a18ec6a6d317249b485410a7e116c83153698b92149468e906308ba151a9b3c60503e216ea1c6c12b03fe3aca05dc33d22d60e3405d474789b21d1c26e5365997615cc6585361a9d615029abc58d0b1227129a9cf5508c63402582cb0526a54a0e29193569d8f04ec01b43938dee0cf41fb8ec7072617bca24816f078e00c494148fd8b7e23f29adc5810ae628429abc6a7234e43fa9a9d3df160520be089838e86030974180439987a60cd4a238399105e0d629a7c3cd28d14d0e9aa8e5b28054c9e1028a869fcb0cdc1e48fe507424c9612e8feb28464c1608a8146a5f712ac09252f1896606523fbc32f0fed4bae8949234a5cb0e9c8d452dd84364b4296ac65f16354b4e1e795028ac3086c2b052d18df64b3e2e38622a50f173430f52258b8a3f62908c131205546a637f92249d37171c12f4e4f867a07d40f880bb072537de9988392962b531400e43ed87d20f243609211162a0fb2625c66f0a3e0f7c870869d0d32214c1e0432b86561a1258cd12d2a212c56a8091a88a2b14541e48df68a2b145466d8df70cbe0f3458c48838b8a3ddc34d861c8a2b1bd428a88831895187637a861d259d220e74d8df7079a4a1c32f85a91dda26c44418a3d0cde4b445888b150cde1bd43578e4f1fd14a1e6fb83cd0da63a6c48889f7150e2c4c330865b1946336433792d1199a08149438ccd0af232ea943c66f1d3627dc28a850b107e0f5494352d18da61bd430e934d0d0a17b418a4df78dea14545f3912d28ea4b4c2d492d11bed4b4e37a851528ea44b45f38ca30cc219645898cd925a31e3435f884ea59f4fd4136461d8bde1872716c5ed1c593a6e28a92cf1d36336c96886bf1ef61bd41e692d49897314c32f8c4b079a2bda74dd2cf0dea145435392dd0d7e3a6c96991950cae19742e085c9109e329a96ec177259e212a625c65d225a312a427c6f5109d4b5632b865d28ea44b44278ca69d3705dc74d52d38cbe164c58852d182ee)) (q (ReplayFast.packedGroup 6 0xba40da836522fa2bc2174c1b5088e21cc50788b70d9e195c5788b7114ce306c61f83cd05d24d3409886ad047e30b42e6902b065a335a367c6cf088d22de0da88730cae5292439c1b5088e532c5784447836a279c2c794ea85c70af420641b585c606d4a1e8872836b21cc35984470d8e20ac3d088210ea20b8c0da8365116e2b0c6c7820508120f541d2910e916f0f2c35986c710561e8432f932f27122d541028f8916ce1bd48968585273921ce35986c710421e1417181b517260cbca9c902b024e21cc45b8ac3083634f48d58bbf265d22de19786b32056049c36388210f0a197c524841b166e23cc7bb4873836a0b8c2238b930d6654e44398ac316b6363c15d8fe890e7197c5aa858f162d111e58282e3975a06d45c9832f116e1acc1b289c90d8e40ac40f882b1f361e84223887305c629e40988a530df64d0c6a44a79888e2b0c55186b30d8e20845c99539065e18cc40c85730a2e2abc1748ab685c72e4c19786b313921b1c41587a12a7240ac1238a79026234d41028f891a9215e41718d2294f32a8c2c28abe888f1acc363881f0f1e2e4c197902b024e54e412385c9116a111c7bb94e508ba1a8c1e68f6f26bd111e35986c7103e3e6c5c984472a72172419786b32056049c36388210c66536c40c49c997260cbc3598a791392484463748f38a2623ca4e4c5c9065e1acc8158127116a31542be8c7c916f2eb40da88b70d661b1c4108785172634ec20d930a916f532c0da88b7036a341c2c78ca6916f19746728d8e90d3341c2bc8cf88d9f171c92442e3879a484c1e686bf1f2243f49fa8fbf2a62038a0dac8b710d20d940da84a305c635c432b865b275e4e7a171c6b30d8e20843c282e3270a4e7c20d939085c71acc36388210f0a14842e48541024e402c9c041b586ca21a445b89c90b8e45f4a1882e325a21bec174934d0d2e1b3c18e952504321a14860948b036a06ea4e4c36522fa21a445b89c90d661b1c41587a110421e147788ffb0cae422c777841b0b0a2aea845c3cd1ab61afc7c890fd27ea3efc07180a505ae091ca9c8585179d3fee1e68d5b0d661b1c41587a10cae4b5c5d78aa12a7208148088fe9048e3e241ea83031a8254c498f4ef18d661b1c41587a110421e1435385210b921504a7781272016195c777d0771f122f7a4e4cb0506ca45f44e44d718b92398a519c5211099128e2e392d105d24d3410c8eef094527265198869116e172429089c90a8122de99788b71a3f162443a48b786ca22dc4348d1f297a466245bc6b30d8e20843c28d712332196432b88b708362e82171c3cd05c6356e048808d1ab535c6a658d1e9ab755641694d578b1e328a68fc6570cb23414672c58f10e9314673981a8977f1bec7784bada2fa0d925d5c58f0afa3562553c519274521a64348a718cae28ae68f936493bb0f347b789dd20c521a651586570cb621a477a4a2ba99629c45154a9b862a1a12538c6b30d8e207c7cd8657088f111c6ab858f1975111e2be8ccd088e3372088c111016d294e2f18bbe94671acc36388210f0a195c5c08a77083631aa515c657143f31e42be8c5293931acc36388210f0a27224eec343054a0f14ab580be91ef00d418e8f0b079a4e0a1b2c8f706ca42544ee436591ee284c50f86b311ee28cc36388210f0a28ac4af812720160d945c94a2b9456163c4fc4a1f91ee28cc50f89f8946723dc2c685931466294c6378aa31a6a07fca9183d507ae44ec6a44a539466164c2ca88f70d66294c363882b0f4233449d08a89223a3392529c8f718a928ce2c9858d0b0223dc3598c7d1ab6348c2e286a70d8e208441587850f422abc0ff921f1f122e4c88b8d7091ef23dc97b859511ee53aa507c6572775279e32b8c3291ef23dc4f3865b0cae26f24f3c59511ee3bd24e4c1270cae402c5c048f7941e272447b83d30d521acc9ef89e70d8e207c4158f9b0f42195c4968e570df64d0c5194a0f941e294a4f3c9c913cd294e4e4865726fa422a4e4ca710d661b1c41587a114a627242c6933503fe548c7c483d50cae4d6c89d8d4094e3294c2c6933c94a72724507cffb11ed27262c9859513921acc363882b0f422a1428a81ff1f1233524e4c5930b2a314247bc8f7141e294c5389357139129c635986c710421e1496d900a94a7540435986c710420cbc815812712be195c5294a01940215f44f64a538f0a53842be92b4941f23dc507932b0b9224b632b93e691ef1acc2c6892d175a29c436388210f0a23dc2e38659151e487c5cc48f78b02163447b86b30d8e20ac3d08a9b14a607fc9248f8917692a6e2c0858d11ee1acc363881f0f1e20843c2832f2056487c0be836d24922a9a47bc6b3175623dc54d4a718b1a1acc5bd88f714e12eb649685950b021acc36388210f0a2eb44af81270cae402c5c84bad8d661b1c41087850cae5382496c5930b1a1acc4968a9f11ee2eb2496c593125a172497048f7865e23da9efc65727bd4d7e68e86a329ba0a94131935f24f94cae99589cf138b163c4e255018cae2742995c6b30d8e20843c2900b024e22d450c492d8b261acc36388210f0a24b445a812720164caa496c5930b0224b2a7fc201160153e62188710a8c33fe49bd4365a7421bec4af946128b202fc1e58364a80b50140a354f3a0fe20c48ae425f8dea097aa77c6f5232937c62fd8df0a96f0c74a5b54eb8cae) (q (ReplayFast.packedGroup 6 0x2d6c48282ad0c9e3b1c21f91dd095622aa53dc9eb191a29ea455c223115616a432f865d113a28fc57c81ff136522ae11189a70b52227670c88ab09222272726ce2f15463ee432788310ad6513471c85a681bb03741578e249c87338c654849919910c3e1528259066e04ec743830f21d539062e68663255d38d632f8b3a941719745054e31866e04ec12c82a91c4e0c3c7434e2fa88a169c0f983c088f7513423d85a69c534614200494391d2250a200c3bf080238961df81ef078932166428c669c07038462a93ac8827104c4d54da58cbe475a6c3caa3162d025e1e580969abb494c10f86229a9335247c7848d1c813546a1490f69a93124c2428e42890f385c2438f3698ab03849bb45bd8cae36a208fc6571b0d025e09d809722fa31546a491a11102047c21b86a9066e508c019812509b640cc8038942855701fc10c81a6823f047c29c8d48823f31546a491a1012e220401a8fcd22fa0cdc6a8813b05563574a2685bd051a047a6aec033066e250c2e1852f0b6a181407085031c66369236cc6270c6d0aae8d080971aa2508c4408033066e3524804813b1aba1a6436c807f031e51fc2b585a7128611ec9289239055636fe0da909a85570aac1d046d98276025c6a8917d234222046a48d5d284600d436c8c5500660cdca3f89430b8616d42af81a724ba214262acd492342025c440803322fa0cdc6a8813b18aa12a46d280dd128535768d09423006a1b6419b86a924b241c42b18125289a169c23d86d49a93025c804917d0b522c742c49166963b4fdc32e865f163916a62d490ee889312cc224411f823e07a4a57433386660b3a69dcd3b1a9234fa6a8c25d23c5352622684511a1d34ee227845119e134d632f8d3099cb06d45b24c8d840207fc6464bf594622eb632f89be94f31a7caa68d1c882728b410289ea812f0cdca118fcd04ba025c09d8413028e04542d383c1289a07a43104413812e1aa42094a03a87e1882243c4871e71025e8d08a03012e29e419b932494f3025c7e6942304aa09747638d1d02ae4cba486c90d13c1025e04b8a0384b252da4f9c10305ad025e04b8cae93cb47149e0946a812f3f341468fcd04ba09541ad862d1a3a1aa419b86a50d8a04f43168097096651d445bc67f0c9d04f622d92fb2259025ea11813b00660cdc4a19033289a22dc11189f3087e10dc1348097044609a409e858f22cd04f609e865d140523ce4798e1693c7278c2e889e493e700cc4a1944d116e15aa4a1c1bb0b4d22dea2290e9078110b6a9a8a30879f1afc33c93d8823f0cdc1e091ad023e069a1d1d54d22fd0e86255865486c313ec329435d8cba342a19dc65d1a350ce65a6865f1afd04ee1d0940702760f3c7e9828d06c109d62208568827b136c4bf8d04827704ec1d0833b079e04f4a47827523521aa421586c3066a0bbc45b93fc85df3404838935284eb0cec09e86c302761bfc13a841705dd09d609e813b0dfe0e8419d83cf0d52250ca5686c3066a523c1e788b704ea0e3a09ec3cf074204ec19391a90dfe10b410a821d2342109419d813d04b244a42f392bb17ea3f9209ec6ff067104ee19d813d066a0d7400a948f02760e841e786fd280e44b47d789f2827b0e84a1183a10dfa0c9c19c8259027a20c409d83cf085a339484884da827b04ec37e92a907420ceca03832725a6508c09e90b50d090ce61e7833882770c9c09d413d8ed615aa09dc33b027604f4a47827905f904f61d0813b079e1bf4216842503d20cec8d083370746508c7e6813d0ed629e423b921a94f31bf42b592c10a0617c4a4d92ff28e504ee1e786fd074210941f1813a93e71b0c9fe413b879e1bf435486d50742508c09d853d08bd04ee1e786fd074210b47eb8ea3084a07a411080c91f9a095413c949501ca29e47cc8caf0742508c19d8fcd00ae437c80b83370a920f3c2018535027622c41ad81bb0c0610bc1e28e4b0b5e34d44f9897f195227b42c98ca093e72eb416e830b0efe27cc24984951f0127ce71d848f1c063934274925e812f025c4f989fd0ba227d269acd351c5e34ec7ba8eeb1e3a0784087877a9a7700fc03b870f0e0a25fc22a4d359a6a124c24a8f729a6b38d42478e308977406401984ba80e304340384d23898232824a4c9491da63b2a67cd41f1672162c4df4ce5a1f61a1263ec03308c92dc60d18c4e957f44b42314097936227b404b89a2941f2dc4711433b86762afc1e78be686772afc19d884b941e212a1add1d306b5283e50c8a0e89bf172426f4c55812612ac90d4abf957e27c261dc1831dcd300eaeb90bd01ce3a7a5fac375271d2eb65d68e2909263daa5d6c495091e38925b8cf6109163d925adc6510ca6024c4824b1780b21192582c21d23250ce6915833914412afe1e79527188923ce4798f3c956f03a48264aaf9aa235bc6a3857119c52a8e0198025028d29e606780dd0441294e01d8039002111fe23f89e8949303bc1074a219b7e1092507ca0f0b2215dc5104a0f945a15fc6ae485790ae4b1a1adcec706b5279e32b8d9e9393195c5a848f389223cda46bcf871f1922de1ac835b00ae3eb23f9c7f30d8d21ce2ca857d14351b3e28a8b9685d31b0446b41b5836a0ba461d86cf17ea197460888cb189208fc41587a10df64b449a681fb0b9a103472d93028d9f06d41748c350b1e300a223d0910c450d9617f86ee85d3) (ReplayFast.packedGroup 6 0xc847134cb795ba19845d04c8daa9211ba2dcc08f012616e2613cb1d0b1a56225adc6490cbe4fba5aacb1d16aa16144f28d0496ab197458e8661275d2cf68ee942e960b03b493d4ab18cc6252a551c5f3218929e69b59338943314849314a178b8a20fc500426f84de0912504c57d16790e0e1c181a4940f37b432749bda83a19844de49c9939215e42c78cc29393272466a49f18a4222d49b089f09403257c7aa852113e30a7ca0d8144939315f46af49bd9402165495849818be64dca4a8c1312432106a48cc3c907d2312a440cad10b1e2b6a437c2151609213e10e83748ed32e7c2c78b888ecf2e4c54a8c11243e281a378c9b302562b4a250c3cd0552128233dd53d00aa11b2109c21304320dd22ddc82523ba14c41da85ba8cf337dc93f4567942e32dc2c689fc8a5b197432f8ae688ff2bbc3308c0c87a707844a843a5854e12821cbd07104610d6e4e48b5486b30cd491d862f1d8d0bc6066902084e7289424c8a0884bb20c4936865284b3048c998856684af1ba43758e0082e30aa40b8884e84ab55ac0dd42319f8e45420a9c67b0cf2038a0a1c3130d0904f61ea952281bb054c1e9835904ae0d6a058cd91158a08146484097937a160459f407f95822a942b78ab0803346841e580192286097412a86a9066e025c8bf839720461b0c178807f01624d2406e901d236e170c09286d4816300641e59143012e0e5c058409780320e5c178920f00fe14e41e5914304ba095481183372342025c06e8feb0b8614c408a886f095208c204bc07f079600648a183970a720954811813d1889006619b83cb234201fc35480970dea44b436a85c300321afc87e8f9127ea0e3c98880e304be1d9c0dd84db078a02948c28fcd074a050a00cc3cb00fe025c37a912d066e09cc12c917d1302006455185151b0e0a544f8427380fe0f2c35480970dea1b542e1912d066e4684714847f01ba09cc01a888088ff1bc4a114449855222aa0a1c33707961aa400c8def1546050c139438f8dea19bc9068a9a86a30ca4a6841438a5218c49bd407f80fe050c19b835086cb34ec48c43539aca34fc2b78d9086a326048b342738ed2037212fc52d28c105ee139817b06c905c634c947a828711243788353071e0a441458397012e0e9435481430d7e05c49b6940482e30e5c04b86bf06a21aa4290937b0dea05c413a8fb882871bc414a8397012e0e940a18a190a29050e22486f106a60a54148828b072e025c0a1825f0a2a14f416b80ab01a211fa50ccaa3184e27c623e89e88de30a2c00c44afa21641c43184449871e01fc5b243a383d21bc21c7c291072e025c1abc66f29d10bf632886530c5a12d203fc07f02760bc40da8ef7012d058ea9e805108d901fe71786a91d960cd403f91a107963f34a118feb04aa097408a803705fa1b0c92d91b701ba058c2e184d885fb01fc7658335079638bc7e6825528463fac08a91a104ba00dc90781630a7203742e184a90a6208c69f185b482c701fc99741078bd250aa058c279016101fe03f8ed31d9638bc5ad80b1020e0f2c5f38a18820f38bc7658ed316b602c403f89f08163097412a83350d521b0c1d1838f0c5a05a48d091b480ff3b4c12e82551d9638bc083807f1d9602c429c8c44826f0dd4328407f9d9602c4769825d04aa38bc03f8107828229e464640b185fa4684019888080ff3b4c76580b104ba095477783351c5e1aa47788357026e2d6c8d0888102c62414118867106ea0c5403f867f23aa117c08386d5089208642e54231920a058c118864f017e49647d284af07820c54303838729a250ea224c53108913bc6717942296b709e47694301965a4fe217ec301066a1aa417e91a104de24148bf4825806e12cc412423196b602444828231006d3bbe7658e2f241d3bae32f8a3e9da738bc7e64ecb9c5e3f3409d81b5012e3a7e37a866f23493236a4c9022840f081c6464e19a42a3862718c6270c7538be09d8397036a38a671480970cde1bd48d28fcc9c53025c701c6f50cde382209ec3cb234204f47634c8d83fe2912187c89d061d2c8e880842a94f7197463149e58cba250e32f8b228d8b197c5ab447b991a29ec1038ac0812f11ec12c801907960c7416b80511c62025c29c80ab169e534204bc47b027638c40da80970d8a22768ef8d4c8d8b06d4187d1df1b45025e23d830f04b200648d086c51d8e116c2e4813b012e0e9471881b507960c7416b8c4f09b23b8c7f384ab0446195c4d4889d19c51b1623d825900320f2c18e82d700a20c3c71883372342025c1d2813b0d522a8c98281470c620f04a1389e50d8912ae6c88c3d1b4e32445628d7f0ba22e9223dc097074a04ec255847b066e0f2c33680e101be380c27e85031c5200c44a18dee88f712ac19b83cb2342025c1d2813b0ce61004156847b17ce38bc4258e9f26fe3a8e2d4865f0cba163c5914e9f8a42055c76392b89c5f459c1e5847b095619fc8964649897a33fa23dc097074a04ec25583cb066e19cc20086490c9638bc354867f05160a5436a801908f62a8c6c3926d13d215ac36294330d4a16a402888511f793a1e596865d0cbe2be4a018ae695f3197432f8af8895704ec04b83a505220a2c14a84ab19c9037617c80dd017d12aea6884aa9c9b15ac4f84e19920a4ea2255c4ab109522ae1e28e25017d12ae00c83cb066e468472692310286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12f44b98ac305de521a25ec1110e6107be63c85791911025e2588659027a12f40f78097139512f60888d63265e15cc1e68be71a79025e258823f103e3e6c41087e3027a198408881ef11222cfc3248be7012e16ec25e85190baa2ca42cf86630dad16ee2e2852321b622c49b0910b0b751b5e24b864f0d3e479c7bb44b1803208ec0da8661027a044436b84b102c61cc65a88579167d12c636b823b022212c40da813d0cc2058c56e8aef167e1604ac488912586049c8d58883097a0c042ea8df28daf04f4330823b0c9208a40da464982222c742b98b3e896308ec0da81110cc22c0c0b184b0827b0064434823b027a06d443786a7022219649978ac3079a053c6c782ef274a178637a94750e621e52177c33d0e35053e35385c50bc104f643482ef10de198409e814f08fe48344b6447f8dae272a0a7c86910de26cc08882ef0cc204f44ec81630cc22d441808205047e435c410882907aa1d443c287e30ff20cf423f92ed069a07340d5868d099213341e0922f0c261b4c0a7864888ff0cf409589992b1104f6088847f13b2058c5a88aef040a04f428f49d98222276223fc47f02c60c0223fc111047e20ac3d089d902c604445a8930708fd27660b18a4693670444437866102c62b724b6cf910dea4a2c7df920085df21bc08888690cc225b44d986c30d4e0cf417749b392be049c08889b320161e0c7cd93a10df62f9c95d83cd0b9a4a745af49b3a9962bba4b6d4cb15b921be43781110cb2347c69e486f822221bc99f4943867a25ca437c86f128607bc58e49438b1207bc2d4486f8cc20444437894312da162409892c3180125b61148b1c928704441148adc90df04441148a4690d308ec088886f0962058c434486f8cb2323a434c23b02224f92258c23b022212c21acc6f706b112c6635858918a50f66337904886b30ffc36081530dda49942f69398849f0d644af41118032044419e83d909621a9c32e823b0cae093c9978d0718c22a541e6871b1a3253bc3ca85c110d21cc687e934903751c6e10283cd0d5a08fc86b8fe910420f54181875124fe0b5c0d5896c849f12c438d865f02220cf411d865d07b2058c4e58eeb15f22794127820521ae0f543988579163d1cc6a788731164e11ac1318ed88e37195c43785608de3163c8e343d98962171435383d90bc350c499743d989621974088865f02c62c242be8a17163d093e11f882b0f4220843c2875113661bc40ff834f039a435c206824f01d602741ec871a8963006432e84b10bc2195c75a8cee8bc312c432e81111286421419e83f7230e272a258c65d0962178432b8cef129716244a545e18962197411f88210fa21e1432b8b9319de25ac54a41ef867a07ba258c11112860cf44e581ef88da54f442191871c4e26f401081ef037649c491e85e109624ee24e5c301136f1b0475d499d8d820ffc337920d1c01252e28a8caa9287197408886ad047e197c41087850fa20cf44a5894292e7461c8138e269297252c1148b1d12d704c41a786351d7d252e1148560928708ec5378a3f230e389c1ea8e888223044411d81b504523a8a442c1b516f22db45cf8a51040a548c1ea83d7175219bc28585791735191e1148afa8493297c0988c06822308ec0da82290cba044411d8019036a197c2968561165a2c9c197866f0c8e41244ce8b210a322c7a088c019047e20ac3d0881f0f1e3e6c35686d715f23a1c32f852d0ac20f5c94e9539147e221c4428b27065e4d541b692a32a4613dc1278249053204444ce492d8c4a252a088c1d3022110a61d3836e847710a411d876707920fa4625932e8ecf52e47148f4486df0c9c617435d865e402c1b781272a1108ee1ae84290476355c68243838ea2080409591f7039908ee214835d070634ec11d83a712590e0e214835d0cc216a42c78b5086bb10a41c1894304760e9c1ae859314150e0e214894304760e6c1d3823f104234ec3c280190cba195c3b3423b9e8a3beca5c8327259238ac51782970b5608ec1c149439286163c2d449438cba10a44a1486f82c62e4a33dc0191745159e9ab942088534f0c21445618cbe197456944298ac2482ca5c83d11e8a529ca5b842925fe21bc93786208853529c1e883270dfe4bfc331867b0852188c1ea85c51f3a159a33dc2fb0dfe085410e91c31f3202ac95d8501004243c4726456192d60c9c00c85150b2a15f4a008561139626dc4ec867b143515861f4856091ef1bdc4b942458c5e091233bc02d11ed1496019867686571bf419543a18c5a0e820abc52502ad0e4e16083928a370ed428d43ef874e0fba717c0cd2881343600c90fe851301441444b5581ee3e9a475c43311d50fb61f68d0c8767023c1d949bd81fe4a924b5d38f0cc626f45aa86631cd625ac7174e6b80320c049818ec72606173461385c11cd646aa4dec327137a0f249724b5586023b1c981496b87aa0c045aa896b10653b1e7638ecb0c9217445a84ecb93ca19742e88b209d8f197c7638648937b0064613945b13793b1e2e89362883f170420f4e2f879252ca1f0c2a920a20f82714c3e9054252347648f990cea4bfa33dc24d2a71058e154953d0cf6058c010802506e237dc3508255108537de0ca923d096928be9648e2b1fae03f48cd492da90e28bc2c9892c945f164c5174defa92e3e726f6c6a72449361ea3292b31abf0f54331934e9a77) (ReplayFast.packedGroup 6 0x102c206901f0606029c8f84383836a0aa41d083cd0f42175c2f3884f0706081420583d5081a0f0c18183b28bcf06d45be8d8716d5175e2eb8b7e86db1d2c06d8401042a06d412483cd0552356c1d08bc30d8e208440f882b1f361e843fb836d18424b0ca9c8a0d048e16ee2368973014e407a1b6c0db17861b1c41487f9103e3e6c41087850ea2092425f85e706da16ec1c18585040a46047f483d707b632147d988c30de24aca2ddc81f1f36161454e898714c10db6363882b0f42207c3c78f9b10421f443c28769025216ec4b58c19127234cc9aa836d253a500c7c482990cd2199c2ea89568b7716ec20d8d268ed31b1c4108a6515662af454f95390c4e145c31a8ade8bcf06d42f387690ba24acc6af88328ed31da463447f781b606d45e182a904921fdc5eb8bcd170e2ed452e8be30a2e102c3138e608fef1e840da82a907420f346ad87f70bae213c20594c3203d213e526898714a9175e1588bc5115222b45b78bd126aa4a74a018f890cd2199c2eb907c8fef2dfc2c28b7a8ed32fc420d8a748e97036c200821504921cc40da46d7a6aa390494e44018492036c0da82150b8e1bec1e682a9232a48a434b84008cf70aa420045e798ce2fbc20d8a72842b08542f3865f01b606d428a85ed0c67163c50445ed8dea19bc7c890f5071d179e10a824901b606d437a866f0d0a0f64719851508fa382418bc29310ad08561248317042a17b42e485e70cbe2b8c57a92c3024e22d44e445e78bda0c5c10a865f01b61b1c41587a10cf6207c12486d7258654e419781270c66179a36bcaed0b1e2b9233dcacd0cf628e20aec15d1fe519ee567930715b517b618b82151b490cae2e692ae862f1ab4359832a842b085418b82490d8e197c410881f15c62bd45b1878520160cbc31381270bcf1a3c2899110862f092406d865f244e08fc41587a1103e3e6c37d85e70bda0c5c57245ed8afa2bf49a18aea8bcf1bec95d94590bce173418a93592605085610a86fb01b61b1c40f882b1f361e8432f8ae516360c5e9a18af6842b08542c48e34842b092491380db036a197c67c91cd25a2084c91386fb0b8e38cc3428e0906520a4c70984a710620c5430d942d0bd62c5c8e8861f03d23b1206dc0190cae036c35382150492172498d40db842a17b436b946701b60c5c359867b25451cc62e180d509791b5e124920b06420aa48f883a12366029c975867125fd17b610a85ed172519261f483e08bdb036c7bc8bb50b122e5a258d20b07a2171c2f286970d2612c210ac2490fc208542f6865f0c9117b606d89190cbe17b210ac0db042a197c5b38b37280215cc5a142158492489c06d82150cbe2cec2c48b1a8c9348cc59b45eda66e2cea195c65f15e90c5e4658c48842b0c5c78a8215082e366a18bc61f0b8e19bc78a88f70bda0cac18b45dd87a21bfc7d1892881b7195c00c864901b62e4c12485dd047e20843c286d720161f8484f94b50e370f546f746d7986a16143f08c1c8cf7529c84f46498bba092497f8663260617349a645e18f4643222eec0190492036c11f88210f0a17743f0938515e2106c9ce45dd81b64e5a296d2b3156248ba25ec4ad032a247434f893289630aa48c3923d236644a206dc019097a12c429682490dfa0f4489683210962036c5fd45bb982e1614615452d84921bf41e8912d1da912f632f84b1049208fc41087850d5a220425e9539065e402c3198819024e144c88891d6897b2bb42c287e115d112c61249227271e198c1b3928726050e0e10290d6849300641244367842a213a177c03303750af690592ff1c564b24338821d0189092632e82ef057a092408882472a720444123865f036a302c52f8beb15ce303c3db9375065a3dfc41542ef857a0bbc35987f702210bbe12482bd0cba04446058247181e1abc32b8c110b0a420c9ba8c070a5a0cb440f85dd1f3630240b8918706ce3052124c65d057a044412395390a5a303c088824726ea20843c283cd069e2f9c12442bd85de197415e888485df19745b686b30d8e20843ff8111048e2e8c31385610c6e1bec5c4845117324ffc98e42bd8cba1da432e8111048e19ec9ba86270ac237b45cc88210ffe18dc2288b888477015c84041efa21652a20a7c497245d044600c8111012e053c6829387012e044415e8ba1047634440f7814f1a0a161467686a7265e0f342f042bd812e04445d0823b1a2207bc0a78d050b0a33b40b1847e847707bc11d8111012e317c549814f1a0a0814356823f1fd2208419e871b164a0e0c15d82bd140a0e7c74a874b1e5907be04b81110476317c549814f1a0a303435981b50b0a33b4a9c8fe902c60aec592414f8032044404b8ba103de025c08882ef097a053c25844bd812e04441778d11096223041e6847e8963252c67641ef812e04445d082ef012e044411d8ba1181a34440da83d919ee15cc67686f72586049c7bb91ab0cde07ba177c23b0222025c62f8a9305de33dc2be8ca285df12c4606823f067a20ac3d088210f0a1ab4177834f097a2c941e6897317ce347c67644bd85761c2c20683d503fe266450244b1a5860f5c093813105de33b467b91ab19fe17549e881bd1d710bbe093813112be33b2122c343048907be34f8a06812f12c43308659027a044404b81ef05de358c2bc948685df04444e5816314b107be11d8111067a07bc11f882b0f42)) (q (ReplayFast.packedGroup 6 0x4f0c62183e91b561ae41ea832107a2433415482cf048e1f92280cb611c560a2c6cf82290b7913f615082d28973106c6a1438983722092100c12b243e08044de43558cba367a10cc9e71b5104b692280db1dfd031600c805d8d021dbc09686fb0c324d3402e8111048e4aec31080c50cde086410982ff8ace490455442198da6024400f8093242e4412062c0c509fa1a04431876f025a18849a686fb0c3201740888a750b7e4aec25c8949193616342b989ed0492086ca1581b4818b13f431086fb269a0174088828d257605248688ff506aa063402b821b2ad20864018802b292203141ba82ff071206d227ec8630ede04b4310934d0df6186402e811114ea16fc95d850109fa19c444f894906aa25fa44fc111048e2e2464d8c9f194e32942c685730a2e18a44f68249253e4cec5fc4863a69a1bec95d845e8edf1bec9a692bb08be18849a686fb0c320174088828d257627a48ea85bf1f4a16242808a75048e0a2c4bf8b990b2a54e44ff942b180d04b637d92bb025a227c47d813110c504b69a686fb25761dbc310865911da293c5c58b93042604b2476c8ed150232cc095821313dd23b60988ef904262a2202ec05d048e1bec30c85bf25764d341b28ae715ca2a5c68188ed19e12b9632e8ae495cf2b949a6950a95cb2f7437d92bb00ba091c30c85bf269a0d945628d7f1a7e23b628b813111d90176340934d0df64aec310805d12360d9422f8ae513d249b401790d11d9a3bfc109830e95cb0a547c0405da69a1bec95d891b06ca117c24a848900ba27a414a8f7c80bb4d34310926d004a39c437d861924da0094019802f006a16fc9a68fa523aa4aec1b2845f0da60b5c572805d1c3e50346874ae58df61864369862102020204ab48213032649c4a5082f895c716cca5149c78cba271a4d6c65f13592b7e06d8cb6959f2b3c24684891c392b3e7a484951c3509f61498e3f0c7209f47114acd806e472ca074ac390a23eec9db4ab195624442559c2bb08191fee47f91b88f2714642ea87fa86d71ae41b5879320291e7619783d70f3923fe3e8878512d509265598cbb25c61454661939b11fe330432f8b0d055208a418e824723e2420c32e9539065a32745fe91872ad602941ba824922792af61ea88c2956700645c64a538916294a558c5270d3e539422e85d695531b1c11f86af19c12a7e1e682a90ec5294e529807480ff2aa403f4a9d82de47640b64a95a03e0f1a549c6a51f8e04849554a7581fa47f2539c0f70a1d29ae08990711cdd279633f86d4932b2794a234801846a0064130478990861a840ca46d9874e2652362c47928121362292c24d00322dd2250c97d02ae364429284a11e161b12250cd910d8a14944be8d9127ae17242909361109a2414250452580322f54290884d08964ae46c88139145a14945608c37243e1e2440086d9049a29ac5ab46d98db2365a535d2b9022a045c6c8865710863662292c5250a4236442e4936102ae25f489893d694d329849fd8e5894cb208440f87e31f3614b2075c0eb2375298e36186c10c0d298627284c11059297e95c9170815b03e48358725056212fc05644f38e721ebc2aa84f32ada211252ec03f00ea473c0778f3294ab344460683d718bd293601988ca948f008463e4a1b9bd2286c2458e8e871b315c54589fb071a2e52417c29f028a472c41748d791ae38f251fc65f134d28e6018802104c119f6325867c945f020470293a694372ee47838bb924063aba506c29f24e9282ea2f941694133f1c44143418d860d02503d187061d128625e84a0940b17148a04a01828a46aa4f1c261295234aa4ecccdd0ba2331a224c62d25e211224e5c3cd0f2920f6154918708160f5441e9098937b3ffc0e649b3959604c46a349879a8604c4564496d858202ea1a0c34128b9255e14f903a90df3e8436f433f867e21ba4a5c019140124e606884a71c25232e88884630a85230e19e9186918318b47dc47698d821da2448c891169e4e3a448c0e3262e384a442d2850a7d220e8fa833291030cf41fb91868cef19dc01b486f84a6456a434c05704c102ee36083f701751c0e253913c88ef0cfc381426f867a09ba17bc167205e391ca509347287e11dc17b484f975632f23fbc5c9107d1da61fb916a8e970c748f846f1a17242c21d2c62f0749179e13082352209175e7198651055a00da200c4a722510fe6062919b0ca1036e00c80da8707112c31b436d881a471c7d94153879a0aa423680a7014a0e84046901f191638941fc81530493129c3294215879a0aa4713846d07420234053901f191631544de40db8492036c0da821506da1bd41e682a907c244cc1fd84a7071d0db610a80db036a0924200874b06da1a9c2e48383079a356c5e186c7103e20ac7cd87a107660f542f385d720221c2c1818e27048e54e45318a6b229a29a22ebc21508021d2c1b6824901b60e0c1e68d5b0bce06d435385c907660f545e186c710421e1437885d717ed1bc60da88331f3a32fc2e894350cc629cc90f91ff28ae278a2f3c24901b606d435385c907660f545e186c710421e1415483a1079a179c38583031c4e47c412380532a720d3c80f8c391856049c11988b518450ece15483a1079a4d3c8c383c30d060eca2f3c1b517e2175eab29538870706d45bb86c7103e20ac7cd87a1079a0aa46ad83a107062f5c5c38a5d040a) (q (ReplayFast.packedGroup 6 0x166c2cec0bf1e19143e0808f3101f63a5c4378f650996011489387c720e61ea4a41802728fa3b9c29a8ee51d8112de0ea872488e73d6c7a686e721523aa21c3d4d71ec50a3e07280cd0e76026c82188ec84d71524a4040b781f6388c7b0886f01ca00fc03a870d0e2e42243e68f650f5e32e42a480fd1e6203fc7ad84e700ca21bc07294ab0a1e3d8c304828f1e1a021c0e89247016e46ec7ae8f690f9e3d62115c86f1eca03948e0901a80ef01dc7b2860b1ecd01de7b3859d1ec201dc74b83871e62040407588251ec503ae0808e23007209ac7b284e910de49dc0828f5b0202388c04280651eca13a443780e501a203340648dd5097e132c239924b1ebe3d6421c926705b612dc31f80eb0eea417c3bb90890e4e497c81b86e703ba3b9c0bb805b1e1a046c54e40eb856a0b6c032829d235e08ac7a692ab130e03ac0ee81e11e1a046c7734387810a01947b2886f16aa09ac7b284e9070e388c0818f5b05be0b6c7ae8f5912921f143de907b0b7a3d8c21a84c50e3e1e7a2decf6501ca033c32584731d523d348c282b10776218c04f4473897e132c48084391ebd0e1e7b284e910de039416387c7099a1422163c03910de4224132426b9ed20b1c7ad81031c460414798806510de3d940668387259a1f1c3e1908908e61fac81b866904d605dc6f381850a9216f2239c86f019a41cc844847320ba40dc2a48ee702ee06142de43879e6202147b2886f16a90b1e04280651eca13a443780e501a203346ea82e124aa2d543e387c50f863cc4844907b0f76031c83481010dce07847ae8f0d1c4620947738039206e3d8c08d868102ee12fc265816d28923d7c1c394f71f8e4aaa03bc59d1ec23d9c1638f6301f6388c7b28f6710de254403b8f5e92a313a401f940a80ef3d8c04580fd1e6203fc7ad80651eca21bc03b8f5905b62d5203bc05501f63d9403b86e7058a2002373ce232b5a3d32163c2c700ef1c5c3e68076858f3d94274886f01ca0b1c287407790de3d942748076858f03f479880fb1c4601947b284e910de03943e387c320e60b1c00d895120d2004c0bb8de71e1a11bc2a49448858f03fc7ad80d11baa0b7c17082db1eba3da47ac864b12f212dc8f29259058e1b9c336497981f6388c4cb8f648b3b3d947b384e912f216747b1843f137a3a5c07d80ff1c463d6c17082db12923da47ac87c7120242244cbc4d3132d26f67b38f6509d226f439187cd129126f67b389790b3a3d8c21f80c9137a388c08181011eb63cc417082db1ed23d64480864b097e3f9c754873b0b863d3476094ed046a51a24decf6509d221bc4a487c7130f422480d4863837e3c322cecf6509d221bc4c387c70f8a42243de859d1eb603fc08281031d2e3cc4711803904c916767b282df05b63d747ac859d10c63d7a2cece590b3a1e7a4cbc4151ebd261e4378f6501ca14242628e9701fe56947ad49799eca3d9c274800d1d2e03ec07e89491c463cc47b2886f01ca062c4a8c05f0f8e1f0c844801b000601d24a4c86f1eca01de072850e801b3d947b384e910de0394042800d1dce01840f087bb0e5e1f0c3f88509097e13147b18fa50b36153c2ec400d9eca3d9c274886f01ca034406780c9001a3cc408090dd1c463d6c01c90a500ed209671180391eca13a44379528801b02147b28f6709d221bc06788250a9225243d1801b00be00040068e2302063d6c23c8f63098a2c1424e82b105720ad431f8f4d230a3d624a4c86f1eca03943e18509098a240e23c8f62904b3d9c0eb80851eca13a443780e512061eec9e987c30b36142425f84c51049240e0fd886f0c42240a476cec1113f1d547b1486f9eca123c7af84891ec2218e0688600904b3e947b147e58386413c9b847cf8c9649aa3cfc3bb1e191dbe249848d1ebe43ec7b04755837e3c3408a89788ea74b2c786472ba40a3aa415882b51e9a392c7ac4681813a0ad41dd8f588b7b01a476045019e62388c6f3818521be3b02212c3e3084912e600c8bae87233be4a8a4355a3960e4210cc517026243e20cecb61033a367c6cb82191b56197468a83550b7908666cb8ac90432350c5b084b9192a00645f089870cae36a44408c4308363ac43c583030eaa47c404a930c86ab2d8410c8d43159212e464a8997055212f46c185d1174a310c19e840b10861fa49da421996c2367c0ce8b61079a0d542e484b90a0236ac3538c951592265c6cb82050cae36a415484bd0766360c1ea85d108122e943cc8c431f363a8495c82188a031a043538b6129de172468a81710a011a063538b610b8253ba30cc31f039a178e3a987551ffa1e7c559834e8ae71a8462583b728f5113619e8998843335ac2ea886e833b12e464a819d07aa4d441e682191b560f5c62188c3067a2d3c39583bf2386031210cc3cd033a0f5437d82190b8e178c99942199a2a4d443378500833b4d440ce866f043106760ce8997018a140c0fb8f47219a3efc8f880a506a9067637d819d1a861a9c98e419d99be2b249a8853500322f84098844d1bb2371c8688149033a2c5c9368d48889b0f3409886fb279610ac6c18d150a2e11344a8945518861f3c4619281200a3e7c6d445018cb236a225ccb6109724bfa1aac3551a2912e6280801917c22b249e18c4307d236ac35c83d50cc615cc3388da90dba20dc32c87851a2a1f8425c457396c21404331801917c2) (ReplayFast.packedGroup 6 0x1a740668dd502ee06040338ee6851f01dc79880091eca03441478ee708e6440c7b041d183860742239c55310250a3e0028009019a047419e8174848301dc00480050d421a740668dd502ee019c6f3407780120014350869d019a37540808e23051e01dc7af80c901a2033c8bb8f5b019a3e6474b81011c46001434e86a310de3d946ea90370e1a1dc423984bf098a3d8c21c8ae327263c3431f850f102e0704760811700b200dc73782411e9a46bc7ac450f800a032415c8f4d00b6407a239c86f206e1c3c83d80050d3a1a8c6ea92051d520ac47a682d180b6343203bc0c901a2033c8bb8f5b019a3e6474b81011c46001434e86a310de3d946ea84cb00ee3c341689139240a070415882b91d823d3402b8d0c85a303340808e2300120014350869d1baa0a3e0bb8067187501de06680cf01a23e6474b8f65099603248bb8f5b0202388c002886f00f601dc902422b8b36143a03bc077187501ee00286a10d3a1a8c6ea82b5045500260028f650a9200247af82d1051e388c8e7870d0e2e1ebc39c87a30f9a32e47b0855d1dce01ec7348f5d1e1a54ac0908ec108e63cc42ed859b0b66143e72c8f6288e7184453092cb1ec50a3e16880091ebe1524002886f1eca039408180fb02020a3c7ad8e971e623d8404284cb0aba3b9c308806103a61f948e38ec11ed2012c239871d0e7a1f6c73485971e1a14d419b92de88e7001434e8f651baa444c8a981bf05620ad4786851b1eb10b4616881011e620a3c7b0855d070f0604773428f80123d7c07d8e97008a3d94265854919721ec43de907b051d0b462a480091ebe3d9471182d11ec200fca7c42d18aba30ea115c7731eb100f6711886f216500267b2800909ce3d8427590fb1ed1002600480050456388c01e818b1876062479883810ed63b02115c0050d3a1a8c8fd81011e6203ec74b81031eb6013c2a480050d3a1a8c4378f65019237541c0811d0aba50547b0818f1d82070c020916d1ec610e48ee856504821db41688a3c807b00242a4800510de3d94711803d1e6218441158ee7070204742ae91551ec2016494687a70b2e14d4141c019029908ae01e8f3110de01ec7e780c38e2642ca03dc54900f6001201ec549000a21bc06880cd019e3e6474b90370e1a1ebc39c803d1dce01ee73483b91e1900f62a480050d4221bc7b280d1070204742ae91371ec2085c0aa9481282243042178f63076e41fc14140098a920014350869d0d4621bc7b280d1019e03246ea8f5d00123a5c01e8f31020245dc7118f5b05be01a40ed81df1e1a3b9c2ae8f6100ee40dc38687af02aa52042178f6315c62a4c25f847280ef05dc19e944480d3388c01c808510de039485e403d9eba07ec01e8e230206013c211803d1c46040c7ad840505be07540048e97010a1524002886f1eca0334064861100d205dc0c381811d823b9c2ae90df1ec2472c032842f191901a604288d5156d00f60ea80091d2e0214002886f1eca039402f80390c22062c132870d0e261eec3af82e51cda0ef478640099eca03ec07f80fd1c463d6c798840503aa01ea002cf6500ee01a474b80c31ebe08ac0028dd509d6139c2728f691ec23d8c2ab855b09a6493a002c0691d2e002471180fd1e62062c7b286112ae608ac2a480c31ebe01a474b80fd1e62002471180771eca03246ea8005007600f47608f4d070e3d844098ee70abe15645354387845615240348e9701fa3cc40048e2300ee21bc072855d1dce074c3bd422b80d23a5c0048e2301fa3cc40c5886f21663d941158f6109ce01a474b80091c4603f479887170f9a3c22115c0c31ebe01dc21b904a8187002471180691d2e03f4798818b1eca184407f8f5b00ee21bc05b8a5d0e261c5c3af87cd24aa29847b48f631292030c5248403080a3d7437594111ea211e2034c0091c4601dc7b280cd04563d7c1c38177187606247038ec11ec21574034438784563d7c26680c901a201dc06783871e6245dc7ad80091c4621bc7b29037240a1c3438b82b105720ad43d187cd1e9a3d6482d91851ed218fc325903d1ec508ae26680c901a201dc06783871e6245dc7ad80091c4621bc7b2850f206e481438b82b105720ad43e68f4d1eb2416c8c28f690c9608ac288c4e51ec5143e26680c901a201dc06783871e6245dc0048e231eca03346ea81771876062476080690226157c2ae855920e239bc2398f60899b13347b243878012388c01c807710de3d94308826503161c3c389871720f61d7c3e68e6d1e1a143c7af8511097e13141c3451190de3d9407280cd0e76026c2848ec109ca227a287c0091c4600e443782650e2e1f34387907b1eca184403b80cd0996444c530873b11d907463aa8ec0801301dc4378f6501ca033407d81011d2e3cc430880091ebe132c0e881c3037e3b047868755017e3d8c2cd84e50bc239620e8c0fb1d2e3d940048f5f09960404798861110de039488987230f9a1442004c0091ec247e403b400981f63a5c0808f3100ee3d940648dd50a1e3d7c0278009097e13147b1843909ea52eca6a8ae30b363c340df81d10b7a3f140d88ec10212043c4898ee70abe063c87645bd8e9a1f3482b40099eca139c0808f3101f63a5c03b886f019a449c3e387c520e61ef483d873b1d820a3c004846f0a92154c773818f00d10a3e07d8e9702023cc439d8ec101ca033404d828f037e)))) (q (q (ReplayFast.packedGroup 6 0x5dc2d5909109ae37fc0f38c3a80f730ec711401580023812002c015000a3d7c0bb8001187638147114015802a05dc00680699e62079c0b980012786087a022c1891d8100560068f3103ce05dc000801502da437c0108ec1031202047114015808a01a400a40778312388a00acec1001a3cc40f3817700023754830821f12be005477f8287083a0442034c341001a3cc40f38045000a3d7c0bb800100b2087c0a28417066a37e2033c059087610f475e8fe2808b00147af817700023814022404d81da55c404d4045800a3d7c00c800d1e62388c14b805b187606247f18ec0800b3a5c07681770002132c002848309223d84711828d01020a4c7a680251eb60ae4754926d0e423da43bf82e1060d001674b84cb008a112c0268067000a01a40498f6309b610cc22a80190a6a00ac00f81771146052c0978ec080d3388c26580ed001a3cc401e91c1082900160268e231d2e1eb40024067809a388c7ad8e97130e132c38e87bf0f8e203c754904505620ad47a68f691eb208d472582fb055e3d8c31f95d2809b3a5c0348025009a3d3426582931eb63aa439187cd208a3da4936806680d305dc000808080cf381c7b0403d89d613a47b483f11ecd003600683868037132c467400d801a061c760400d8316388c0bb804b0226002600c8144800f00640a440058e2e406a000c0c9019a001434e800d1e62000474b80fb1c46001c0bb81850a023b0419a8051105d001e0008e9701f6388c0038f67001a3cc47b2886f2bd242ca000c0071ece00347988f650c1e13a443780e5010a133428487c50f861f2483d875f0012083404d8001008600e400d8f4d1c460a147ad8305013d002601e8ec1001a3cc400480cd037e167201ecf65000e3d9c0068f310c1e13a443780e50082070c05b8f5f007a4f6c04d403d80123d9406884bf098a499c7b1400d800e3d9c06880cd019e3e640828e971eb60034760803d0e92019c03d8f0d03ba070408681ae80cf00f438e80cd019e03447cc8e970202388c01c80091eca03948a98e91013a3d7c7b184bf24cd00f60068ec1019a033c0688f991d2e0404711886f2112062481b400d8012001c7b385db1e1a077400280cd019e03447cc8e97010a04047118039020a3d6c7b280071ece13a44378c0305be0b6c7ae83b71eb100262cd8009001a3c3401e8e97037e07047988ec1020204140338057052d019e002859b00120034786803d1d2e07047608117000e3b44141403d800e00142cd800d1da23c3400480fd1e6206f47608117066e55e2006cf65000e3d9c2748005019a0ee47ae83bd067a078c7ac800d1d2e03ec07f80fd1c463d6c79890470c1e10143af8a4902ee1402006c00507723d741de8f59000e3d9c0f18f6509d203940068f5b020a040c7988e2300be0b1cadc400d800a00241de8f5901120ee47ae82e5000e3d9c0f18f6501ca003471181011e62183c03384050386083c76081770096441a006cf65000e3d9c274886f0072575a004cf65000e3d9c305803d1e6204040048e97000e3d9c03480c1001a20947b080eb1ec501a67b2886f000e3d9c27480091d2e00f479881011c4604147ad8077000a17642a480c71dce41b47ae82df00d101de4c387ec807b3d940038f6709d2001407280cd0c1e075c03b8f5d007a3b9c06385d90fe21d840c0820a818f001c2a78f66816f132c9ed911280ef001c7b38f6500ce08342028f5b020643cc7114067800e3d9c7b2886f2bb61d82004cf65000e3d9c274800501ca033407d80ff01fa388c7ad8f3100be183c004803d1eba108c20282df041a1d64063862111c100f608e81d720da0e042a4816d0bb205dc3f88761041500267b280071ece03f4798860f01f603947738de7101a1d74844803c800f00144378f6501ca002403b8f310ab6001c7af80671c46090452e803f0e1a1c3c389874520f61d7c0e88f0d016e444c104820b1d2e182407f82f11eb6166c20281b11eba043c2ac40b7800e3d7c437807700ce09047118a5d0e2e1f34389875f000a0024798855b1eca039406b8e9701fe3d6c05b82f10c1249541078f69080a21247ae40b781ae3a5c03b8f3103a23c340de8ec100a2001408b80071ebe019c12080b710de388c52e870d0f463d94064859b1cb23d8c21f91d3116255e20e8c0071ebe21bc03b80670482388c52e870d0f4600147b280cd024206ec965822a81af001c7af886f00ee019c1208e2314ba1c343d18f31000a3d9406681bf03a23c347b181210376166c72c4067800e01dc7988005019a03ec74b8067037e070c7868ec102420cdc0dd804b11620532033c0071ebe3d9407d8e970996040c7ad8005001201dc798855b10de444c38c87230e8a1f348228f6900ce41b41dc88491dce035c7864067820601dc4378f5b1e623d742118a6c800f0a3c71180fb1d2e040c7ad8005001201dc798855b10de3d9407280cd0c22019c0df81d11e1a3d8c03d84e5160a0ef4000800711763d62033c067051e388c07d8e97000a002403b8f310ab63d9488687610f9a143c28d843708723d847b184c5224d143e7b2806700ee3cc400280090ab644343ad907b0c220a3c71180fb1d2e040c7ad80e5223e026c28784c508723d8a2adc1d503a63d742acd06d1dcd146e07d8e97000a1a7435180c91baa010c0208f4d1d82045c2b2406780ee3cc400480050d42) (ReplayFast.packedGroup 6 0x9c7738553299e1f5c3d7873909e652047348f670ea63d8a013c06700b2171401c853f023222c468085351ebe10c42428609000a000492b93311e623c343068f6721da063c711803f01de01d438787130e0a1d7c0138e6d097e02da02cc0591d2e01dc0b98ee680ef00e47af84850aa609242a9815108d600e47af8067000a15ac2ef85eb017e3c340788f6480b33d9401c8f5f090a019c30484e701ae03b408b85091c461f1c772907329063b9a01ccf6500723d84002800109ce122402c809d0f8e1f0c84480771ec6030c74b90371c463b9400381991dce3cc42a981d3025d030e26985a0813b00e47b08059013a122427380670c12031c71180f301861422063c0391ec2016404e800703323cc489380c3897e2dca04ec01921a101de24480670c1200148399089290215242a980c71dce388c92b90371e62047474b40599ec2122427380670c12000402c80330872055c7b191711d2e03b4262803d0a12388c3e3809d20e609aa02cc5351ec2122402c809d1c4603cc08180f30912139c0338609031a142474b84bf00ed02767b08489018e092202cc53b0a6a3d8424484e700ce182400285490b2e1f5c3ed87af0f8e52047b1807b0bbe016203dd1630c41016627d94a324d212fc74b80ed0a1100e602c80670c120014000843702b200e471180811fa602740c785351dce043c7b286210186165c12487d7285a177c39c80bf00f500e67b2818b1d2e00e40ac843700ce1824002803d097e13147b184f91f4a55cc2748f670bbe120201ec005092a40dc38b87cd0e261d7c387907b01ce019c304850909d213ac2728f671ed23d8c96580930e563c347ad8e6d007a3cc20c5c0051eca062c71180f3092a1bc40c6418b886e019c7e98a0282b310dc02c8005000200c40158109022604547738f0d03b2062c74b85a1021e05643a187cd031a388c040936908c906367b280010b42019c30480f3092a061a0c5c43702263b9c08a8f0d03b204240338609000a043c0ac873d1f9e1d743898e6d1e623f4c7119037031312547b2410382061f1a08bc0670c12001408b4187897e134c288850881333d6404c8f5a830b3e942b1417382260064abc414b897e131c77d8e9680f3388c0028078825f1ebc39c846f002e056208ec0f7000a00042d084bf09a63d8c2729114822f473c38b87cd01ae20b2081ce23000a42ea078cfd11971035e00084bf099602da064c90d1345019e03380c91ebe035c71184930a2a367499f803f195e31140938005003201e476a87150efe50645fd8103189a0c9c7ad865f01e20c32081c32f1fe2402a06bcf651fa63cc40338caf031e31140648f5f091e184466980d7294240bc06d933e81af3f4c798861101923d7c2478067195e063c77380d71ec2520c27390730f8e29ca06bc06700324344a1f40c98192016403382828193019c523409d803255d2033c127000a14d47b280671ec2027477380c30192388c07980d7086e040c4fa8141034e2e3c54281fb021e165c3eb87a70e721c4c734903729be4bd40e2410f8a92153c24084ff1ecd040e0338f6101ae10dc7b281018c1650fc7b340d78192388c7b280671ec2027477380c30a6a00147af88b1239e1c3439c80eb0c220304798854901ad03ae00291cf0e2e1f3438987a70b2e29842a4890281933d940338f61013a3b9c06180611fa63cc407b861103a6241c0758f5f019210fc0ab8d231ec503ae7b280671ec2027477380c31fa63cc4308890703a603dc030843701930a4c9368f5b1ed2495427582e10e0d030e0308001091e12547af8e23051a0a4c87d8fd31e9a3d6c7b48f3101f213ac170861103a6399474b9171097e134c873808b1ec502767b28001013a123c24a8f5f1c4614ec29e818f145d02767b280671ec203247b3860b000a27d40c780c31c46027423c40c9a23622c47ee40c39ec63d9c4748cc52662522204ecf65092a019c7b08535000a15242ae8f670c1627d42cb818d0f4e030c79840679eca000403380c90c22182c7988f6703d60634110406780ce027429085491eca122423580011dce15ac2b485cd0d861afc0758e231fa6012c0408f31028218441598b8f19aa2ffc1ee832f06d503ae002928d08e63f3c79880d79cd2176c7864067813a15247b2848909ce11ac0028001242a019c773856b0bea17c407182d905663cc47e98e2301e61ca495681df1e1a3d741f292d880cf22c402c9215013a3d9400080c90c22182c7988f6703d606343b585f1044e019c07183eb06a9032604e85491eca122429a800513ea165c0c787a7251a388a04ecf6509120004124854d0aa602747b38ee7027e495c0fa91211e62184448480c91162170466785150c0a335427d85031ed21994668827b097a384a064c7690bf9031e2a9809d031e3b9a060c6110c163cc47b384ff1f6d02de2d08e9680ef001481b87130e2e1d7c3e680770a9a154c7b38ee724ae3cc43088e6d224e3c342628ae31ec501de00290370e261e9c386873900ee165c7b186110c163cc47b3925715c601ec773409f8c1655ca04ec54d0aa63d9ca1b8ee680ef123403b407b9cd23c3203bd025206d01169e18172800b00147b2400d8292051408c853e800b00140bb8c4f000a003479880771d82424402885ab1c4601140bb800100f6079c7228faf0bba0882022c005001a3cc40008dd5008a)) (q (ReplayFast.packedGroup 6 0x5474b8077000e3b042698f5f0a6e3d9424794e509aa0104786843f15023d7c7b2848f097e021c0038ec1000237540de8f3103d637fc0c98ee700c20764149926d1eb6471c7b44077800e3b0400a8e9700d6134c7af8f6529ca12fc0208f0d021a000405480071d8214dc023848f000a01240298e231e9a473c3878705208211648b0824d161501ae00a8e97000202bc0038ec100d63d7c27d80411e1a005474b800500020ac403b80250092014c25a93931c463d342cd863f09261f74798829b05b20a8c7ac822f053a1dd4844809c80ef005474b8001015501ae00a80791d2d019e0108345108602a2020c0151d2e024c0008f6500823d9c27d85b303e2038c93482d91ebe123c96580210066048405580a91ca2461c25f82b11e8e0bcc7b48f5b09d61e02020c041002a3a5c7b2801b000e3b0477d84d31ebe539429b848f1501010600a8e971eca006c024860b09d2024c0038ec1000a000477d84bf09a63d7c0238537091e010428487c720e61cf43d487db1f92403422a84590b323d84773842f01b613e403591cb071501067b280151d2e125c00d8efb09a63d7c24780071d82011c25f87090c1613a40d58005016a02cc07b80f91e623d6c03382c305923b9c7ac8f4d0a9e08bc1e9851d247d00560038ec1002a01047984015800e3b0403b8f0d0382005203bc07700363d9c2d98e2310623d8424681eb09f6039c7b281230e663f2c04a8ee680ef20c47b08f65091201da04cc0071d82001400081e703260204010804f02de3d7c4c8955e80ef3d840038ec1000a3d9400a80ed03823c340338ee7012a02647b3860b00ed02662d984fb0b623f2a04ac55309ce00140008dd50c1201dc7b3829b0c2e185416c81ed03be1b541d78f5c80ef139c27990ca80cf07943998fc11f62046c9388970809b001c76080418386005200dc0071d82388c01d80051f523d9200bd02500e900567b280ed000e3b040208005002a3d7c24785372226006c38e8017045900567b280ed000e3b040208015086e01347b184c509ca026c39187cd02021432026c831002b3d9407680071d82010404a80051ec21224273804d097e13147b18093087202dc798801500ee134457184f529aa3c342a0859b0132388c0338a52813310e423340779eca3d842448f670a9a092200acf651ec2139c0038ec10082122402684c51ec610e405b8f31000a01dc7b3856b0c1655cc7118193002901de7b084e7000e3b040208489009a13147b18439016e3cc425f80ed000213ec26884f529aa4e4c14d81eb116a18fc16c91571e9a0adc7ac90d300ee026205bc4e7000e3b040208489009a13147b184bf01da001430890570f921d7c1058e6d03ae3c345718f668133388c7a680051ca63d6a03cc00122e101de48a8e9701da01dc21c8f6109ce001c7608001009e020423084bf00f2064c798873b2146449a03cc5491ec2024c003800500023b9c2b592c1034613ec14d82d903da4ab40ef8f0d1eba0fe4728407789123d82033c0071d820704086870d0e1e1d1483d81b1000e3b040e0800103ba076c7b38f5d09f6466c7ef8098804f009c21b8067009e1192033cf65004e10dc23c8f6300ce388c07980071d8200ec30480051f6a42dc3e34067897e131423080551d2d01160029572807b001c760800503ea07ac0f88ee71e623c340de880c8073473c85c8a60804f001c7608f5f008e3d940008537091e009c773810b007a3cc431081d309fe1cd40e181bd1d2e3c340f891650c461bdc01c403d804e3b9c7af8f65091e001c760853708f232b47b1854f09823d9c64d861509b1009e01381e7007a00fe7e08193008900f67af8f65091e001c76085370c1203ac71140398c0e166c2d992731ec5009e3108f311ebe3d9424780071d8214dc01381a9150207d40038ec10002070c0de8e971e1a012405591650e661362013c0071d820014a2489a5037a3c32003c00100ce00e47af80271ec2001c77381131eca035c01f8ee51c4600f408b8e9709d21394046805120b255e47b38f631f5e051c2ae843f0732354201fc5c51a0214fc45892570c42188c0fa86f71e85001e0138f6100723d7c00280770066045478680b7000e388c01f80790e1a1ce40878e68800f01dc0138f6100ce00e408c8929000e066431080c3806650fa05bc039016e3d7a03bc0391ebe01dc05bc48f1ec901de0a880271ec200e40338dd500ee3c3405b80c31c46012c00c814d0b8a340429f869b0d46188427f93c681873cc401c8f5f00ce1824002800100de01640d387130ebe39b474b808d00a241642d08147028a055c72780dc816f00e47af80670002375405b8f670c2e07ac30a8f6501ae030c711803d022e3a5c27590590b423da474d82cd238655e444282888187012c0cc8008816f01dc78680670c1200142a791eb0e863f3c3ef87130b2e14d405b8e230332001a05bc0391ebe001404ed1cf1ec901de01c8f5f013a3d9c05b85db116201dc0cc8e231eca13a408b40b7813a3d9c2a7815100723d7c0338609000a3cc405b8e23034e016438987a70b2e14d403b40b7809609246808282813b054401c806703e24b2c2d880bf1ec624a42cd8077013a069c0258282813b00e47af80670c1206647b28a691c4501de0a4814700ae3f3202cc03f04c9009e01c8f5f00ce1824002848500b214d42e2853f0232) (q (ReplayFast.packedGroup 6 0x601e8049008a005c0058f31000e00040f5855d034a0882024cf65007a388c24a8248808b182401e8e231eca00547b1801721f63da427880071d8200ec022403d802e00f421b800b1e620004027808103263b9c08780071d82042c00a8f631eca1394045800521f60a341498f691e9a3d6c17080f90f6640e40f081df1eb23d9c7ae84ff233500f60038ec11ebe011c00a8f6308663d942608537091e11543d2873924e6166c00b800b1e620014000803d13de326c47d819322ea136c773900d1ece07ac27f84210bfe08941f78602807b3d7c00a8f631eca123c0038ec1008e14dc939859b0982005c4c894e524f203046504017809200f47b0800b1e6200547b180071d8200147b2804d1f62388c507803b01e6005a026c00b1e6200f47b0860901323d9400a8f631ec213b47118a0f00b101267b28f61007a002c798804d1f62388c24680071d8200ec00081e70442152c2a88549002a3d8c21a84ed00ca022c002804901e601647af80750af215bc386870f0f5e41ec82094cd00d205d48d681091e1a1c0409a91c90c560cc474b868f103239cc3c1879106ba307ca64911080d33d8401e800b1e6201347d88e23091a00140038ec1007603cc03a870d0e1e41ec3d180491ebe00040f38221044a37540af80691d2e490c02a925d082238aa034c00b1e6200f40f38f61002a3d8c0038ec12392131478694d3208501367b0854900163cc401e80151ec613b43048f65091201647118193009901660058f31002a3d8c0038ec1000a00ec079803900ea3d7c38b87cd0a1212fc2628e731d2d01360058068807b3d8477385531ec200547b18ee7007a013402c948080c3140c37590cc80b312247b2404d800e3b0408580151ec610d4276800500021ec43da87bd1f9e12744228e692a563d9c7868f5d011e3d1c1dd922c809300547b18005239e03cc38b87cd295500f67b284bf002a3d8c0058f31098a130474b8e731ebd002e000804d1d2e01247af800b097e45c2005c04d1d2e01247af800b1eca183c2e681fb000200f402f80651c463d8462784370c423f5407080df12ee502417b80db12d100f60058f650c1e03dc00a8f6309de075c04590e7009a3a5c0248f5f00b200f487d8f6905c20b9c7ad8e211eb100f67b28f61091200547b1843520e63d9401e815480b3002c7b2860f01ee00547b187c71f6901260268e9700163d9430780151ec613bc0eb80071d82001421984c10072388c2478019008e112c07b85090f8e1f243d4875f08aa082c0988421171d00f62a6800b802a3d8c00584e51ec9002e7b381fb00b23da4005876f1c463d94026806b1d2d002e02c8f6900de3d740ea8f67002a3d8c04580071d8200040058e23007603bc132807f0e260b943af91c3007a18447b2400b80de3d7404a800b00920b7c03c400b9ece07ec00a8f63000e3b04030800b00ca3b9c7b08f65009a3a5c03b8f5f0a6e130404d409581ee3d92024cf6700b23da4281806f1eba075400a8f630116001c76080010e5a1dfc0268e97011a012404a81bd01523c3415881f101c60bd41848f5a812b075400a8f6301161eec3ac8005221a3d9202cc059009a3a5a03fc05f00fd01667b381fb00b20624711806b1ec901660378f5d05da075400a8f630116001c76080591c46017c01d80ef00ff40d4132405980b23d7c0378f5d05da3d9c0fd800700ee3d840328f65002a3d8c045800101ee1844a7387cd030e45c203bd11b16e101660378f5d05da075400a8f630116001c76080050a6e01647118077001601947b0809500fe3a5a04dc0151ec610cc0038ec1008e001422a87a50f561e8c39b849b0266166c0de93311e1902562638eb680ef00547b1808b00de3d740ea82ed00b2388c0038ec100ee12147b0807f1d2e03a426395330e4d01fe7b381fb000e313c88c952080ef00547b1808b00de3d740ea82ed00b2388c03b80f500f30a4c7ad4077802a3d8c04581d505da01647118433000e3b0429b804720ea1ea40a5845480b3017c24980ef206a0162037c0071d8200147b2861100de388c01d957280df00547b18f671eca03dc0268e9703f601ac03b8f6100de00040468f4700f209f4a6690730f8e415a03cc1fb009a3a5c00c8f671eca03dc308806b00ee3d840328001011a3d1c7b480151ec6022c7ad925505c202b43e5877f06160c1c14681fd122e3d3203bc001011a3d1c7b481f7002a3d8c27f90cf1eb223ac3008f5e80d7001c2478489189e3d7c7b0911b0345010640e92470ef100fe3de8e590b3614542fe4027a6ce17f200dc48309ce21142aa87430f72449200ac06b002a3a5c00d8049007e3d9c0208f0d000e3b0400280010156134ca728f651ebe123c305853700ee165c2a4854f004e3b9c03f8fb1037a3cc203bc60b09d2123c0248001015612fc0038ec1021a00143ec87d70fb6410439c87c72212403428481bd1dce03e4798912f1eb501ae00a8e970036012401f8f67000e3b040008f610a9a02ac25f84d31eca3d7c65c952f28f9006e01f801b1ecd00fe0038ec100823c3408680151d2e00140008dd500d612fc26984d51eca3d7c03b803f1c46473c079870f08321c140de947d1e623d840f58dff0efa069201fc06b002a3a5c2698f5f1eca12fc0038ec100f23d84a3e87a50f521ebc3e394831972449c77385491e6207d401f407980d6) (ReplayFast.packedGroup 6 0x3e748169191080e199c3349438816b2af404e40b3879a19ea057cf910dea19bc87a8fbf06ad02b65ea8b7f179e036c9ba86c110561e84857809f87be409c1ab409d95b6197c5e7409b879a0c4c27e4099848e044204bcdc513c9025618f81cc80cb0194579407f897e025a022c6f9251d00fe4e989d1215e26b401f804513a900fe04889c3007e20cc86b807f0b9a07ec4e685d1139e187c4e3407f8122270c01f807f1066198c2e692af138d02469e180da80ff274c4e1803f1f3901e65658ab909322a5a03bc273146901d6696858b1991017e00c8b9480bb0cf433c40418df600ee30a80c50d09009e30a805c802b005401d86cd003201cc020805f00460cf417c80270b6602f2013c5c3004e1362039c0271fe5017e01d80150dfa3392020c019004e00ec0398124804f170c01d86fb0dea0354013845b0a46057400c90c508ba01cc00a86fd1c264eac67287f713e1009e01d86fb0b861bd406a86cd004e017c156807700aa14c449992350cfe38ca013c5c3008201e402085c300761bec37a80d5002a1b3403a86fd0d92384c23280d1006a14bc21e8b3d004e2d94a2981b480f3015426e40418032005401d86cd0dfa12a403980bd0046394402082f880ef170c25684dc80eb00c49e7407380761bec37a86fd0d9a1b2400a80bd0b86035425684a50952394403985290bea12b42548e51203e47cc36185a680e706cc80f83c0809f081457d403b8076017c0274061a6f20f1a02fc5c3095a438c45c847108ea19543298389036e1a7c1ba85b501462b0a027c0150076013c2e1805f07921f8495f8327290a488434b91e123b60f94448405f8076013c03081b500bd01862e18059067a01840398e7707ee1b04174954f1afa51c43a385b10372464c26e84d908b6028c01b8a01047a4352039c0150b8613740348e1280c30cf400a85c30d2a1b442da83bf00c201be8c1868480d303fca2840658a4a30f202fc01516c9013e01d85c300b2024c25284a9017a16cc032804f0046017c54a4065817a024c34e83c700bf07dc18a80610d09013e2e1803b00b202f42d9804f0da21a5c1e2404fa03a170c02c80bd088a005495f86a500830cf4672403b8b8600ec25684a9009e0104222805f0da20ec403286a523ea18c2032c015007612b425285c3009e0104222805f0da20eb403283c900d21b046724069894a12b47c940659caa02448008315052247d42fb81f50bea47b202fc03b095a170c0278041094a024436a86970782513402f86eb1535017e2e1803b095a013c36a8041094a1a5c048944d217e2a6a02cc6a92521010602085b6809f0ed42d986d50d5202f2026c6d10d49010605e8695252100ee01d85c30daa0ed48b985230d360ec43a3403b90a21a5435386a922e606e4abc80150e120eec2e180910b3612fc70984d9019e039407f80fd01461a1487d804d0c7e0ab401b842f0076013c020805f00e6370c6e58dc71b9a372424582df0116139425b40419b7a36c46da8dbb1b72022c27280650081013e38687150f461dfc24f8dd7103a378201dcdc11b5e37446e98dcf00760dec47c849e809b1a9c157803508c900562e183cd009a0054a42804f063a016416b82cf014a470c3424059802a170c1e6804f0daa099c0268059058a214202cc31d0d2e0f346ad82d324fa02947a38684809f00641e68059002a170c37a86fb01aa2144a42804d00d23efc16780a7009e16c401381b90e623c2c1e68fbf059e094c03586fd014a1bec37a923911c636fa035d45712ad01a618e85c3079a1bf437a86fb01aa005442880a7009e01641678e7900320294146915f037252141128f0b0516116c86881a91095016600a85c30dea1bec06a8851014e013c0dc83cd290a029415282a1006e038c771915f08b63112027c3cd22e61a8c72f8530802b01341e685c30b66129400a804f00b21b52027c3cd0d2e0c74a26927f078a433c052804e80b30c7400a84a901263c2c1e682d7297e029c1528036802b12b40268445095212942d980930b860f340188021068a48d4a2683c5219e3efc05282d709c2005436486fd0dea1bec8e2805903650056010801480b31b0c118404d8b8616e402685c31e9616e42da852f10a2029c33b404f879a0b4c16b84e1054a4aaa026c4bd003202f2024c3f7067a47ba022c04506ae54045c94045808a274c06d89d0808b01144e789c513a50116360884707fe452418a403f87aa0f5c46189c0807b16346a040398d5e1fcc31d4017a9ee061200acabf1e5d001e69b800700174b5c69b93c318d234d4599893b11020aa44618d3907aa08fc7ce882b0cc61e8432984071a620c0c32e91f119d60294381400781b634c2002c5c70221000601e8e2300023d7c249803900023d7c0058f31002a3d8c0038ec1132214dc00284c71d2e12fc65a8a750279001601c8005000e00044c88ec11ebe14dc4f7803d034a0584abf80151ec6005c7b384ef0866388c01d84550f4a1e8c24d871f0b3606ec7864017807200047af803d1c46005c0038ec1000a15742ab81a50a8614dc24989ee80733d9400a8f6300023d7c01e8e23000a12448e780390e1a1c3c30487a3007e145472c91e91ecd00060038ec1007a388c01d8017000a10dc000854909023d9427184ff013e3d9a000cf65002a3d8c00b90fb1ed213c401e8e23092a00047b3860b00b1))))) (q (q (q (ReplayFast.packedGroup 6 0x15c02890fd079a3e4409a412f8166007c81893a1024a088c00480e90d7e14841b984bb1e763e4487e80791f7e4a9c0508eaa816740c49d081250446002407486bf00321484353812f01661a84a6c901f068a255c25d80771e7643f403c816d1fde3aaa097c223011a3a94755887881671a9c290937b20624e8400486bf00320f3405980c38b924ada059c125044603a41e684bb1e76390c03c84af0f8204f47558441025d01de0748223036a01dc0928f3a808f00dc80f94fc801301a4004833d01861b0c29086a7016648ec11883970886340409b80190f820a3411182b104f20a1c00089a9090e3cdc70b8eb31e6a011c837413785160022059c13b00d2002419e80c30d861484353923b072e1f041e685210a8a1b2c1cd8319084901a619e91a329e213fc35392891fa9002609b80690012059c19e86c3079a14843538991027e484c19980b323ea418a09bd147001101a63fb8009879a0cf4004835f01861a9c18e82cf05ae4d24034928b154606ec4e540698d861484353923b23ea18c401290712076151405586cb00d10026004833d24763ee419e80090d861a9c05940098186002409b85c9298100260b48008827b18c41188023110504de088830e826b3efc16b4133989e27cc040412f989e121a094c31d282d030e19e80c3247618b431780190d860f343538991025205a40979213006e0154207412f9ab646da094c8c12475030e3618019247618bc31680c3063a0f3429086a7242e418c90b829f1cde4db40a240c38a4205a491b86c30186524a092c47b082500ae0158019023b052429e89f0805700c4015803320c6291a08dc237046a09547f641198b624d849b78540822f00c40108ff9231103b607694c4821f195c6b4410d8cba33ca085c2910c350406080810d02161714353810f1ac6197ca188b42821f0404085810d0b8a1a9c32b865b28622cfa086c57d0202042c2e286a728623bd2085ca71155d0406080858f0af20922080ca790cae0402084c0430b1e0402081c0c90b020922080c98d008503de8b78fba81e71bdc2f783a311ed03c68c980e30dde0bcc34240ef81de26844d78205137503be10394ff1475013e003804f148103b6018802b26d2291a075d1ab12a629340dd40e980320ea206ac66326a1003600685468193010c06489e1012227ea064c9fb0192091c07489f90cbe08a44d840c98a2a27f4356840301d227e400c803f0cbe54e44d889d711860f5406a80c9232103a632b804281cf171c49c40e58c5e09ba070d54d026d03761cf8476818f17bc12b40b38a5609d204dc6c1072501ce37d8e0880a704ac438404399ba336c814804318a604ec5c8807318020cbc0298f57069901ce02193c318a5010e0298cb100862c4c66e807318020cf404d84bf002a02cc6638cdb047e4c0c4108cd70cb61e143e887e3079645145c88f5709e20d3c75f824b08ad02ce2e6801513b24d34666407380e617340218b1327e602cc0298cdd0a72187c5c88f5703f64c02059c043199a01cc4ec80150b5101ce66e804316264a5415d8019279a2e42029ca87013601cc600805318a61a9c66e80b316463332059c09b002a01cc600805318a6031c66e407399b6014c6298cdd1216243c356823f103e20a44158f9b0ff21e8404d84bf002a331c0398ccd2566276436f83db264e0db2039c09b002a331c2e48cdd047e207c7cd88210fc61ab437d8be70a7201cc0d58a1704922ca42ea86630dbe31dc34283d5092e35f48ba8e2109b9026e02185a880a7010c3f085a88087336c66e805318a6026c11f88210f0a336409d8b910086300432c900b19461f847ab409b86421bf4713809b0d42462c331828b1dba3e7204dc71b230d014e02189110a2a100c66d81b50552037466685790492039405988432ad6033c07086730626026c09b91ff1c4e014c34f86990c5a44d41c4811b0ad90396201804319b606d466e8c010d420cdc8c58b910cc655941ca40dd8a2a100c0da80d718023374a188005048e0164350833723164a645c840598df6016405940d785521a5c91480b2818f27645d240598ce6050a021d3c318a60cf466d804327ba031a021ccdd19b61ab436380c71042207c1ea87e31f364a040d580430df6333466c8cdd10ea005466389d90b4619049594043818e0f5494081ab19ba1ab436388210fc60f3443a8043002a44b46668cc7240e32c2021ccdd0d5a1b1c41087e300e62f9c37d8cdd0d5a1b1c41087850086331c2df801500b23d5c08892ef172101ce66e86d10da60f2c1e68ef50b5201cc66380d727aa092206bc33d0d86285c3a393b31961010e66e833d0d5a1b1c119824901aa0f0402183be81ab1ab4363882b0f420f547ce84070cc60352021c6c3150e33742cd86ad0d8e20843f187d10f0a1d44485890f03560eec99880d7196245ec2c689f724c22e447ab8129231e0d3ca7a8ebf0992010c219938a81af05ac05f895e818f33747ce866325fe314c0638ccd19ba3e7433186ad0d8e20ac3d0840701ab0c0ca6840c799ba1ab454380c1840a464205ecbd5016a02445e740b7a27a230a05acbd1015b2f5405680db179d02b60568bd52682207c7cd8827100a2f5c04e80b51726199453e93190cb23e741318b9f07aa005402e86c3176d02d60568bd5268220ac3d0881f1f362f5c35a8b7f013a0ac445488ad016a) (ReplayFast.packedGroup 6 0x50c400488e10af2237209ec05301b6239209bc01910f504be32f80428237021c045808503f103fe9b494e50062046c1d2408d8032229203cc0190169014e02988ef10ee021c045808d12f646043a7900500f2258c07f90a7233a168c44b8959133e173432d86f50d7e453c4cd408d811a01e44b1408d8df621dc0438085025e1fa43ab81c903f64c844a6918f011904be043808b22f6168c4a685cd257504b600a916681ff021c04590a722f646744ac894d00ee267a07dcf2b1e2618e479240df8c723a0a04bc08301c60d8c04380891cfa3c5c7cc80fb01fe0de41bb8e0c80e3263c32e893080b7239432e88d880a7262402986571335014e02d8053096201c2029c08d0116021c03c896300a625348bd87e90eae02148c7887680a701e44b180870116021404b899f10ee014c0e4923f0e9e146480280de80a707ec02940df8b4625642e6937280a7025c4cf805317a6215204bc07912f6258c043808b233a17443f3883b012e266c9e188d10d72519436d83d50cc64d3c02d40978cb21f84497405392f6161c4a680530af62562029c01912f601e44b188bd010a1a9c029899f00ee21dc10083ed11a1014e043808b233a1fa43ab805310ed023600c88bc80b7016c44b4079802a01c6497865d1311016e32f898880530aa448e878920aa194a013c177004e0f2484b83e7207e4f0c19386fd04423f5ca7d8caf01fa44b4038910b298a28840b6805b005101c650688b11faa12d442b897f00e1009e0bb93c3079240fc19386fd17ce1a140a4812d004e025a02ad18110b9005ea65800900aa023400b80791fa6088c0cd885701bd005e02a808d024e005c03b80090a4234041118141033622c409780db008604dc4bf858f1a0904be255833b253604bc2e88839157230c49878bca825f543453d81431d71030e1458110811b023400b83cd063a51ba046c055079a1a9c04680c30a7a179402a893f087a251429e8009079a1a9c0a381b5116e1b52061c08d00aa005c03b80090a42340406188b1025e04dc09e81478162050e32e813f952e318c1028d08827b22c40a08d01024e01dc00480db022241dc123834f0f063e6c4bf8a551a0a33fc6889465181904de7d2861b031e15ac2b48e39277a1a74421412f8086036c6698a8b040a315a046c0550012023406fc0430cba01c2046cf3d011a122479c408d9e7a01e42478f3680f310dc49f40718086036c654405580ee00244c891ab00aa01c42b5812f011901c64c894c523561484004801712be015403881bb00ee0f3406f8079025f315421b8fa508c6016c088891d061d037e4c894c50a42002400b895f23560154038816d0376442c891807701be10dc2318fbf027d037e1e6807980f2158a038c0df24ce02340b294450186079c0748eab1d663cf479f8e8d1e0201c479d408d8c0215aa02ac95f002e00241e6854900aa07d40f581f1011a068c0618eb31d1a3c04770817d2159023607492e9034101564af8077235614844c894c500120f340dd8055278a01e634e85a680ab46ac03b895f0c0613fc004908f276e08944c894c5037614842a084d10b9a005c1e6913700aa118c02d8111249a1a842d34055887a193c0da8055032e01e45458c0518ae339c5d28cd280f306d45678a1b22b202c202aceab00f22a2c54b8ac10a0e3e2a00bcefb00ee00241e68055024e01442d585a1019a5044097801721be023468080c311e6010c88380db077e04dc1628fcc811b24fc13484370279005e02a812f1df6002400b893f1cce10f421b88570086065406d889c802f002402a813900ee1684a0880d1019a014404683cd0a421a9c68088b1017e4edc0a385631412005c01b8443028606540da41439faa110c0ca830e825f01dc00485a1282203341e680e9032204bc68088b1017e4edca5083c0825f168449f8e670a7a10f46a7869d01a201dc00483cd032a19b40da924c80ab023403b8009079a14844af814301d246ac4c8812f01da442c02a80cd28224edc01b81bb086e158c0a3c69d0781050e4af8efb0012050c628899082873bec1118143018623cc021942301b60e320a1c2231df60234a62910b00aa45c401b80cd086e05b439f813d90ae032209bc0c918ae339c6698c050f3a2e52061c12501b6269a03bc077079a030c37c864881870f3435380c30d4e1afc290807702c63f1c09b85c12062467c8ae413780ee0aa400483cd0a4204dc36585410a7e22ac49f86a10872065209bc2a90d7e0f341e783e105fa0fec8608259002e1e2203bc00900ee06d41e686f9225a04441f4932c80ef4e8400c8009079a01dc09e8137117e25f447888d310f244ac197820507aa1e1c1239212827f0f3401292fd143104f635f83cd0df24dcc1f485f30bf617e489588cd062237c410b8044826f01dc09b9369061d04de2908023006a0d0c46589dd0b8253ca097ca5f1321045e50586d880ef045c00f83cd00ee1be435f93730be617ec2fc825b119a038c0508f44822f0f3403b86bf00320024353812f063201149b983e91d92550c2f98117231a283421b946c822f1afc0dd8033022d04d664582ef078504be03b86bf084d02ce1908a0b259101de9d086bf00120f3429080e9044602cca228135026e1bd40979475022a12ec03b873f051a04ca09bc3cd0d4e030a09ac021025f0f3437a947528f102ce059812f003e)) (q (ReplayFast.packedGroup 6 0x7bc08840df8d8e1abc11f8ce10b12197c6a2800916c5033e06786c70d5e1aac8a480cb07b217a49d081070a2a4d3468991bc819f033c36386af109d033e06780df001208fc077858f25aa010a077c1cf1b25037e11f8d9c819f033c06f80070b12145206fc23f0b0a163ca7140cf819e163c28a40cf80121b1c3578d8d0cbe2d4a065c1010cde48341a8835881731a9c7e382d110d2150a02ac6f90d7e0f249b98ea707d2260446685fb03764ec402a40038006471a05ac0031e9d02a6001925e812f000c392408d80061cba045c00320d5022639f819f0021021e043808901160234126809702ee08a4a0f409782ee006450b8102811b006404681770acd022e045865702ee284a045c019215e1a9c043824d0112001437d91951b09021e04b865f010e1a9c04480050df6022a04bc087011b1bec32f808c8113091c37d80890cbe1714353808d01171454554808b104102362e286a700324654568408ba57a04ac8ca8a3c8113091c043c01902ee0e4428a82fe810b28fc07740838b0a04c48634071826216141a782cb20c901b66658d8100da289c2ca8d8a80db01b46c589670b12163c2be8d2f1af6355406e8a0480db036c6c5405b9a7e162c02140558376008409a405385520e244214011a5e610b400889eb00a61f846574053802227ac2168a3109622eb201cc0a501ed006e1fe896d04fe026a008d2f3085a00e450a85c90d4e006c512840317ea53bc1d99431033a28dc1ea8a2d00220146949914c807326ac00d8a25003200fc2018517026228c432f88ff137e1e6c41b819d0c4e1af44ef89b7118628dc1ea86b50022035436e401b802a10b2009d18705520f542058840802327ac09284088007014c00188210235003e0a982148007051c00c800f000621ec32f88b2801f000c046875100b6100c00c94cb00aa02d2001c00300e2003c32f865d110d003e4478661124d000e0388347011a050404280890006003c22e85e71002399c1458e98801f02343c28003048e0d3c093834b0d1a01c41b8800e800702342e4814100e21e14001845d126e0044256800f8fc6021c045800e802317243c2845d126e1f8c043808b09be01441b8800f826e197c2d2888c800702340ab80830f0a023404c8071104e201409e80030b92020c0a08011055a3a72001c0830282026400882ad006e3474197800f0172021c0458127022a044c1a794b1007242440548709227e40cc06880031e0a032c7088f2102fe01b2001c113022a1a9c0a080130006021c325864d09a6509c0a186c314c611e423480cf01f6006c04b8f291dbe3c9c70a85550e21006e344868b003618f2067c05b010e0df41c28f011e46101478d401b801e021c07d8ed71e1e382c7888efd02fe006a04bc6391c1e3c0c76d88111e3d00e60418141055a00dc08a90630d4e016c2018087010a16bc73f864b0c9a03a47459427170611a41be847901be39ea008c32f0d16020c00880cf012e39f408a8039006d033e0a08083010e022c0448f190caa045448240978282020c2538143007200dc08a80a920660f1c06780968287052c02940118d16172404180110286134c01c801c8297036c4634143811602247a983491d85004604280891d260d24008403980a605040418031048a18bc2eb826308d2198c01c413d811a207c7cd8141010604f434f85271a3a175c156866301ca050402d805301b6231c9aa947b131d04f60468785069a049c88840998d460cb41a6812720760dcc80f407180b6023441587a10f0a050404182a900e20e842dd8141079a44b404184bd0b92016c02982a90806022c0448247069e0d2c093832d1086461c71283d50812101c18191f112a64cc42a284d30ca63dc477480290cc61b8c1cf81791f3a2162038c1410f0a023402983cd103e3e6c041809928ea044412391a706960cb4421918703720f5470c91350dc2198ca2180708133014c04c8785011a016c0298403002e0f343f1834b0d1a04dc32e89230af22f9c4924137810e022c2d2895a811b05040418143026e04f449084bd128204f40a1813710561e8449a808d0fc61e14043808b02aa091c9ae834a827b050c09b87e30ea2021c045808522f6052c0a88019029a04f20a5c0870ea2021400c814a82ab0504029805b1286036a0a8c141010612f20a6d18f10cd052e450918f10c904de0a8814b02a2197c09b80870ea202140a641518fc6021c0458941124e45ec00a895a828719740a1414da31e216a0a1c143003222ca0a1c941010e1d4404281428297197c44541418282052c0a6865d1255053632b81408297050432b81410296197c4ba889500a6016c20181b50202161400489468297052c410814682971f8c2e38141010e022c32f8015112a2584a18917b0d4e251a0a0c9830296014c0a6880b104605020a6c14b08d2022c0449323131d052e234814710422024029805b080606d40458089130618a41fb93eb0c89051e08d8052828308fc4c7405b80a6016c08dd37508d1016e02d88210282006420f87510236021c04288b31282050e8c7886a8283208400c8141048e1e149e1805301b6231c9a288b282831f8c029809107921bf402980870116256c8bd8941225a044209ec087011622948bd88a682370244029405b90be016c43e865f11c9016e02d80191136005446f811b11b61724353813d00a6) (q (ReplayFast.packedGroup 6 0x116c05485ff04da006a054c0132a9e0cf412f8b830092090c01b408d80b206d406d85ed011a309204fc62f00620ab41a180cb02b6201a043c62f0062008c2eb405986c6016406d8087143d02362be8002810f0d8c06d805914ee1acc00c8b81065e018c644808724220292043d47712bd018e2c7800280b30d8c0da86b300b21b1c41587a100c61afc04f40638d660d8c06d81b500c60164363882b0f4200e400c86f50cde021c5dd8579015a1a14181840d03f64c82043c0590072021c1b181b52586049c906866f1561021e088805906c63a7c0da405980b20d8c06d80870222091c00c953917bd021e3598019262601641b180db17be021c0da8785268a091c10a408786c6036c02c8ac716be403c410882b0f0a1e840439345057610340fd820525a2364a043c01917bd018e02c836301b6018ca9c92c3048e049c0888da10072172445a80030afa0382031c3630032036c5ec405986c606d431f86b307ae01643638f9d1066464440f882b09ee075c3c787a1080e0b8407a866b0f2e1fbc04680a900c60da202cc363010e0164850940280b300641eb836301b61acc7ce8833232219a433385cd03f6075c07a861f0222091ca9c8ba1115e0162043c0db07ae1acc0da86c71066208440f882b0f0a3e6c3d08087260e174455a86d7027a006452b40878d661b1c41587a107ae3e74333866915763e24203820303fa25a435986c710421e1403c81cb0115004e0098ddf000612242478ddd010e376a009c2950025032616e8764810f004c35390aa8027004c0018087091a12546f240138006021c00986c90d0a43ec6f140878006004c36486851b7a12242478db921f636da02cc6610115010e082822480270a4c1488db31bbe1254001c0430006004c06d8019019e2084776865717262a2447f8cb300120402001c01301e6004c0978059010e000c06480d514790326009812f00b2021c06780031042032406ac8c307aa03547ce40c98df60064021851515a216a447f801501ce2c2c9908a1721ca4d32001c0430cba004c35680cf10561e8441487f9103e3e6c28a80c910fe2c4457b8a3d0b5240447f48205002a0f6c58792b300063eca064c013019e208400c80c9020e02f465088ff000e002419e83cd002a09241198cc4820f004c067882b067a0aa42058106819329fc00a88c315063622043c515002604bc58d8a8d0086033c41080190d9e23fca718009123e272437d808701924c84109935080b3004c0488042802701649e180431ef6004c1e68be7196a1454673804300b2006462b8b95151623fc3cd88371bea03de37d833d118625cc0ce83d50d6a1b7406bc6632349004e02c8c57067a03dc6648cd31516436428a804319ce17446fa80130d6a067202fc5d10025016602f80d7180a145467386b901ee33241978059196a145c347878308362a2a06bc0430c4e067202cc0590dfa43641e68b1900850166602851519ce315c86c804301ee332402c8cd30ba24f3432b82470452338a02cd0d9063a14541e6804301ee1bec32b8ce30552035c02c842b0d420d14717944b153d03de00a891a81e7036c02140f1a5f2366206fd09b0073145401c804c81970d0c63f404d8b12037a01cc039009a0ffc039914907fa032c2e388fd07b248247cc80f68073013401c807302864a8407380c78b8e1bdc337868501e60ca4078404d8072031c02680db003232da026c11100720ffc37b88fd00e60132063c11100721bdc47e8073018e0ffc026c2c107ee1bbc19e8073003228e441a8049037614cc7fb804d0f29031e06381370222091ca9c80db293d04de01c8b1c818f0f640a14039818e553c06383fd00e645244ce83ff11fa3efc07194d10072044413c805d0dd60312063c6f700e6050c1ef920d0cde031c3764073829604dc0a08073003205343608ade829b052c09a86f70d32171c950866f0c9e1a1425383150bde23dc7ef90e0828301cc0a086c10d7e036c0a68c25155604c4961407380e605360a085710a2901ce35f81350296359432e8cfb0b8e1bdc33780730d0a14543628316829704d4348814b029a0f3472b414d8d82050c5b2414b8d82050c18741478f064d120a1c0c3036905060a08d3f028604dca8b41438282067409a88fd1a5a1b0460f86bf1a4a00645d98d3f0c4e2a9c3c1934a82831b0435f80db145504f6088900314cd04de34c866f231504d635f8c448237043c061830e821f19bc9c7401f805a007c13040c38852030c28a836f0736036c8de937f12be21ca061c32701860e9c61740c38032052419387e1018630ba083c81500123132081c58f0b0634b207dc2fb1f0619f2070cd61021e03ec0818107143a0674067882b0f42207c7cd80e118f622044618d6d0d760f5436e90130cc64d446ac410782060674067882100322ef455688ff1a42067442780fb12aa1bec32b93512642084c6b4410381b6067207dcb410cbe3582070cd6101220672052cc6b014a036c63840a5a5ce31c499480cf0cba207c62c8f9b014a001c63689b71186005463983d5229a319a052cc6d18d6189c9948c7100322dec07d87b7065e2fb406783cd10421ffc32e86370cae31642258c6f08563eac1548693014a2f2407040fb98d6091c99482b10cae191c63740df8b1e001a067c0cf0d8e1abc358823f1ada033c36386af047e037c6d040ef9a02) (ReplayFast.packedGroup 6 0x1e143e88f9b2132359400c840301622b145ee80151a1e459c00b80231a7e133c75f409780622c52011cac5026234fc01194cb1b21008e56281311a7e049c2018985040a008c3c1878b0f0a40143fc879b0812103416f91ab00da02646b285cf1f2a429c2bb861309ca06b407c84c3012d026695c801680472b140988d3f024e46ac56281311a7e100c011830f002e058c0b88d65048e369c5ed883c80472b140988d3f025628c44c58099004505e66c88ac516ba459c3f085c9192202c40018177024e22d42bb8d6482ef0c7c2f1930c80b728c4562812b00b6171409e8c9103fe052c0bac61916b904b62df814b0259016e02d8a3082df0054036416d8b0e34fa034cda71d0a01a461e86b902de05b43fa8f9b202a1b6c94e83d50cc632449a781738fc20c3a0b7cda700d230f456285211b22262c5ae916728ae35c48888bdd024e4c3c648865b0792027c6d1416d9b4e3a146c8898b000605b42c88a3100460d0ca2b416d80060f3468780170a0e184c2c881fb27c228c20b5c08d0235059664886fd07c630f419783e91b4e1ae41e4916702ca44b43c18ac5083634fa0b4c3c902821f8469f8d910b0e52cc5184165a00a3e6c1e48b65002a1f840a0806d1d0a34fc6c886db0a2e46fc331892d0d1d05861ea83d7118630f20afc3cd0f0a19646d1822917ce091c9848d3e82bb00645ee415b880a419a085c2930215004e009919682b3004c43041558026244a0a8c01304bd053600994ee8297004ca184143802631020a0c013085504f60098740826f004c341412f8026107208fc0132329041e0098fd8820b004c11e41038026110207fc01320e103ce0098fda81df004c36a40e180261a92061d55311860aa405b8f4706c1017e06d803f807e017c02c8bf280bf00fc024805e817719bc4a7405f807e0164001805f0afa309202fc00300be30fc05d858f186502ee05d8003007e2bbc061859513b5030e37d92bb0b9a06d44af8f55119204e48f393030cc2198c2eb8c0c80bf00fc05d800300b230fc35688c914ce06d4154857d184a005c29094cb0b92085425e83a1212630cc036901f00bd02ee01f800300b2162460d403f800600fc05d80db237900fe00180bb009a4b7401f40bb8fc200fe09d80e1007e036c0018111048e07bc077857d0b1202ec0618c251a02306a061d029268902ee09d80e1022220d406d80c3000602ec9a98d6681df0384001858f1329038601f80db000603840778111048e163ca9c8c3281df038400187e1009903ae37f808c81c30f446f680db00060c8497291bc817716246a0403f81b604ec00180bb0b2a163c2be8589007e02f45dd8baf25ba03ba05dc3270276000c1e885950b1e00fc97280bc81530cbc1eb878680eb1644001407180262c8a036c06d00e20ce2036c06d0df601c4036808d017501c605480eb01c201d4088824700e234a432e8ce88153004c03a80a901c2033c07588210ea201b42e380f31a5204c4038943116964b4415f87d481e7004c06788210cbe23fca188b3081d7004c0368ab50cbe19745218a910b8e50c2070c019178e0064036865f0cba2b645ce80cb8df6023203ac01900da032c06d80cf104201d4088824727da03563c287ff257a0d2c093868b070649e203ac06d01aa01d4913936880eb004c065865f00da171403a80e081ab004c065865f00da171403a80d501c350c44dc40d5805a01b42e280d4819701b42e2807512ba288c065804781aa4da2011d3690062008c0ab89dd054a011cab580ea81ab004ca188bbf01a34b4410980868197004c036943116b501d603a80028177452c6bf4075802602ec03694c700e902ee2ca833881071d940e640758b2a01d2036c08300da32046438585014a320c054865f15fe00242bc8c7480db01b46bb806d1af202ec0418d730152197c0678b49104220ac3ff87a105520cf402b83cd17920f1475089731aea048c1238627070637f205dc007015b1624001406d80c635fc08f80631afe02b432f8b4d017601b4060c0770f1902ee1e6896500322f2c55c8083017630c49878be50532049c6a9801101fe005a05dc33d001220f46a940ad9a5a4fc455c8019179604c41028965015a30c4987856f00da02bc6a940ad91860f543fd40a98106016406d8c2c81470cf472e408d80263922041d3c30146020c6bf808d1af2040c001408da7e2197468184b1023d020e051808d01b630b455a8d29065e020a051c08d0146036c6169539048e1f8408840a39afe4fc41e886fd225a452a046c0191796036c5e340578092023434c8057003204040888247019e207c7cd88210fc61e140518301132a2d6c296868d0a322b5a051c3cd11860aa46fb83f507e600cc3b1408d8032015c04681008137190c8438d10811b02341e6804900ae033c415833d11860aa41ea86bb063a505c06882fd0cc63e7404d865d1b26324c2058ac68137319454c80c11a15023600980490222033c19e932f0602265404686a50a2629945ad408d8d3e02e202bc0130222005c29086c31a1a0b4402b85428093004c00c80390dea02344db83f705d20cf4a3886c11c5a19d400d81110136028c2ff825f170601dc7fb80488147004c2e091952505026eaa783fd136e09b4160809b04ee02ea00dc0130d8226dc1fb82e91c5a553ca3891930cea0cf437a8015225a0bac9e480a322ea)))) (q (q (ReplayFast.packedGroup 6 0x13c9e18c1a809f0d8c02f404da786017a024c005015a12e2005c5c70279001632e800b009a001402483cd01b600245f3809118b615e462e404988060124027800b000a0f345f3804d00160014201801719fa342c06d833d0d621b1c4158a9908160aa404d402b81ea00aa027c04f009a002c0028403002e0402027c403009a002c002801701b6230c1ea88331f3a198c8ff94cb009e01b47a08cf4809f0cf4aa98053234e0442005c0db0032018c005804f0cae0134037865d00d233ba037c039009a0432031c04f0072013432e806f00c62ea2037c04f0cae002c0318b9300d31bec00288c307aa035c7ce4063819e208412380688017033c41080910fa21e14026800b0cba018c5bc896b14dd018e026804f048e033c410800b0cba195c002882b00c601a66f585372579018e19e80bd17263dfc528400b8122013c1238657000a0134052800b0cba033c410878510562e64677834b065a0aa42058a8e809f0444026c00500060f3402781410099013e00280db0012013c080404b9fc217240258063073e14fc1408e4680c704cc62786d309c1013e06d8005063a488c023401d8b92518c00e4047aaa60aa405b80c30742097425386710a0901161d08f0a803f033c40f8f9b1f3a40b47a08663008900160488063000a007c042865d01b6033c41587a110421d4432f8b01148a26ec204840d05be006404e812b01064af2015c2e10115007e06d833d000a011c361801f12be3d54680802b028a03fc8d0824f2879007e0028c27009e12fc00285390cbe036c067882b0f4220843c2875123a201a405289b515aa07fc1a7801f081101a647f9356809f001432f8a410b1a2682023c65f000a507200fc15b0819001605680db019e208440f87e31f36007c08880470072013c00280690df60054036865f16762cbc7b68b290baa167c331849700dd01a602a92d0809f02b402380a50032036c067882b0f420cf432f80af148240442bc83d513322cba023c0db00d2007c08887f7008e197c3198002808f489c0729368803f197c0278019003e091c06d80cf1042197405a80d515a6005402340b5816a006412380db019e20842b092bd277e015a05ac0db003220d43fb800308fa0e7c02480150bfa02d414688d6816b01b45a385d127d1013e00c80db073e20d41238069019e20ac3d088290ff2207c7cd88210f0a1ffc0568039014a197c56a8a4111122cec1a586ad163a1a2c00a863700da112c05c80af009e40449598fe91f660f6c05a40b981ce3eac7ea80030e12186a034d32f000600545df865f0b1e0d6a02ac05f00aa033c40f8f9b073e0cf444983d500d240b42e691a3043620ac3d081fb081202e2034c05f073e01a402a833d11260f5406e821b019e20ac3d081fb081223d450280b98006162405240b186360442057c65f019e20843e88785017a002c4b58a4480ab015404ac04d00050156034805f02ce1b0c00491a30a4207ac9e2839d25060152034c05f0d86006401c80090a4202e402ac7f702210116195806c804715c400140138026011400a81628027004c008802300ea3642011c0af002700640118c910026015437f821b00d20254311406980463244075830e80ab01540228069267d004e5ee8055004632441e48045131602ec03480130b9602c40b2816881631bf415480b123661b6410883748177008c64886ff0436188c0118c91294e02562e3916680ab01540118c910792459c0a0809480ab015405d40958fc24c5202ac01917ba35940118c91278630f41978055012a37b469f8575294e28c204ac06d055201146d386b71b2202543318653092e462c312879281634d3c15486532366100204ac51920a6427441b81ab0fc6053c3c44055808a04b439881168047057402a81fb012a008c968916680ab2b1402a8d3f0262008c0ba4095958a015469f813100462d742018d91016205da02ac02300aa05e202dc1ff02560252023c5c5008d01562e28023008a03e44c59167008e016a011c023029603bc2e28d3e8047008c02a82a9158a011407c806d0806369c6c88e8501622e940e38c3d03563ab2077c055008a369c0b082a9158a03e403680cb1a1e057c3cd883717621a1c07b82191879015602a80bb9aca368c32c8d0f0196364403bc5770005015602280f90806369c02a8e8501623ae461e8009267d0156065830e808b02ec6c880ef1aca0154008801917ba2b140958045192207fc0bb8b5d00ee05b2077c0bb1b2201542bd801081770154057c01900b62f7202ac055061e02bc05d80551a1e03bc3c6916881df01dc8b340bb8dea01cc057805501e60c3c05d83530be60f342e580ee81e701548b340af80aa23f48b38171061d015602a80af00e6171c4c5861c815f015447e85c71316011a02ac01500aa4c5400c8bdd008a32446c8806d158a02c402a8d3f026205dc5ae8517131602bc6d1819d22f218a435e8c3c80ab172400c8bdd029a05e2022c10f16ca1be41e880f306420fa40b5804507c2046c6d185c30fc20154039908c80ab18fc35f842700aa0a2c3b341638032045e07c8c91022e00448b3830f0452009e1458026822f03e464883c922ce0c3c37e83210552045a07ccda7025a100c6c880b101f20f541eb8c3d067a00645ee8163002a008c8b34163958a05dc00a8a0716b903e620180b11b2210243cd87990ea2) (ReplayFast.packedGroup 6 0x222014c1430ddd007e009803f0dea007c046801f11fa05c200fc3d9003e23f40368013003200a405880af08fe02d428c80b7049a036ca968146805300a42e2866f0dea00dc34c864f094e0e3c2f788f703d21bca01bd20d2292031a014d20d00e6452406380d2803b02c412680b4800300ac000803b0182000403783cd008200e489683a100a6011c014874b079a027c04980a709a600dc00e811500cd014e19191b08073000401d804100720cf400480130cba028c04e8055015e20f404d403980de0104a0883cd0251001e283800280030064000803b07aa0104009865d017202c405180df0ff6026a000c0190026000c00a806d00760f540208657001a036c3138053000e00e4123863710061f4c2c1800128a900e61e6831b02a6011c10a40078082001c052803901060814204879b2aca37aa029c3d508a218d400380a50072020c10284090f0e1e641978f9b00d245341fb80528003000405e403b863a0f3437d8159011a00ec020806f05a60b3ca688efb00d60cf486080c480d70f1445593310516022201dc31d007607a4020822501fa47c4015403b8df600ec08f404180f203ac03c832100d65234020810680d701e419086fd00fa087464c806f00d501f619086fd0d0a009c22f80d500f204ec009920b0cae00341b38375057a07cca5382950022033c0a489931bf501e603c8027195d01e600983d124160c8437e92c50db20c940f4868506ea00fa013c3d10dfa009c1d3912d016601be154802a804f009c114802a804f04ec013801080d70a2ca5c40518cba02c201ac03500d500fe32b800c8057003432b8012801b00ac00f80ad00061724002814b00f20244006807d001215dc037401f8cba004a006c079003e0204006803f174a0054064402b805605bc006803f0b360394064807900fe007c0408091040a161c00880ef00fa15bc06d806f089a0f54028840881df007c040800d1d7200fa072c005079a0504015400180025462009c0010025022600080888023000400840df800204fa032c00100c90376000812481b700040ce40d78002128206ac00106c9034e0009166819f000477f40c980023b3a061c001185102ee0008bc08173000467840b78002304a05ac001165502c60008ba6815f000467d40ad8002345a051c00118c502760008d088137000454b40958002292a048c0011595022e0008b84810b00045ba408380022eca040c001192d01fe0008d4680fb0004623407980023662037c0011add01a60008c1e80c7000459c405f80022d5a02ec001160d016e0008b6880b3000444c4057800230da02ac0011a35014e0008d4a809f00045f4404d80022bca025c001168901260008ae0807f00046d6403d8002296a01cc0011549007e000801f1a8e001401580eb01e100ae000830e803f00040b9401b8002197c009400d8002007c006801301be006c6a6401f801a0fdc36088fd0146007c13f805c803f00049ca400d800200645c98acb188e00346a389b308361e2c3e9801f1b3223f4036945500021bdc47e801308a6345c0468bbe803f003430480de801b00140a680010b920c3a002cb65000300ac006801f007a044402f800525a200049b480dd02110006015800d00020134002886d11ce08144b7400d803e00f4088805f00560e7c2e4804d00aa003422d845d00723f4c0c980ed0a821a6c566922701a500e600f803d0222172401580550072003422e925d1cea017c1cf803e801b007c01e81110b920034362805f073e186c001400d807a044400f85c900721c2403e8e750019000600f803d0222017c1cf85c9107e1b1401e8f2d000601fc01c88c50e120a04149800080570014015937e80033a3479a80c9000100ae02f8003000a00ac439403d807a017c00c801f142e00e441a847d051a0a2c01fc857000500f602f82470006001401e858f157500f6067882110561e8401e80050072007c01f812b0b1e265451487f7131900fe026858f00f100f63c28751009a001401c8019069e295c5c08add20ee01e4171930c80730f3400f805f2aaa0cf4001804d0072044400b825b04a6001401e810110e6042474e8449284900f6026801f0072017c2e285c100ad00e600f805f001200e4001800510e500e600f805f0072094caa993688073007c2e48039023d003600f81570006017c2e4801928c621342a3800d0d36149c1cf8acd031e186a01cc01f0072117436680b12aae017c004803d01024da419f8100807b007c2e4805f00121b14001803d073e215a01ec01f0b92017c00486c5000601340028be7134e088c5674039803e172402f80090d8a000c00c8547009627a2015c94b003f00ac002801f015a284200fc0390b1a1ab4027800500320294015801f0092491402c8aa1183607fc06791912056208441583d506621d443c287a111864a041a7840d1a7a06ac32c8251038900e601c8005007900ae056801f007200146a0893d007e014c63580950df6016c356801f05623e7441991910e1613dc0eb802a80b70f54461808d1d01014e00f94a70129007e00280ad009e007c02c8c1a803f02b400280391a82014c003939f163a007c1ea833d0b2628441cf889314b1014e00280ad0072350459a80cf1542013c19e88210ea231ac024805b14220e7c02983d5112628aa029c6fb019e20ac3d08f9d1cb6101a027c0ad000a)) (q (ReplayFast.packedGroup 5 0x264401a803110d1000e0098521003a000c2258033109a0082001c0270032000c0308013003a001c32b800d0a421724519845b243a513c04382450cc6098c08280db0d56189c71887fd0c6d007600180610026005c1e69213013228cc0179456800f009c00480650026005495c81270cbe001c02e805b00e2017a003c65f0052017402d930f0129000e0308019000600240748037044603747968007002e003c015400780260044003801d00a701d406b4037801200544af85c51eaa516ca6586fb28b24aec223955b053e4b3c6ae811909ba04bca0894d101f62a52003c00700a500be01f9213054e479c16a84d30ca9000e02b8027146603b429085c926c2006401788b50026195c006921d28ae479c001827f0489000e01b824524da0a040018f8480c31f840134057804e1f840088019001203a4030895f1eaa0514089805680c303a411180dd1e79015e7798183030238ec7e98f3c806300c41a18fed046a3894a694003800638ea004c01900ae172400480d280af22d402b8d01023a468c86194f080af006c004805f107e01d400840558a424d8494b40538cbe017a028c04101a5013e32f86db00b50126009865f0099011e00c8028804f034c01380168007123400140438b16000a01ec57f000500ee259806c807316b403640358b8201b2017c02f006900deaa685d6805300ec01c80370196022c0158015009e02f4014803d174a021400088c28077010401cc01b009100de0288012805317342e885d300da2d6405d401f812a081402e401580a6007c00a80d28043197c05a401f803e000c014802100721bac37a810b0d09007e01080390dd2007c029943f02060eac2b980048053008401c805301a61bac01d806707f600a4029801f0dea00640238a470d0a55d40218291052600da023c5c90d0a0c5419494128077014c0234039803e008402986f500721bb434c813500aa51ec1d6912d01a500e633780548067113c00140218042438401540218042380c01540218042019c029801f0dea0064015866f07be00e428f8c4b00c21a6c34c81350da60ab432789e309f617fc0fa8003007600cc40d80570aee030a01dc0bd0aee02ea019c013049a017c2bb804a8043008400f866f07be147c34c8852804307c40dd83450066014c00f8fc30076054409a86e505e200842e48e12804307c40dd8345004200c405f808f00a6007c37a86ef0a1604d471b82af077e1b4c04b40298236007c48c80531d4e0fa41e486f5002a44b403980291b29019e4db8055800a014e77b802a807706ec09181210075011e009865f00b100ee7fc80e080733e5c37a947b0d3218bc0bd4037a2aa) (q (ReplayFast.packedGroup 4 0x2a002c0090026197c003800f00b24da40688004801f001c001801b009600f4008400d80a21f84003400b8cbe012a003c0070012034a003c00b0b8e052c009865f00c6001c011804a8017004c32f91d700130104000c013007e0004aa283cd0552230c48e934f230e0f0c1a2800b00120334022812880134d3c338954506ea3efc00491f0801719c415483cd059e003c2368323026e00e4055802501b10026154927d068a0f341e1891d019a0284a69803b203d001e00380150012004c069800b0092197c02d807100b90026001801b23ad001e9e1833d008e000c00d809500c60174004800700be527400f889307aa10243cd88ff0025001e00186c3003600240318059067a001c0b3938d01a60dfc15582710946039c071400980c60e7c003c0430021000e003804100060044004800700a6005a001c007079a000c0068017013235c4519845b0272356c785400d8006001c1298319079a485c9b480268013532c003c003000e257c004801904750026001800712be17147318869046e00b4680823903de20d409c8f551002112c9d082470026148432b800d01ce19440aa8fd50cc6036c355807b0c4e173431b9079009d001e00182470026002400a8019000e197c014805d009a016c02f801f0151001e00c8003106a1f841e481ef00aa) (ReplayFast.packedGroup 0 0x1a00040698009000a004c001801b00ee017a001c0070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35195 : (runProg 6 (evenMask 217) (s35195,get4 s35195 0) p35195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h84 h93 h104 h108 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35195 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z771,Z4850,Z771,Z771⟩,⟨Z1604,(R (R Z5448 u100 100) u114 114),Z1604,Z1604⟩,⟨Z2450,(R Z6754 u28 28),Z2450,Z2450⟩⟩,⟨⟨(R Z189 u100 100),(R Z4206 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z4992 u78 78) u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1817 u115 115),Z5625,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6924,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4482 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),Z5240,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),Z5728,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3317,(R Z7297 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4675 u114 114) u115 115),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1379,(R Z5346 u114 114),Z1379,Z1379⟩,⟨(R u44 Z2252 44),(R Z5827 u114 114),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3551,(R (R Z7743 u28 28) u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z806 u78 78),(R Z4874 u124 124),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1652,Z5472,Z1652,Z1652⟩,⟨(R (R Z2505 u104 104) u108 108),Z6799,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨Z285,Z4271,Z285,Z285⟩,⟨(R u93 Z1051 93),(R (R Z5015 u78 78) u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1897,(R Z5656 u100 100),Z1897,Z1897⟩,⟨(R u121 Z2962 121),(R Z6998 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4515,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1223 120),Z5260,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2112 121),(R Z5756 u115 115),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3378,Z7347,Z3378,Z3378⟩⟩,⟨⟨(R Z594 u108 108),(R Z4734 u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1431 84),(R Z5367 u114 114),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5856 u114 114) u115 115),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3927 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R Z4927 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R Z5499 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u54 Z2722 54),Z6848,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4322 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,(R (R Z5040 u78 78) u124 124),Z1103,Z1103⟩,⟨Z1925,(R (R Z5678 u100 100) u124 124),Z1925,Z1925⟩,⟨(R u121 Z3057 121),(R Z7097 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z482,(R Z4567 u114 114),Z482,Z482⟩,⟨(R u121 Z1277 121),(R Z5280 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2185 u108 108),(R Z5778 u114 114),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3428,Z7458,Z3428,Z3428⟩⟩,⟨⟨Z657,Z4784,Z657,Z657⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5388 u124 124),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u126 Z2380 126),Z6110,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4074 u78 78) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z915 u114 114),(R Z4956 u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1760 u100 100),Z5604,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6886,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4443,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R Z5206 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5701 u100 100) u115 115),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3242,(R Z7192 u28 28),Z3242,Z3242⟩⟩,⟨⟨Z523,Z4635,Z523,Z523⟩,⟨Z1340,(R (R Z5305 u115 115) u124 124),Z1340,Z1340⟩,⟨Z2235,(R (R Z5802 u114 114) u115 115),Z2235,Z2235⟩,⟨Z3475,(R Z7590 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z723 7),(R Z4826 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1579 u29 29),(R (R Z5410 u115 115) u124 124),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2429,Z6578,Z2429,Z2429⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z779,(R Z4857 u124 124),Z779,Z779⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5456,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z6764,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4213,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1010 84),(R (R Z4998 u78 78) u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u44 Z1823 44),(R Z5632 u114 114),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u57 Z2941 57),Z6929,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,(R Z4488 u100 100),Z387,Z387⟩,⟨(R Z1206 u56 56),(R Z5247 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2052,(R Z5736 u124 124),Z2052,Z2052⟩,⟨Z3328,Z7313,Z3328,Z3328⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4687 u114 114) u124 124),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1388,(R Z5352 u100 100),Z1388,Z1388⟩,⟨(R u44 Z2256 44),Z5834,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3568,(R Z7753 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z810 u78 78),(R Z4883 u114 114),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1656,(R Z5479 u124 124),Z1656,Z1656⟩,⟨(R u57 Z2518 57),(R Z6813 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4285,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1058 93),(R Z5022 u78 78),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1902,(R (R Z5661 u100 100) u124 124),Z1902,Z1902⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7045,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z446,(R Z4535 u115 115),Z446,Z446⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5264,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2121 121),(R Z5762 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3385,(R Z7391 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z598 u108 108),(R Z4747 u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1443 u124 124),Z5372,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2323,(R (R Z5864 u115 115) u124 124),Z2323,Z2323⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3998,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z873,(R Z4933 u78 78),Z873,Z873⟩,⟨Z1706,Z5505,Z1706,Z1706⟩,⟨Z2758,Z6857,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z318 71),(R Z4348 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,(R (R (R Z5049 u78 78) u115 115) u124 124),Z1114,Z1114⟩,⟨(R u54 Z1934 54),(R (R Z5685 u100 100) u124 124),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u126 Z3200 126),(R Z7136 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z489 u78 78),Z4576,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1296,Z5285,Z1296,Z1296⟩,⟨Z2189,Z5785,Z2189,Z2189⟩,⟨Z3445,(R Z7469 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4789,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5393,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 Z2391 126),Z6142,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4098 u78 78) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),(R (R Z4961 u78 78) u115 115),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5610,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2843,Z6890,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z336 7),(R Z4451 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),Z5212,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z5709,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3256,Z7232,Z3256,Z3256⟩⟩,⟨⟨Z535,(R Z4649 u114 114),Z535,Z535⟩,⟨(R Z1362 u28 28),(R Z5312 u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2239 u108 108),(R Z5807 u115 115),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3501,(R Z7596 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z739 71),Z4834,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1583 93),(R Z5417 u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2433,Z6715,Z2433,Z2433⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z790,(R Z4862 u114 114),Z790,Z790⟩,⟨Z1635,Z5460,Z1635,Z1635⟩,⟨(R u44 Z2472 44),Z6773,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4232 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5004 u78 78),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1831,(R (R Z5641 u114 114) u124 124),Z1831,Z1831⟩,⟨(R u121 Z2949 121),(R Z6941 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4492 u100 100) u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1210,(R Z5251 u100 100),Z1210,Z1210⟩,⟨(R Z2056 u56 56),(R Z5742 u114 114),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3353,(R Z7327 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z575,(R Z4695 u115 115),Z575,Z575⟩,⟨Z1392,(R (R Z5357 u100 100) u114 114),Z1392,Z1392⟩,⟨(R u44 Z2260 44),(R (R Z5841 u114 114) u124 124),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3574,(R Z7798 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R (R Z4892 u114 114) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R Z5486 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6831,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4290 u114 114),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1076,(R (R Z5027 u78 78) u124 124),Z1076,Z1076⟩,⟨Z1911,(R (R Z5666 u100 100) u114 114),Z1911,Z1911⟩,⟨(R u57 Z3021 57),Z7071,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z459,Z4551,Z459,Z459⟩,⟨(R u57 Z1244 57),Z5269,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2128 121),(R Z5768 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3412,(R Z7413 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z621,(R Z4772 u100 100),Z621,Z621⟩,⟨(R u93 Z1478 93),Z5378,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2334,Z5986,Z2334,Z2334⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4022,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z887 u20 20),(R Z4941 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1726,(R Z5591 u100 100),Z1726,Z1726⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6864 u104 104),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4363 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1125 u118 118),(R Z5196 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1955,(R Z5689 u100 100),Z1955,Z1955⟩,⟨(R u126 Z3206 126),(R Z7153 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z493,Z4594,Z493,Z493⟩,⟨Z1317,(R Z5292 u114 114),Z1317,Z1317⟩,⟨(R u44 Z2197 44),Z5792,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3452,Z7505,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z707 7),(R Z4793 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1541 126),(R Z5398 u115 115),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2404,Z6326,Z2404,Z2404⟩,Z3708⟩⟩,⟨⟨⟨Z156,(R Z4106 u78 78),Z156,Z156⟩,⟨(R u84 Z948 84),(R Z4981 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1788,(R Z5615 u124 124),Z1788,Z1788⟩,⟨(R u120 Z2854 120),Z6894,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4464 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),Z5218,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),(R Z5715 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3260 u125 125),(R Z7250 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z543,(R Z4655 u115 115),Z543,Z543⟩,⟨(R Z1366 u28 28),(R Z5321 u114 114),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u44 Z2244 44),Z5813,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3517,(R Z7646 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z746 71),(R Z4840 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1589,Z5436,Z1589,Z1589⟩,⟨Z2438,Z6725,Z2438,Z2438⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z802,Z4869,Z802,Z802⟩,⟨Z1642,Z5466,Z1642,Z1642⟩,⟨(R (R Z2501 u104 104) u108 108),Z6785,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩⟩,⟨⟨Z268,(R Z4248 u124 124),Z268,Z268⟩,⟨Z1023,(R Z5011 u78 78),Z1023,Z1023⟩,⟨Z1879,Z5649,Z1879,Z1879⟩,⟨(R u121 Z2955 121),(R Z6972 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4506 u100 100) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1219 84),(R (R Z5256 u100 100) u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2095 57),Z5749,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,Z7337,Z3372,Z3372⟩⟩,⟨⟨Z583,(R Z4707 u115 115),Z583,Z583⟩,⟨Z1423,Z5363,Z1423,Z1423⟩,⟨(R u44 Z2268 44),(R Z5848 u124 124),(R u44 Z2268 44),(R u44 Z2268 44)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z4921 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),Z5493,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,(R Z6841 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z308 7),Z4300,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1088,(R (R Z5034 u78 78) u124 124),Z1088,Z1088⟩,⟨Z1921,(R Z5673 u100 100),Z1921,Z1921⟩,⟨(R u57 Z3031 57),Z7075,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z470,Z4563,Z470,Z470⟩,⟨(R u121 Z1270 121),(R Z5275 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5773,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3422,(R Z7446 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u93 Z644 93),Z4776,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1485 93),Z5383,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2345 u125 125),Z6002,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4047,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z901 84),(R Z4948 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1738,Z5598,Z1738,Z1738⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6875 u104 104),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4427,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,Z5200,Z1129,Z1129⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5694 u100 100) u114 114),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z3231,Z7176,Z3231,Z3231⟩⟩,⟨⟨Z515,(R Z4615 u124 124),Z515,Z515⟩,⟨Z1336,Z5297,Z1336,Z1336⟩,⟨Z2228,(R Z5797 u115 115),Z2228,Z2228⟩,⟨Z3469,(R Z7568 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z716 7),Z4804,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1562,(R (R Z5403 u114 114) u115 115),Z1562,Z1562⟩,⟨Z2423,(R Z6534 u28 28),Z2423,Z2423⟩,Z3726⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4116 u78 78) u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4987 u78 78),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1813 u100 100),(R Z5619 u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2865,Z6900,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z344 7),(R Z4474 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),Z5236,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),Z5721,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3294 126),Z7258,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z547,(R Z4666 u124 124),Z547,Z547⟩,⟨Z1373,Z5341,Z1373,Z1373⟩,⟨(R u44 Z2248 44),(R Z5821 u124 124),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3545,(R Z7733 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z754,(R Z4845 u100 100),Z754,Z754⟩,⟨(R u93 Z1594 93),(R Z5443 u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2444,(R Z6738 u28 28),Z2444,Z2444⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z772,Z4852,Z772,Z772⟩,⟨Z1606,(R Z5450 u100 100),Z1606,Z1606⟩,⟨Z2451,Z6756,Z2451,Z2451⟩⟩,⟨⟨Z194,(R Z4208 u100 100),Z194,Z194⟩,⟨(R u84 Z1007 84),(R (R Z4994 u78 78) u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1819,(R Z5626 u114 114),Z1819,Z1819⟩,⟨(R u120 Z2913 120),Z6925,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4485 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R Z5241 u114 114),Z1182,Z1182⟩,⟨(R u71 Z2023 71),(R Z5730 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,Z7300,Z3318,Z3318⟩⟩,⟨⟨(R u44 Z555 44),(R Z4679 u114 114),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1384,Z5348,Z1384,Z1384⟩,⟨(R u44 Z2253 44),(R (R Z5830 u115 115) u124 124),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3563,(R Z7747 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z807 u78 78),(R Z4877 u114 114),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1653,Z5474,Z1653,Z1653⟩,⟨(R (R Z2506 u104 104) u108 108),(R Z6808 u28 28),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩⟩,⟨⟨Z286,Z4272,Z286,Z286⟩,⟨Z1053,(R Z5017 u78 78),Z1053,Z1053⟩,⟨Z1898,(R (R Z5657 u100 100) u114 114),Z1898,Z1898⟩,⟨(R u121 Z2963 121),(R Z7017 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4519,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1224 120),Z5261,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2115 121),Z5757,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3380,(R Z7353 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4739 u78 78) u100 100),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1432,(R Z5368 u115 115),Z1432,Z1432⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5858 u114 114) u124 124),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3955 u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R Z4929 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R (R Z5501 u115 115) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,Z6849,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z315 7),Z4329,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,(R (R Z5043 u78 78) u114 114),Z1105,Z1105⟩,⟨(R u54 Z1927 54),(R Z5679 u100 100),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z3060 121),Z7112,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z486,(R Z4571 u115 115),Z486,Z486⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5281,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2186 u108 108),(R (R Z5781 u115 115) u124 124),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3430,Z7461,Z3430,Z3430⟩⟩,⟨⟨Z663,Z4786,Z663,Z663⟩,⟨(R (R u93 Z1497 93) u125 125),Z5389,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u126 Z2382 126),Z6126,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4076 u78 78) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,(R Z4958 u78 78),Z917,Z917⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5606 u124 124),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2825,Z6887,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),(R Z4446 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),Z5207,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,(R (R Z5703 u100 100) u124 124),Z1977,Z1977⟩,⟨Z3246,(R Z7205 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z525,(R Z4643 u124 124),Z525,Z525⟩,⟨Z1341,(R Z5306 u115 115),Z1341,Z1341⟩,⟨(R Z2236 u108 108),(R Z5803 u114 114),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3491,(R Z7591 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z725 7),Z4830,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1580 93),(R Z5411 u115 115),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2430,(R Z6610 u104 104),Z2430,Z2430⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3805,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z780,Z4858,Z780,Z780⟩,⟨(R (R Z1630 u30 30) u64 64),Z5457,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u44 Z2459 44),Z6766,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4215,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5000 u78 78) u100 100) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1825,Z5634,Z1825,Z1825⟩,⟨(R u57 Z2946 57),Z6931,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4489 u100 100) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5248 u100 100),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2053 u56 56),Z5737,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3333,Z7320,Z3333,Z3333⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4688 u114 114) u124 124),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1389,(R Z5353 u100 100),Z1389,Z1389⟩,⟨(R u44 Z2257 44),(R Z5837 u124 124),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3569,(R (R Z7754 u28 28) u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,Z4885,Z811,Z811⟩,⟨Z1657,Z5481,Z1657,Z1657⟩,⟨(R u57 Z2522 57),Z6818,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R Z295 u78 78),Z4286,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1064 93),(R (R Z5023 u78 78) u114 114),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1903,(R Z5662 u100 100),Z1903,Z1903⟩,⟨Z3018,(R Z7058 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z452,Z4539,Z452,Z452⟩,⟨(R u120 Z1228 120),(R Z5266 u124 124),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2123 121),Z5764,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3386,Z7396,Z3386,Z3386⟩⟩,⟨⟨Z599,(R (R Z4749 u78 78) u124 124),Z599,Z599⟩,⟨(R u93 Z1474 93),Z5373,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2325,(R (R Z5868 u115 115) u124 124),Z2325,Z2325⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4002 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z881,(R (R Z4935 u78 78) u124 124),Z881,Z881⟩,⟨Z1712,(R Z5587 u100 100),Z1712,Z1712⟩,⟨Z2761,(R Z6858 u104 104),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z319 71),Z4354,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1116,(R (R Z5052 u78 78) u124 124),Z1116,Z1116⟩,⟨Z1937,(R Z5686 u100 100),Z1937,Z1937⟩,⟨(R u126 Z3202 126),Z7146,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z490,(R Z4582 u124 124),Z490,Z490⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5286 u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2191 44),(R Z5788 u124 124),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3446,Z7487,Z3446,Z3446⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4790,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5395 u124 124),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2396 u78 78),Z6146,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3694⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4099 u78 78) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z942 u20 20),(R Z4965 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1765,(R Z5611 u114 114),Z1765,Z1765⟩,⟨(R Z2848 u56 56),(R Z6891 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4454,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z5213,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z5710,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3257,Z7240,Z3257,Z3257⟩⟩,⟨⟨Z538,(R Z4650 u114 114),Z538,Z538⟩,⟨(R Z1363 u28 28),Z5314,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2240 u108 108),(R (R Z5809 u115 115) u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3503,(R Z7607 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z740 71),(R Z4836 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1584,Z5432,Z1584,Z1584⟩,⟨Z2434,Z6716,Z2434,Z2434⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3825,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z791,Z4864,Z791,Z791⟩,⟨Z1637,(R Z5462 u124 124),Z1637,Z1637⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6774 u104 104),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4235 u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5006 u78 78) u114 114),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u44 Z1833 44),(R Z5642 u114 114),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u121 Z2951 121),Z6947,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4494 u100 100) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1212 120),(R (R Z5252 u100 100) u114 114),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2083,(R Z5743 u115 115),Z2083,Z2083⟩,⟨Z3355,Z7329,Z3355,Z3355⟩⟩,⟨⟨Z577,(R (R Z4702 u115 115) u124 124),Z577,Z577⟩,⟨Z1393,(R Z5359 u100 100),Z1393,Z1393⟩,⟨(R u44 Z2261 44),(R Z5842 u114 114),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3575,(R Z7809 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R Z4893 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),(R Z5488 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2567 54),Z6832,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4291 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1077,(R Z5029 u78 78),Z1077,Z1077⟩,⟨Z1914,(R Z5668 u100 100),Z1914,Z1914⟩,⟨(R u57 Z3022 57),(R Z7072 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z462,Z4554,Z462,Z462⟩,⟨(R u57 Z1245 57),Z5270,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2131,(R Z5769 u115 115),Z2131,Z2131⟩,⟨Z3413,(R Z7418 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R Z625 u29 29),Z4773,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1479 93),(R Z5380 u124 124),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2336,(R Z5990 u28 28),Z2336,Z2336⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4042 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z891 84),(R Z4942 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1729,(R (R Z5592 u100 100) u114 114),Z1729,Z1729⟩,⟨(R (R Z2769 u118 118) u125 125),Z6866,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4364 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1126 u118 118),Z5197,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1957,(R (R Z5691 u100 100) u124 124),Z1957,Z1957⟩,⟨(R u126 Z3209 126),(R Z7158 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z499,(R Z4603 u115 115),Z499,Z499⟩,⟨Z1326,(R Z5293 u115 115),Z1326,Z1326⟩,⟨(R u44 Z2198 44),(R Z5794 u124 124),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3454,Z7506,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z710 7),(R Z4797 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1544 126),Z5399,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2407,(R Z6330 u104 104),Z2407,Z2407⟩,Z3713⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4108 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z969 u115 115),(R Z4983 u78 78),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1790,Z5616,Z1790,Z1790⟩,⟨(R u120 Z2855 120),Z6895,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4466,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R Z5220 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z5716,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3261 u125 125),(R (R Z7252 u28 28) u104 104),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z544,Z4658,Z544,Z544⟩,⟨Z1369,Z5323,Z1369,Z1369⟩,⟨(R u44 Z2245 44),(R Z5817 u114 114),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3519,(R Z7707 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z748 71),(R Z4841 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1590 93),(R Z5437 u114 114),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2439,(R Z6726 u104 104),Z2439,Z2439⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z803,(R Z4870 u114 114),Z803,Z803⟩,⟨Z1644,(R Z5467 u114 114),Z1644,Z1644⟩,⟨(R (R Z2502 u104 104) u108 108),Z6786,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩⟩,⟨⟨Z269,Z4263,Z269,Z269⟩,⟨(R Z1044 u29 29),(R Z5012 u78 78),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1893,(R Z5653 u100 100),Z1893,Z1893⟩,⟨(R u121 Z2956 121),(R Z6993 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4508 u100 100) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1220 84),(R Z5257 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2097 57),(R Z5752 u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3373,(R Z7343 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z584,(R Z4715 u124 124),Z584,Z584⟩,⟨(R u84 Z1425 84),Z5364,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2295,Z5849,Z2295,Z2295⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R Z4924 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R Z5495 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),(R (R Z6843 u28 28) u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4306 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u54 Z1089 54),(R (R Z5036 u78 78) u114 114),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1922,(R (R Z5674 u100 100) u114 114),Z1922,Z1922⟩,⟨(R u57 Z3032 57),(R Z7077 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z476,Z4564,Z476,Z476⟩,⟨(R u121 Z1271 121),Z5276,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,(R (R Z5774 u114 114) u115 115),Z2171,Z2171⟩,⟨Z3424,(R Z7447 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z647 u78 78),Z4777,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u93 Z1487 93),(R Z5384 u114 114),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2346 u125 125),Z6006,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4055 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z902 84),(R (R Z4950 u78 78) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1743,Z5599,Z1743,Z1743⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6877 u104 104),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4431,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z5201,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R (R Z5696 u100 100) u114 114) u124 124),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7181,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z518,(R Z4627 u114 114),Z518,Z518⟩,⟨Z1337,(R Z5299 u114 114),Z1337,Z1337⟩,⟨Z2232,Z5798,Z2232,Z2232⟩,⟨Z3470,(R Z7578 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z719 7),(R Z4807 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1563,(R Z5404 u114 114),Z1563,Z1563⟩,⟨Z2426,(R Z6538 u28 28),Z2426,Z2426⟩,Z3727⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4191,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1001 84),(R (R Z4989 u78 78) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5620 u115 115),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2866,Z6919,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z361 71),(R Z4476 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5237,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),(R Z5723 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7273 u104 104),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z548,(R Z4667 u124 124),Z548,Z548⟩,⟨Z1375,Z5342,Z1375,Z1375⟩,⟨(R u44 Z2249 44),Z5822,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3546,(R Z7734 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z758,(R (R Z4847 u100 100) u124 124),Z758,Z758⟩,⟨(R u93 Z1595 93),(R Z5444 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2446,Z6740,Z2446,Z2446⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z774,(R Z4853 u114 114),Z774,Z774⟩,⟨Z1614,(R (R Z5452 u100 100) u124 124),Z1614,Z1614⟩,⟨Z2452,Z6757,Z2452,Z2452⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4209,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1008 84),(R (R Z4995 u78 78) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u44 Z1820 44),Z5628,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6926,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4486 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1184,Z5243,Z1184,Z1184⟩,⟨(R Z2024 u104 104),(R Z5732 u114 114),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3321,Z7301,Z3321,Z3321⟩⟩,⟨⟨Z557,(R (R Z4685 u114 114) u124 124),Z557,Z557⟩,⟨Z1385,(R Z5350 u124 124),Z1385,Z1385⟩,⟨(R u44 Z2254 44),(R Z5831 u115 115),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3564,(R (R Z7749 u28 28) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z808 u78 78),(R Z4881 u124 124),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1654,(R Z5475 u114 114),Z1654,Z1654⟩,⟨Z2507,Z6810,Z2507,Z2507⟩⟩,⟨⟨Z289,Z4275,Z289,Z289⟩,⟨(R u93 Z1054 93),(R (R Z5019 u78 78) u124 124),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1899,(R (R Z5658 u100 100) u115 115),Z1899,Z1899⟩,⟨(R (R u121 Z2964 121) u125 125),Z7038,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z436,Z4527,Z436,Z436⟩,⟨(R u84 Z1225 84),(R Z5262 u114 114),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2117 121),(R Z5759 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,Z7380,Z3382,Z3382⟩⟩,⟨⟨(R Z596 u108 108),(R Z4741 u78 78),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1434 84),Z5369,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5859 u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3974 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z859,(R Z4930 u78 78),Z859,Z859⟩,⟨(R u65 Z1703 65),(R Z5502 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2745 u61 61),(R Z6851 u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4342,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,(R (R (R Z5045 u78 78) u114 114) u124 124),Z1108,Z1108⟩,⟨Z1928,(R Z5680 u100 100),Z1928,Z1928⟩,⟨(R (R Z3069 u115 115) u124 124),(R Z7128 u28 28),(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩,⟨⟨(R Z487 u78 78),Z4574,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5283 u124 124),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2187,(R Z5782 u115 115),Z2187,Z2187⟩,⟨Z3441,(R Z7463 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R Z673 u30 30),(R Z4787 u100 100),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5390,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u126 Z2386 126),(R Z6130 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4079 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,(R Z4959 u78 78),Z935,Z935⟩,⟨(R (R Z1762 u100 100) u114 114),Z5607,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2836,Z6888,Z2836,Z2836⟩⟩,⟨⟨Z334,(R Z4447 u114 114),Z334,Z334⟩,⟨(R u7 Z1143 7),(R Z5210 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),(R Z5704 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3254,Z7208,Z3254,Z3254⟩⟩,⟨⟨Z526,(R Z4644 u124 124),Z526,Z526⟩,⟨Z1352,(R Z5308 u124 124),Z1352,Z1352⟩,⟨(R Z2237 u108 108),(R (R Z5805 u114 114) u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3498,(R (R Z7592 u28 28) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z733 71),Z4831,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1581 93),(R Z5413 u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2431,(R Z6634 u104 104),Z2431,Z2431⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3806,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z782,Z4859,Z782,Z782⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5458 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2461 44),Z6767,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4223,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5001 u78 78) u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u44 Z1827 44),(R Z5636 u124 124),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u57 Z2947 57),(R Z6936 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4490 u100 100) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5249 u100 100),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R Z2054 u56 56),(R Z5739 u114 114),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3351,(R Z7322 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z573,(R Z4690 u114 114),Z573,Z573⟩,⟨Z1390,(R Z5354 u100 100),Z1390,Z1390⟩,⟨(R u44 Z2258 44),(R (R Z5838 u114 114) u115 115),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3570,(R (R Z7760 u28 28) u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z4887 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1658,(R Z5482 u114 114),Z1658,Z1658⟩,⟨(R u121 Z2550 121),Z6822,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z296,Z4287,Z296,Z296⟩,⟨(R u93 Z1067 93),(R (R Z5024 u78 78) u115 115),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1905,(R Z5663 u100 100),Z1905,Z1905⟩,⟨(R u57 Z3019 57),Z7061,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z453,(R Z4546 u124 124),Z453,Z453⟩,⟨Z1235,Z5267,Z1235,Z1235⟩,⟨(R u121 Z2125 121),(R Z5766 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3388,(R Z7401 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z603,Z4768,Z603,Z603⟩,⟨(R u93 Z1475 93),Z5375,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2330,(R Z5871 u124 124),Z2330,Z2330⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4010,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,(R Z4937 u78 78),Z882,Z882⟩,⟨Z1723,(R Z5588 u100 100),Z1723,Z1723⟩,⟨Z2764,Z6860,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z320 71),Z4356,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1119,Z5193,Z1119,Z1119⟩,⟨(R u54 Z1940 54),(R (R Z5687 u100 100) u114 114),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u126 Z3203 126),(R Z7147 u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4583 u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5290 u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2194 44),(R Z5790 u114 114),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3449,(R Z7491 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4791,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5396,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2401,(R Z6150 u104 104),Z2401,Z2401⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4100 u78 78) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,(R (R Z4979 u78 78) u100 100),Z943,Z943⟩,⟨Z1773,(R Z5612 u115 115),Z1773,Z1773⟩,⟨Z2851,Z6892,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z338 7),(R Z4462 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),Z5215,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),(R Z5711 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3258 u125 125),(R Z7248 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z540,(R Z4651 u114 114),Z540,Z540⟩,⟨(R Z1364 u28 28),Z5316,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2241,(R Z5810 u115 115),Z2241,Z2241⟩,⟨Z3505,(R Z7613 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z742 71),(R Z4838 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1586,Z5433,Z1586,Z1586⟩,⟨Z2435,Z6723,Z2435,Z2435⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z794,(R Z4866 u124 124),Z794,Z794⟩,⟨Z1638,Z5463,Z1638,Z1638⟩,⟨Z2484,Z6778,Z2484,Z2484⟩⟩,⟨⟨Z247,Z4239,Z247,Z247⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5008 u78 78),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u44 Z1836 44),(R (R Z5645 u115 115) u124 124),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u121 Z2952 121),(R Z6949 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4495 u100 100) u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5253 u100 100) u115 115),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u57 Z2086 57),(R (R Z5745 u115 115) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3357,Z7332,Z3357,Z3357⟩⟩,⟨⟨Z578,(R (R Z4703 u115 115) u124 124),Z578,Z578⟩,⟨Z1421,(R (R Z5361 u100 100) u124 124),Z1421,Z1421⟩,⟨(R u44 Z2262 44),(R Z5843 u115 115),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z4899 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),Z5490,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2579 54),(R Z6834 u104 104),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4295 u115 115),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1079,(R (R Z5030 u78 78) u114 114),Z1079,Z1079⟩,⟨Z1919,(R (R Z5670 u100 100) u124 124),Z1919,Z1919⟩,⟨(R u57 Z3029 57),Z7073,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z464,Z4559,Z464,Z464⟩,⟨(R u121 Z1265 121),(R Z5271 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,Z5770,Z2136,Z2136⟩,⟨Z3415,(R Z7434 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u93 Z637 93),Z4774,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1481 93),Z5381,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2342 u125 125),Z5994,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4043 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z892 84),(R Z4944 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1734,(R Z5594 u100 100),Z1734,Z1734⟩,⟨(R (R Z2770 u118 118) u125 125),Z6868,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4421 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1127 u118 118),Z5198,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1959,(R Z5692 u100 100),Z1959,Z1959⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7164 u104 104),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z503,(R Z4604 u115 115),Z503,Z503⟩,⟨Z1328,Z5294,Z1328,Z1328⟩,⟨Z2207,Z5795,Z2207,Z2207⟩,⟨Z3456,(R Z7522 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z713 7),Z4798,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,(R Z5401 u124 124),Z1553,Z1553⟩,⟨Z2413,(R Z6410 u28 28),Z2413,Z2413⟩,Z3715⟩⟩,⟨⟨⟨Z163,(R (R Z4114 u78 78) u124 124),Z163,Z163⟩,⟨(R u84 Z997 84),(R Z4984 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1791,Z5617,Z1791,Z1791⟩,⟨(R u120 Z2859 120),(R Z6896 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4468,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),Z5221,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z5718,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7254 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z545,Z4659,Z545,Z545⟩,⟨Z1370,(R Z5325 u124 124),Z1370,Z1370⟩,⟨(R u44 Z2246 44),(R Z5818 u115 115),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3521,Z7709,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z749 71),(R Z4842 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1591 93),Z5439,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2440,Z6732,Z2440,Z2440⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z804,(R Z4871 u115 115),Z804,Z804⟩,⟨Z1646,Z5469,Z1646,Z1646⟩,⟨(R Z2503 u108 108),(R Z6788 u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z270,(R Z4266 u100 100),Z270,Z270⟩,⟨Z1046,(R Z5013 u78 78),Z1046,Z1046⟩,⟨Z1894,(R Z5654 u100 100),Z1894,Z1894⟩,⟨(R u121 Z2957 121),(R Z6995 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4510 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5258,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u57 Z2100 57),Z5754,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3375,Z7345,Z3375,Z3375⟩⟩,⟨⟨Z586,(R Z4730 u124 124),Z586,Z586⟩,⟨Z1426,Z5365,Z1426,Z1426⟩,⟨Z2310,(R Z5852 u124 124),Z2310,Z2310⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R (R Z4925 u78 78) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),(R (R Z5497 u114 114) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2637 u52 52),(R Z6845 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4307 u124 124),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u54 Z1092 54),(R (R Z5037 u78 78) u115 115),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1923,(R (R Z5675 u100 100) u115 115),Z1923,Z1923⟩,⟨(R u57 Z3033 57),Z7079,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z480,(R Z4565 u114 114),Z480,Z480⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5278,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2180,(R Z5775 u114 114),Z2180,Z2180⟩,⟨Z3425,(R (R Z7448 u28 28) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z653,(R Z4778 u114 114),Z653,Z653⟩,⟨(R u93 Z1490 93),(R Z5385 u115 115),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2347 u125 125),(R Z6010 u104 104),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3663⟩⟩,⟨⟨⟨Z88,(R Z4059 u78 78),Z88,Z88⟩,⟨(R u84 Z904 84),(R Z4951 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1756,Z5601,Z1756,Z1756⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6884,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4435,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z5202 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5697 u100 100) u114 114),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7182,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z519,(R Z4628 u114 114),Z519,Z519⟩,⟨Z1338,(R (R Z5301 u114 114) u124 124),Z1338,Z1338⟩,⟨Z2233,(R Z5800 u124 124),Z2233,Z2233⟩,⟨Z3471,(R Z7588 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z720 7),Z4809,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1571,(R (R Z5406 u114 114) u124 124),Z1571,Z1571⟩,⟨Z2427,(R Z6542 u28 28),Z2427,Z2427⟩,Z3729⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4203,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4990 u78 78),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1815 u100 100) u115 115),Z5621,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R Z2877 u115 115),Z6920,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4478 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),Z5238,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),Z5724,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7294,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4668 u124 124),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1376,Z5344,Z1376,Z1376⟩,⟨(R u44 Z2250 44),(R Z5824 u114 114),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3547,(R Z7741 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z761,(R Z4848 u100 100),Z761,Z761⟩,⟨Z1597,(R Z5445 u100 100),Z1597,Z1597⟩,⟨Z2448,Z6741,Z2448,Z2448⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z777,Z4855,Z777,Z777⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5454,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2453,(R Z6759 u104 104),Z2453,Z2453⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4211,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z4996 u78 78) u100 100) u114 114),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1822,(R Z5630 u124 124),Z1822,Z1822⟩,⟨(R u57 Z2939 57),(R Z6927 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4487 u100 100),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5245 u124 124),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2041,Z5734,Z2041,Z2041⟩,⟨Z3326,(R Z7302 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u44 Z559 44),(R (R Z4686 u114 114) u124 124),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1386,Z5351,Z1386,Z1386⟩,⟨(R u44 Z2255 44),(R Z5833 u124 124),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3566,(R Z7751 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z809,Z4882,Z809,Z809⟩,⟨Z1655,Z5477,Z1655,Z1655⟩,⟨(R u57 Z2509 57),Z6811,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z292,Z4283,Z292,Z292⟩,⟨Z1056,(R Z5020 u78 78),Z1056,Z1056⟩,⟨Z1900,(R Z5659 u100 100),Z1900,Z1900⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,(R Z4531 u114 114),Z440,Z440⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5263 u115 115),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2119 121),Z5761,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,Z7382,Z3384,Z3384⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4745 u78 78) u114 114),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1437 84),(R Z5371 u124 124),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2321 u61 61),(R (R Z5862 u114 114) u124 124),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3988,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,(R (R Z4931 u78 78) u114 114),Z864,Z864⟩,⟨(R u65 Z1704 65),(R Z5504 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2757,Z6856,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z317 7),(R Z4347 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1110,(R (R Z5046 u78 78) u114 114),Z1110,Z1110⟩,⟨Z1931,(R (R Z5681 u100 100) u114 114),Z1931,Z1931⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7134 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4575,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1288,Z5284,Z1288,Z1288⟩,⟨(R Z2188 u108 108),(R Z5784 u124 124),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3443,Z7465,Z3443,Z3443⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4788,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5391 u114 114),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2388 126),Z6134,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4091 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z938 u20 20),(R (R Z4960 u78 78) u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1763 u114 114),Z5609,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2842,Z6889,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z335 7),(R Z4448 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),Z5211,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),(R (R Z5707 u100 100) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3255,(R Z7217 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z529,Z4648,Z529,Z529⟩,⟨Z1358,Z5309,Z1358,Z1358⟩,⟨(R Z2238 u108 108),(R Z5806 u114 114),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3500,(R Z7594 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z736 71),(R Z4832 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1582 93),Z5414,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2432,Z6713,Z2432,Z2432⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z783,Z4861,Z783,Z783⟩,⟨Z1633,(R Z5459 u115 115),Z1633,Z1633⟩,⟨Z2463,Z6772,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4231 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1013 84),(R Z5002 u78 78),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u44 Z1829 44),(R Z5639 u114 114),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6939,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4491 u100 100) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),(R Z5250 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2055 u56 56),(R (R Z5741 u114 114) u124 124),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3352,Z7324,Z3352,Z3352⟩⟩,⟨⟨Z574,(R Z4691 u114 114),Z574,Z574⟩,⟨Z1391,(R Z5356 u100 100),Z1391,Z1391⟩,⟨(R u44 Z2259 44),(R Z5839 u114 114),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3572,Z7769,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z4890 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,(R Z5483 u115 115),Z1659,Z1659⟩,⟨(R u121 Z2551 121),(R Z6829 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4289 u114 114),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1072,(R Z5025 u78 78),Z1072,Z1072⟩,⟨Z1909,(R Z5665 u100 100),Z1909,Z1909⟩,⟨(R u57 Z3020 57),(R Z7063 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z456,(R Z4547 u124 124),Z456,Z456⟩,⟨(R u57 Z1239 57),Z5268,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z5767,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3390,Z7408,Z3390,Z3390⟩⟩,⟨⟨(R Z620 u29 29),Z4771,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1476 93),(R Z5376 u114 114),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2332,Z5970,Z2332,Z2332⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4014,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z884,(R (R Z4940 u78 78) u100 100),Z884,Z884⟩,⟨Z1724,(R Z5589 u100 100),Z1724,Z1724⟩,⟨(R (R Z2766 u118 118) u125 125),Z6863,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4362 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u118 118),Z5195,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u54 Z1943 54),(R (R Z5688 u100 100) u115 115),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u126 Z3205 126),Z7149,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z492 u78 78),Z4590,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5291,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2196 44),(R Z5791 u115 115),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3451,(R Z7502 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z705,Z4792,Z705,Z705⟩,⟨(R u126 Z1539 126),(R Z5397 u114 114),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2402,Z6322,Z2402,Z2402⟩,Z3707⟩⟩,⟨⟨⟨Z141,(R (R Z4103 u78 78) u115 115),Z141,Z141⟩,⟨(R u84 Z945 84),(R Z4980 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1787,Z5613,Z1787,Z1787⟩,⟨(R u120 Z2853 120),Z6893,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4463 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z5216 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z5713,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3259 u125 125),(R Z7249 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z541,(R Z4652 u114 114),Z541,Z541⟩,⟨(R Z1365 u28 28),Z5320,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2243 44),(R Z5812 u124 124),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3506,(R Z7633 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z745 71),(R Z4839 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1588,Z5435,Z1588,Z1588⟩,⟨Z2437,Z6724,Z2437,Z2437⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z801,Z4867,Z801,Z801⟩,⟨Z1640,Z5465,Z1640,Z1640⟩,⟨Z2490,(R Z6783 u28 28),Z2490,Z2490⟩⟩,⟨⟨Z267,(R Z4247 u124 124),Z267,Z267⟩,⟨(R u84 Z1017 84),(R (R Z5010 u78 78) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1871,(R Z5648 u124 124),Z1871,Z1871⟩,⟨(R u121 Z2953 121),(R Z6961 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4498 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1217 120),(R Z5254 u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2089 57),(R Z5748 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,(R Z7333 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z580,(R (R Z4704 u115 115) u124 124),Z580,Z580⟩,⟨(R u84 Z1422 84),(R Z5362 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 Z2264 44),(R (R Z5845 u115 115) u124 124),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R Z4903 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z5492 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6840 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z4298,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R Z5032 u78 78),Z1082,Z1082⟩,⟨Z1920,(R Z5671 u100 100),Z1920,Z1920⟩,⟨(R u57 Z3030 57),Z7074,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z469,Z4562,Z469,Z469⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5273,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u44 Z2151 44),(R Z5772 u124 124),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3417,(R Z7445 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u93 Z641 93),Z4775,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1484 93),Z5382,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2344 u125 125),Z5998,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4046,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z895,(R (R Z4946 u78 78) u114 114),Z895,Z895⟩,⟨Z1735,(R (R Z5596 u100 100) u124 124),Z1735,Z1735⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6869 u104 104),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4422 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1128 u118 118),Z5199,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1968,(R (R (R Z5693 u100 100) u114 114) u115 115),Z1968,Z1968⟩,⟨Z3211,Z7175,Z3211,Z3211⟩⟩,⟨⟨Z514,(R Z4614 u124 124),Z514,Z514⟩,⟨Z1331,(R Z5296 u124 124),Z1331,Z1331⟩,⟨Z2226,(R Z5796 u114 114),Z2226,Z2226⟩,⟨Z3458,Z7532,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z714 7),(R Z4801 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1560,Z5402,Z1560,Z1560⟩,⟨Z2417,Z6510,Z2417,Z2417⟩,Z3725⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4115 u78 78) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z998 84),(R (R Z4985 u78 78) u114 114),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1802,Z5618,Z1802,Z1802⟩,⟨(R u120 Z2860 120),Z6898,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4470 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R Z5235 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),(R Z5719 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3293 126),(R Z7256 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z546,(R Z4665 u124 124),Z546,Z546⟩,⟨Z1372,Z5326,Z1372,Z1372⟩,⟨(R u44 Z2247 44),Z5819,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3524,(R Z7713 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4843 u100 100) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1592 93),Z5442,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2443,Z6733,Z2443,Z2443⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z805 u78 78),Z4872,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1651,(R Z5471 u124 124),Z1651,Z1651⟩,⟨(R Z2504 u104 104),Z6798,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨Z271,(R Z4268 u100 100),Z271,Z271⟩,⟨(R Z1049 u29 29),(R Z5014 u78 78),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1896,(R Z5655 u100 100),Z1896,Z1896⟩,⟨(R u121 Z2961 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4512 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,Z5259,Z1222,Z1222⟩,⟨(R u57 Z2102 57),(R Z5755 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3376,Z7346,Z3376,Z3376⟩⟩,⟨⟨Z593,(R Z4731 u124 124),Z593,Z593⟩,⟨(R u84 Z1428 84),Z5366,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z5855 u114 114) u115 115) u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3923,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R Z4926 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),(R Z5498 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2719,(R Z6847 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z312 7),(R Z4308 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u54 Z1095 54),(R Z5038 u78 78),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1924,(R Z5676 u100 100),Z1924,Z1924⟩,⟨(R u121 Z3056 121),Z7092,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z481,(R Z4566 u114 114),Z481,Z481⟩,⟨(R u121 Z1276 121),(R Z5279 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2183 u108 108),(R (R Z5777 u114 114) u124 124),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3427,(R Z7450 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z654,(R Z4782 u124 124),Z654,Z654⟩,⟨(R (R u93 Z1495 93) u125 125),Z5386,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u126 Z2377 126),Z6030,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4071 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,(R Z4955 u78 78),Z907,Z907⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5602 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6885,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4439,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),Z5204,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u118 118),(R (R (R Z5700 u100 100) u115 115) u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7187,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z522,(R Z4631 u115 115),Z522,Z522⟩,⟨Z1339,(R Z5302 u114 114),Z1339,Z1339⟩,⟨Z2234,Z5801,Z2234,Z2234⟩,⟨Z3472,(R Z7589 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z722 7),(R Z4811 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1574 u29 29),(R Z5407 u114 114),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2428,(R (R Z6550 u28 28) u104 104),Z2428,Z2428⟩,Z3732⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4205 u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z4991 u78 78) u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5623 u124 124),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6922 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4480 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),Z5239,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),(R Z5726 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3306 126),Z7295,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z551,Z4670,Z551,Z551⟩,⟨Z1377,Z5345,Z1377,Z1377⟩,⟨(R u44 Z2251 44),(R (R Z5826 u114 114) u124 124),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3550,(R Z7742 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z770,Z4849,Z770,Z770⟩,⟨Z1598,(R Z5447 u100 100),Z1598,Z1598⟩,⟨Z2449,(R Z6743 u104 104),Z2449,Z2449⟩,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35195 ok35195)
