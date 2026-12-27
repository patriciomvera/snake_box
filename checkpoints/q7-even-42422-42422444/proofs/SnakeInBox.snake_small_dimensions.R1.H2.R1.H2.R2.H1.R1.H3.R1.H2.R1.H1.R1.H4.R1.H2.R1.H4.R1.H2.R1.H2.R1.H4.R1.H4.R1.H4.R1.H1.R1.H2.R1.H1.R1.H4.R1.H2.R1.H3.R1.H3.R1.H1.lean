import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s39473 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375461) (lf 90117) (lf 90117)) (node (lf 1318945) (lf 954848888547246108) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 1035940072535146572) (lf 15235342531) (lf 15235342531)) (node (lf 6778806341) (lf 8781650082664010203198) (lf 6778806341) (lf 6778806341))) (node (node (lf 95118293082253) (lf 774711504212951080) (lf 95118293082253) (lf 95118293082253)) (node (lf 1035920284480454790) (lf 810742495758942252) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8043708269824413548682) (lf 7453160220494521352200) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 893035)) (node (node (lf 14161240211) (lf 102263910498362) (lf 14161240211) (lf 14161240211)) (node (lf 97318390243469) (lf 1053941275965325364) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 972858892767887372) (lf 5704933395) (lf 5704933395)) (lf 16577781975)) (node (node (lf 1269787) (lf 8486258962213521129496) (lf 1269787) (lf 1269787)) (node (lf 4228309015) (lf 125352379449398) (lf 4228309015) (lf 4228309015)) (node (lf 52232909840411) (lf 972891878788300822) (lf 52232909840411) (lf 52232909840411)) (lf 3522861))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 981870488727535644) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 8412697199984778100822) (lf 125908377247941) (lf 125908377247941)) (lf 108203214782563297027211302)) (node (node (lf 1187979) (lf 94567328563244) (lf 1187979) (lf 1187979)) (node (lf 3288670217) (lf 837764095133827116) (lf 3288670217) (lf 3288670217)) (node (lf 100344827939109294114897932) (lf 7674566185375712411656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7449960551)) (node (node (lf 117108525703317) (lf 112159514951756) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 8486484157588052852788) (lf 7449600047) (lf 7449600047)) (node (lf 12544308438262509879364) (lf 7453250294686092181516) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3318163)) (node (node (lf 120409073868947) (lf 83570937217048) (lf 120409073868947) (lf 120409073868947)) (node (lf 1405189057927249944) (lf 1035930176930496570) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 6241869901) (lf 7305766421785276301338) (lf 6241869901) (lf 6241869901)) (lf 3473723))) (node (node (node (lf 581639) (lf 3359103) (lf 581639) (lf 581639)) (node (lf 55528357437477) (lf 810740299956912168) (lf 55528357437477) (lf 55528357437477)) (node (lf 963883583311200390) (lf 126451891093600) (lf 963883583311200390) (lf 963883583311200390)) (lf 843849)) (node (node (lf 1140957193) (lf 98965106982964) (lf 1140957193) (lf 1140957193)) (node (lf 90068884478223274941366282) (lf 8634031084182186917932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 972874285662470152) (lf 5302214727) (lf 5302214727)) (lf 663601)) (node (node (lf 87421443301523) (lf 119855828107354) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702701) (lf 112155286896694) (lf 11879702701) (lf 11879702701)) (node (lf 122610110882003) (lf 7674539170375017906196) (lf 122610110882003) (lf 122610110882003)) (lf 3162391)) (node (node (lf 85837127663781805736230924) (lf 8486484142194890063896) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 102816283967642) (lf 1053959967663112264) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245099727) (lf 972891879459389472) (lf 122610245099727) (lf 122610245099727)) (lf 3342663))) (node (node (node (lf 92368641532038) (lf 83572212629528) (lf 92368641532038) (lf 92368641532038)) (node (lf 1026915284316102818) (lf 1035920280117641256) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 58829174317131) (lf 1071978764957499486) (lf 58829174317131) (lf 58829174317131)) (lf 61030076801099)) (node (node (lf 14026940553) (lf 9328918582) (lf 14026940553) (lf 14026940553)) (node (lf 8633913991695749628042) (lf 918833285130797108) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712209) (lf 8191291192222633558024) (lf 1712209) (lf 1712209)) (lf 1859763)) (node (node (lf 2214797321) (lf 126451891093515) (lf 2214797321) (lf 2214797321)) (node (lf 12550824099) (lf 116554675683382) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571270) (lf 972865490508840982) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178785)) (node (node (lf 4228112411) (lf 774704905868115996) (lf 4228112411) (lf 4228112411)) (node (lf 105015844126878) (lf 954875277631717452) (lf 105015844126878) (lf 105015844126878)) (node (lf 7181475939) (lf 999917875672891430) (lf 7181475939) (lf 7181475939)) (lf 3424599)))) (node (node (node (node (lf 155659) (lf 3506533) (lf 155659) (lf 155659)) (node (lf 53328528777233) (lf 1053928081825792028) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 8412697198885266473044) (lf 1613893) (lf 1613893)) (node (lf 15369781444) (lf 8191291225207982391364) (lf 15369781444) (lf 15369781444))) (node (node (lf 774704907479523466) (lf 92368037019688) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 2751782949) (lf 8633886968994110799916) (lf 2751782949) (lf 2751782949)) (node (lf 8634058124478159274122) (lf 8781325793804024987656) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 893029)) (node (node (lf 29139004497941) (lf 119856096297032) (lf 29139004497941) (lf 29139004497941)) (node (lf 95119165653132) (lf 8633995059783214399540) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698586323) (lf 6272568601973985820684) (lf 14698586323) (lf 14698586323)) (lf 761917)) (node (node (lf 50031738740763) (lf 8043555118842196099096) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691421737) (lf 102261024423994) (lf 3691421737) (lf 3691421737)) (node (lf 12765570287955624935450) (lf 7674566195271317061658) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3375413))) (node (node (node (lf 1597603) (lf 3506547) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 1026906485001322524) (lf 11476967587) (lf 11476967587)) (node (lf 125358554316997) (lf 1035945570093285462) (lf 125358554316997) (lf 125358554316997)) (lf 135805726941383)) (node (node (lf 1695889) (lf 981879286095626284) (lf 1695889) (lf 1695889)) (node (lf 97318121824421) (lf 981879282807144492) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724033677) (lf 7674584199774221926408) (lf 114912724033677) (lf 114912724033677)) (lf 131407344877774)) (node (node (lf 954848893111279762) (lf 112159515148364) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040468655) (lf 1053941275965521972) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 7674728317161321299980) (lf 117112149942421) (lf 117112149942421)) (lf 3211529)) (node (node (lf 8043618171440365453450) (lf 83569326751768) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 981896874993221704) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321693) (lf 8781505947684724785178) (lf 6510321693) (lf 6510321693)) (lf 3244351))) (node (node (node (lf 1630343) (lf 3473791) (lf 1630343) (lf 1630343)) (node (lf 88255274378863047984037892) (lf 1026913080728535080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 1053968764695822438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 827465)) (node (node (lf 2214731785) (lf 1053941278180196404) (lf 2214731785) (lf 2214731785)) (node (lf 129204361732267) (lf 963864886311043116) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 8781505937789120135176) (lf 7449731143) (lf 7449731143)) (lf 958547)) (node (node (lf 7895918115861830975622) (lf 128652189450336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879686289) (lf 6443040822) (lf 11879686289) (lf 11879686289)) (node (lf 135804653084887) (lf 972865490374623252) (lf 135804653084887) (lf 135804653084887)) (lf 3293463)) (node (node (lf 88521223348365) (lf 1026904285978066968) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124061) (lf 1053962166686400584) (lf 4094124061) (lf 4094124061)) (node (lf 122610177982622) (lf 972885282657959972) (lf 122610177982622) (lf 122610177982622)) (lf 3375437))) (node (node (node (lf 221195) (lf 83570936971275) (lf 221195) (lf 221195)) (node (lf 56628003282983) (lf 918826691014000680) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291233317385855918090) (lf 7453115184498247565320) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 13355938164705535475754)) (node (node (lf 7674638256168252833928) (lf 8053506055) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055131661) (lf 1026919677798301748) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223437) (lf 5534689831825006821388) (lf 6510223437) (lf 6510223437)) (lf 958565)) (node (node (lf 88520954929289) (lf 128650914381835) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557187605) (lf 1026938369496236086) (lf 3557187605) (lf 3557187605)) (node (lf 9076798002144061472918) (lf 7674611229068567592982) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195173)) (node (node (lf 6375858207) (lf 8043591149838238384156) (lf 6375858207) (lf 6375858207)) (node (lf 1450145) (lf 8043744298613848326220) (lf 1450145) (lf 1450145)) (node (lf 15504023779) (lf 8781650071668893925418) (lf 15504023779) (lf 15504023779)) (lf 3440987)))) (node (node (node (node (lf 548883) (lf 3441003) (lf 548883) (lf 548883)) (node (lf 10805829789) (lf 918820093944234012) (lf 10805829789) (lf 10805829789)) (node (lf 55531042054213) (lf 1053958868151566420) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369535652) (lf 999917877820375110) (lf 15369535652) (lf 15369535652))) (node (node (lf 253969) (lf 1026913083077722152) (lf 253969) (lf 253969)) (node (lf 3288670247) (lf 954857684640120876) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 7305604282303086018568) (lf 44535388921869) (lf 44535388921869)) (lf 7315693613)) (node (node (lf 46732801187861) (lf 126450682888203) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 8412670159695316156468) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 6272586616372495335436) (lf 14430134467) (lf 14430134467)) (lf 210014640652350)) (node (node (lf 102815008792731) (lf 810731502253277208) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120623145) (lf 918836586618650682) (lf 8120623145) (lf 8120623145)) (node (lf 122610245001371) (lf 7674593216869081333786) (lf 122610245001371) (lf 122610245001371)) (lf 3522869))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 774711499716657192) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 119854821277786) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1108016365720846534)) (node (node (lf 1302663) (lf 1053936880133685292) (lf 1302663) (lf 1302663)) (node (lf 792726454291169416) (lf 7822338316140471222316) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114362968260748) (lf 7305658325498614562824) (lf 114362968260748) (lf 114362968260748)) (lf 131407076245678)) (node (node (lf 1237015) (lf 1053958870366240852) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 1026919679140855860) (lf 12819226791) (lf 12819226791)) (node (lf 972894631594852500) (lf 972891878117212172) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326217)) (node (node (lf 18143888236557) (lf 918817894920978456) (lf 18143888236557) (lf 18143888236557)) (node (lf 11584825526706189451290) (lf 112158239719496) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1826911) (lf 8191264180520473935898) (lf 1826911) (lf 1826911)) (lf 3547567))) (node (node (node (lf 79790579942186610048679940) (lf 702645114081869848) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517413499043) (lf 8412553059507934543912) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416071) (lf 765696606900404250) (lf 5436416071) (lf 5436416071)) (lf 991305)) (node (node (lf 5436088337) (lf 102263641554998) (lf 5436088337) (lf 5436088337)) (node (lf 102816082649251) (lf 1026915279752134700) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966989007) (lf 972885280778911752) (lf 14966989007) (lf 14966989007)) (lf 811091)) (node (node (lf 1253401) (lf 9329115232) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 8053653558) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 999917874464931860) (lf 135804250415255) (lf 135804250415255)) (lf 3244315)) (node (node (lf 86321998758028) (lf 6641584557038233780252) (lf 86321998758028) (lf 86321998758028)) (node (lf 1564735) (lf 8053850184) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 972874287675736102) (lf 53332689952801) (lf 53332689952801)) (lf 3375445))) (node (node (node (lf 1269899) (lf 85771235541020) (lf 1269899) (lf 1269899)) (node (lf 88859811120682653817520134) (lf 8634058103580927934504) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206509478091) (lf 7674512142180183867400) (lf 129206509478091) (lf 129206509478091)) (lf 131407411962027)) (node (node (lf 10134659219) (lf 102263910105146) (lf 10134659219) (lf 10134659219)) (node (lf 26941055082509) (lf 837768494790950964) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912791199888) (lf 6124985642184786214924) (lf 114912791199888) (lf 114912791199888)) (lf 991351)) (node (node (lf 119307817394325) (lf 702645112806801432) (lf 119307817394325) (lf 119307817394325)) (node (lf 93091568025196665124454420) (lf 1026940568519524406) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311374647448) (lf 972881983183503382) (lf 119311374647448) (lf 119311374647448)) (lf 3260711)) (node (node (lf 14966595743) (lf 954848888547098652) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 8634058123372137234508) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 999917876343980080) (lf 15772475619) (lf 15772475619)) (lf 3277151)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 954848890963263516) (lf 10805813393) (lf 10805813393)) (node (lf 97926681115943860034904068) (lf 1026937271326900308) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6912794663) (lf 999917878491463760) (lf 6912794663) (lf 6912794663))) (node (node (lf 385055) (lf 92367030124551) (lf 385055) (lf 385055)) (node (lf 26940786647049) (lf 1053936877918666796) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 6051252706886319079432) (lf 44535388872717) (lf 44535388872717)) (lf 909419)) (node (node (lf 99516339626131) (lf 9060679752) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 8412679166894570913844) (lf 4228243499) (lf 4228243499)) (node (lf 8043744303020015894674) (lf 8781343810401557757964) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3195139)) (node (node (lf 120409073885339) (lf 83567715991576) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120606745) (lf 981886981401952314) (lf 8120606745) (lf 8120606745)) (node (lf 120410617757850) (lf 8191120065332397817882) (lf 120410617757850) (lf 120410617757850)) (lf 3309881))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 810740296735686696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 1053962167626055770) (lf 118211393151171) (lf 118211393151171)) (lf 1108016365720617126)) (node (node (lf 1695903) (lf 98965375074356) (lf 1695903) (lf 1695903)) (node (lf 96768365985928) (lf 918828890037256236) (lf 96768365985928) (lf 96768365985928)) (node (lf 5436465227) (lf 8781397851398063046664) (lf 5436465227) (lf 5436465227)) (lf 909393)) (node (node (lf 84022336846697872777953286) (lf 119856096346202) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3288703017) (lf 102261024309302) (lf 3288703017) (lf 3288703017)) (node (lf 52232641470535) (lf 7674521155976508391444) (lf 52232641470535) (lf 52232641470535)) (lf 3244303)) (node (node (lf 18143888187405) (lf 963853889584152600) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 116556286296136) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338127) (lf 8781650062872800903194) (lf 6510338127) (lf 6510338127)) (lf 3211591))) (node (node (node (lf 79791760605869320014209030) (lf 83572212285464) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 125905692598437) (lf 963862685005971496) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120437257) (lf 936857581996605510) (lf 44535120437257) (lf 44535120437257)) (lf 1925227)) (node (node (lf 11879456909) (lf 116557561364534) (lf 11879456909) (lf 11879456909)) (node (lf 6862972516324592599178) (lf 1026915281094344748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 8191246156226359771144) (lf 16040714443) (lf 16040714443)) (lf 2023651)) (node (node (lf 2214797335) (lf 125352379449355) (lf 2214797335) (lf 2214797335)) (node (lf 3959873587) (lf 1026932871938015286) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068487) (lf 6125012669280108625942) (lf 135804653068487) (lf 135804653068487)) (lf 3375389)) (node (node (lf 2214846487) (lf 756690507358601244) (lf 2214846487) (lf 2214846487)) (node (lf 4228309023) (lf 1053968763756265544) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600452128) (lf 7674737338654227218470) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3490133))) (node (node (node (lf 42333143965709) (lf 1053928084040663068) (lf 42333143965709) (lf 42333143965709)) (node (lf 127004935774371) (lf 8486529186987256873000) (lf 127004935774371) (lf 127004935774371)) (node (lf 120410416439491) (lf 6051207670890045292552) (lf 120410416439491) (lf 120410416439491)) (lf 130857656139946)) (node (node (lf 10403111059) (lf 1053944576715079738) (lf 10403111059) (lf 10403111059)) (node (lf 90673421238059478307602444) (lf 981883680853655604) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728595) (lf 7231790286609372577804) (lf 1728595) (lf 1728595)) (lf 974935)) (node (node (lf 972865490711134356) (lf 756688305114120216) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 99517749035156) (lf 126450683084854) (lf 99517749035156) (lf 99517749035156)) (node (lf 1794139) (lf 7674737329858134196246) (lf 1794139) (lf 1794139)) (lf 3195179)) (node (node (lf 12819095703) (lf 85769960472604) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 1053954470105055308) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 8781541996272953114686) (lf 15772442787) (lf 15772442787)) (lf 3408225))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (node (lf 53328528793629) (lf 981870486714122268) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161633475) (lf 1053954471044661324) (lf 14161633475) (lf 14161633475)) (node (lf 7315693637) (lf 7674737355146901635140) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479126669) (lf 810740301231980584) (lf 112710479126669) (lf 112710479126669)) (node (lf 1035923583082487942) (lf 7527082324569524437036) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8634004080183119200394) (lf 7674521149379438624776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315742821)) (node (node (lf 7748434236364146507923) (lf 112159514787912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 792728653582860428) (lf 98964100153396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 8191020978444014092300) (lf 6107619411) (lf 6107619411)) (lf 16577773782)) (node (node (lf 32437673631771) (lf 756688308335345688) (lf 32437673631771) (lf 32437673631771)) (node (lf 3691307031) (lf 126451891093558) (lf 3691307031) (lf 3691307031)) (node (lf 50033349713947) (lf 8781587010278994346006) (lf 50033349713947) (lf 50033349713947)) (lf 3178801))) (node (node (node (lf 1597579) (lf 3359091) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 1026906483659112476) (lf 2885984291) (lf 2885984291)) (node (lf 116561924366530) (lf 981902374564741206) (lf 116561924366530) (lf 116561924366530)) (lf 131407143526599)) (node (node (lf 1187975) (lf 94567328710700) (lf 1187975) (lf 1187975)) (node (lf 401449) (lf 8412553061706957799468) (lf 401449) (lf 401449)) (node (lf 114912724082885) (lf 972865489569316872) (lf 114912724082885) (lf 114912724082885)) (lf 7449960527)) (node (node (lf 117110136316053) (lf 1026932874555457612) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 8634058110177997701172) (lf 11879702699) (lf 11879702699)) (node (lf 12544308438262509879316) (lf 7674611223571009454092) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3350935)) (node (node (lf 6862900449933387776138) (lf 837753101628162072) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1531963) (lf 1053944575440011322) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 7674701303260138422298) (lf 6241869853) (lf 6241869853)) (lf 3506491))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (node (lf 55528894308389) (lf 92363809013800) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035941177349128326) (lf 128650914381920) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 843817)) (node (node (lf 2214731789) (lf 98965375418420) (lf 2214731789) (lf 2214731789)) (node (lf 90068884532267569981440010) (lf 954857687056285740) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 7305766411889671651336) (lf 6375989323) (lf 6375989323)) (lf 1657385143260282928)) (node (node (lf 118207768879251) (lf 119854821228555) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702697) (lf 116553870278710) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748167) (lf 972862191839690772) (lf 119311441748167) (lf 119311441748167)) (lf 3211543)) (node (node (lf 88521223397525) (lf 981868289704280088) (lf 88521223397525) (lf 88521223397525)) (node (lf 855786745484361882) (lf 117655797940296) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245099679) (lf 8781587015776552484896) (lf 122610245099679) (lf 122610245099679)) (lf 3195211))) (node (node (node (lf 92369178402950) (lf 1026904287253135384) (lf 92369178402950) (lf 92369178402950)) (node (lf 1026919682362613922) (lf 1053934678895558696) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 58829979623499) (lf 5460866824533992112136) (lf 58829979623499) (lf 58829979623499)) (lf 61030076604459)) (node (node (lf 11879587985) (lf 125353386082358) (lf 11879587985) (lf 11879587985)) (node (lf 1417261) (lf 954862082686631988) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 8781587002582412951560) (lf 53331750412361) (lf 53331750412361)) (lf 1728691)) (node (node (lf 88520954929301) (lf 126453166309478) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824083) (lf 1026937269984591926) (lf 12550824083) (lf 12550824083)) (node (lf 8191327264458147414166) (lf 8191075027137100775446) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211553)) (node (node (lf 6375596059) (lf 810733698457960476) (lf 6375596059) (lf 6375596059)) (node (lf 12819243169) (lf 8412670172889455689804) (lf 12819243169) (lf 12819243169)) (node (lf 7181492323) (lf 8781505956480817807402) (lf 7181492323) (lf 7181492323)) (lf 3490135)))) (node (node (node (node (lf 286731) (lf 3457383) (lf 286731) (lf 286731)) (node (lf 10625473221738958618640) (lf 85769960620060) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 46734412128323) (lf 8634058127770183745620) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369781412) (lf 999917877686157380) (lf 15369781412) (lf 15369781412))) (node (node (lf 918820095555379338) (lf 92368305455144) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 22542605918217) (lf 810742498980167724) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 6051225685288554807304) (lf 1679437) (lf 1679437)) (lf 893005)) (node (node (lf 46731190542357) (lf 9328918600) (lf 46731190542357) (lf 46731190542357)) (node (lf 96768634421388) (lf 918833288083767348) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295916739) (lf 7231799293808627335180) (lf 14295916739) (lf 14295916739)) (lf 1711431637323710524)) (node (node (lf 85231410240267290920763402) (lf 774702706844860440) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691421721) (lf 1026922976333332538) (lf 3691421721) (lf 3691421721)) (node (lf 12765561280206010400794) (lf 972865490777276442) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3424565))) (node (node (node (lf 873787397950750854) (lf 3252619) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 12013838499) (lf 1035913684256079900) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1053959968602800214) (lf 1630279) (lf 1630279)) (lf 135805726941351)) (node (node (lf 1302667) (lf 94567328907308) (lf 1302667) (lf 1302667)) (node (lf 92919941079177) (lf 1026915279751938092) (lf 92919941079177) (lf 92919941079177)) (node (lf 114362968260804) (lf 6272640657369000624136) (lf 114362968260804) (lf 114362968260804)) (lf 131407344877742)) (node (node (lf 954862087250813074) (lf 116557561462868) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11745452199) (lf 98964100350004) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 7674737324360576057356) (lf 119311307415701) (lf 119311307415701)) (lf 3227913)) (node (node (lf 8043618172539877081226) (lf 1026904284635660312) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11584834534455804051498) (lf 112156629106760) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6241820749) (lf 972885281986871322) (lf 6241820749) (lf 6241820749)) (lf 3277119))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 95119098552483) (lf 1053934678895411240) (lf 95119098552483) (lf 95119098552483)) (node (lf 44535120453701) (lf 666609718516678668) (lf 44535120453701) (lf 44535120453701)) (lf 827433)) (node (node (lf 3288473609) (lf 98965107179572) (lf 3288473609) (lf 3288473609)) (node (lf 102815948431523) (lf 981879283209945132) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 7305793433487435923464) (lf 7449862223) (lf 7449862223)) (lf 974947)) (node (node (lf 963853893275631750) (lf 8053850119) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11879653521) (lf 125351037042742) (lf 11879653521) (lf 11879653521)) (node (lf 122610110881943) (lf 972881983049285652) (lf 122610110881943) (lf 122610110881943)) (lf 3326231)) (node (node (lf 720662262378037388) (lf 1035911485232824344) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4094074925) (lf 119854821228616) (lf 4094074925) (lf 4094074925)) (node (lf 122610177917086) (lf 7674737337554715590692) (lf 122610177917086) (lf 122610177917086)) (lf 3391821))) (node (node (node (lf 352267) (lf 83572212826136) (lf 352267) (lf 352267)) (node (lf 56628540203047) (lf 954855488033030184) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 7674476113383164837896) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13355938164705535279146)) (node (node (lf 1204243) (lf 9060679734) (lf 1204243) (lf 1204243)) (node (lf 33538124898341) (lf 98964100005940) (lf 33538124898341) (lf 33538124898341)) (node (lf 6510223433) (lf 5682263784414951669772) (lf 6510223433) (lf 6510223433)) (lf 958549)) (node (node (lf 119307817394327) (lf 128652189565034) (lf 119307817394327) (lf 119307817394327)) (node (lf 4094074917) (lf 1053959967663112246) (lf 4094074917) (lf 4094074917)) (node (lf 9076798001593970114710) (lf 972870988067061782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162407)) (node (node (lf 10805829787) (lf 810733701276532764) (lf 10805829787) (lf 10805829787)) (node (lf 12752126112) (lf 963882476886474828) (lf 12752126112) (lf 12752126112)) (node (lf 15772459235) (lf 972885283463266352) (lf 15772459235) (lf 15772459235)) (lf 3473755)))) (node (node (node (node (lf 548899) (lf 3457387) (lf 548899) (lf 548899)) (node (lf 10805829785) (lf 8043735265026314502172) (lf 10805829785) (lf 10805829785)) (node (lf 55531042086981) (lf 116556286394452) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 972891882277961802) (lf 1892455) (lf 1892455))) (node (node (lf 385041) (lf 1026913083346157608) (lf 385041) (lf 385041)) (node (lf 2751782921) (lf 981879282806997036) (lf 2751782921) (lf 2751782921)) (node (lf 59928551710789) (lf 7674539163777948139528) (lf 59928551710789) (lf 59928551710789)) (lf 7315497005)) (node (node (lf 86321931657363) (lf 126453166161992) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 8634031088580233429044) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 7010456379322219577356) (lf 14430134419) (lf 14430134419)) (lf 210014640521278)) (node (node (lf 120407194837147) (lf 8412526029114077249560) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120623129) (lf 8412670162993851039802) (lf 8120623129) (lf 8120623129)) (node (lf 122060489244874) (lf 972868789312208922) (lf 122060489244874) (lf 122060489244874)) (lf 3424567))) (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 7527046293573482151976) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821732469624815622) (lf 8634103167064992415834) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1108016365720846502)) (node (node (lf 1433735) (lf 94567060668460) (lf 1433735) (lf 1433735)) (node (lf 96768366002340) (lf 8043699245025388494892) (lf 96768366002340) (lf 96768366002340)) (node (lf 112713499443340) (lf 7453232278088559411208) (lf 112713499443340) (lf 112713499443340)) (lf 1076488969238724782)) (node (node (lf 30238650343447) (lf 116557293224020) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452263) (lf 1035926878395613236) (lf 16040452263) (lf 16040452263)) (node (lf 117112082825364) (lf 999917873928060940) (lf 117112082825364) (lf 117112082825364)) (lf 3260685)) (node (node (lf 33537319477275) (lf 8412670144302153367576) (lf 33537319477275) (lf 33537319477275)) (node (lf 105015911276715) (lf 116554675683400) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 972891879056736282) (lf 53332690034775) (lf 53332690034775)) (lf 3178821))) (node (node (node (lf 79791760533807327459983364) (lf 774702708119928856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692565667) (lf 837761897721184296) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 936833392740794394) (lf 44535120453641) (lf 44535120453641)) (lf 991273)) (node (node (lf 5436219409) (lf 102263909990454) (lf 5436219409) (lf 5436219409)) (node (lf 129204361715875) (lf 1053936877919010860) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040730831) (lf 7453376393276635529224) (lf 16040730831) (lf 16040730831)) (lf 811059)) (node (node (lf 18143619768341) (lf 1035953267949748324) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959857203) (lf 954875276826345526) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 8781650059574266019860) (lf 122609976631495) (lf 122609976631495)) (lf 3277083)) (node (node (lf 87971467526284) (lf 756690504137375772) (lf 87971467526284) (lf 87971467526284)) (node (lf 4228341815) (lf 1035953265466703944) (lf 4228341815) (lf 4228341815)) (node (lf 53332555735073) (lf 7674701309857208188966) (lf 53332555735073) (lf 53332555735073)) (lf 3391829))) (node (node (node (lf 1400971) (lf 85771235688476) (lf 1400971) (lf 1400971)) (node (lf 88859811120685952419553286) (lf 981877085797302312) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410282221763) (lf 972858892499451912) (lf 120410282221763) (lf 120410282221763)) (lf 131407411765419)) (node (node (lf 10403094675) (lf 981886982677020730) (lf 10403094675) (lf 10403094675)) (node (lf 33538124849165) (lf 918833285130944564) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912791199888) (lf 6272559594774731063308) (lf 114912791199888) (lf 114912791199888)) (lf 8121147479)) (node (node (lf 119307280490633) (lf 6641584554839210524696) (lf 119307280490633) (lf 119307280490633)) (node (lf 99517816152213) (lf 1053962166686400566) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311374647448) (lf 7453367393773962166294) (lf 119311374647448) (lf 119311374647448)) (lf 3309863)) (node (node (lf 10671579287) (lf 981870486713974812) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 981896877006602316) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 1071975470382039088) (lf 15504007363) (lf 15504007363)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (node (lf 10805780625) (lf 963856090218020892) (lf 10805780625) (lf 10805780625)) (node (lf 117111747289283) (lf 8634112170965712289876) (lf 117111747289283) (lf 117111747289283)) (node (lf 56631493189671) (lf 1071975472529522768) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647199) (lf 92368037412904) (lf 647199) (lf 647199)) (node (lf 2751766537) (lf 94566053494828) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939109294114947140) (lf 7010483398720960593928) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 909415)) (node (node (lf 117108525670547) (lf 8053653515) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 963869284357554228) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 7010483400919983849484) (lf 1744981) (lf 1744981)) (lf 3227907)) (node (node (lf 102815008776339) (lf 83569326604312) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120508441) (lf 1026922976333529146) (lf 8120508441) (lf 8120508441)) (node (lf 999919527894007962) (lf 7674638252865355120666) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359035))) (node (node (node (lf 73735) (lf 3473789) (lf 73735) (lf 73735)) (node (lf 1351717) (lf 7896017203845363302440) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 1053967664244621408) (lf 127007486173379) (lf 127007486173379)) (lf 9076870067985174806694)) (node (node (lf 1695919) (lf 98965106786356) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 8043735273822407524396) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 7674611221371986198536) (lf 5436465223) (lf 5436465223)) (lf 909361)) (node (node (lf 84023517438318590189256710) (lf 1026940571136852058) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288702993) (lf 1026922976333217846) (lf 3288702993) (lf 3288702993)) (node (lf 52232641372183) (lf 972859992816402452) (lf 52232641372183) (lf 52232641372183)) (lf 3260687)) (node (node (lf 85837127663781805736280084) (lf 963853891194765336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 104466155454634) (lf 981902372551442504) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510338079) (lf 972881983854592032) (lf 6510338079) (lf 6510338079)) (lf 3227975))) (node (node (node (lf 92919001391241) (lf 83571943997464) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229469349) (lf 981877083783888936) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899512329) (lf 936859781019861066) (lf 4899512329) (lf 4899512329)) (lf 59930565173323)) (node (node (lf 14026940557) (lf 117657073008694) (lf 14026940557) (lf 14026940557)) (node (lf 8633859947400709554314) (lf 1035922480349102124) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972615) (lf 8781541966586139164680) (lf 14966972615) (lf 14966972615)) (lf 2023635)) (node (node (lf 1677910025) (lf 125353654681700) (lf 1677910025) (lf 1677910025)) (node (lf 12550840499) (lf 1053954470104891446) (lf 12550840499) (lf 12550840499)) (node (lf 122609976533143) (lf 6493947550754970746902) (lf 122609976533143) (lf 122609976533143)) (lf 3391773)) (node (node (lf 4228128799) (lf 774704902646890524) (lf 4228128799) (lf 4228128799)) (node (lf 11732412989545260630046) (lf 126451891093576) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401323032608) (lf 972886382303821862) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3539285))) (node (node (node (lf 42334217707533) (lf 85770967646236) (lf 42334217707533) (lf 42334217707533)) (node (lf 127005338443943) (lf 1026913082071089192) (lf 127005338443943) (lf 127005338443943)) (node (lf 129206509461699) (lf 7010438362724686807048) (lf 129206509461699) (lf 129206509461699)) (lf 130857655943338)) (node (node (lf 12013723795) (lf 102262634921991) (lf 12013723795) (lf 12013723795)) (node (lf 97318390292645) (lf 98962489540660) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 7305577262904345001996) (lf 5839167571) (lf 5839167571)) (lf 974903)) (node (node (lf 972861642219094152) (lf 7822176175558769311768) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12148048020) (lf 128649974775862) (lf 12148048020) (lf 12148048020)) (node (lf 52233044189267) (lf 972886381230080022) (lf 52233044189267) (lf 52233044189267)) (lf 3244331)) (node (node (lf 14966579351) (lf 8412553052910864777244) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 112158239883340) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 972891881472655422) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440993))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 286725) (lf 286725)) (node (lf 18143888220177) (lf 85768350007324) (lf 18143888220177) (lf 18143888220177)) (node (lf 15235375299) (lf 963886876543598676) (lf 15235375299) (lf 15235375299)) (node (lf 6778560549) (lf 972886384317087812) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552868493) (lf 92368305307688) (lf 112711552868493) (lf 112711552868493)) (node (lf 1035923583015338118) (lf 8043591158634331406380) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478226456714) (lf 972859992011096072) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7315742797)) (node (node (lf 1220629) (lf 116557561364552) (lf 1220629) (lf 1220629)) (node (lf 96768634470564) (lf 7822338320538517733428) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107586579) (lf 8781316788803793485836) (lf 6107586579) (lf 6107586579)) (lf 893021)) (node (node (lf 32437539397651) (lf 774702702415675416) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638307581975) (lf 128650914381878) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287955625001034) (lf 999917874599149590) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3244337))) (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 1053928081825988636) (lf 2886000675) (lf 2886000675)) (node (lf 125358017388738) (lf 117655798022230) (lf 125358017388738) (lf 125358017388738)) (lf 131407143526567)) (node (node (lf 1302673) (lf 954857688331354156) (lf 1302673) (lf 1302673)) (node (lf 3288670217) (lf 837764096744439852) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082829) (lf 8191075019440519381000) (lf 114912724082829) (lf 114912724082829)) (lf 131407411994831)) (node (node (lf 117110136348821) (lf 1053954472319729740) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 981883682867068980) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726246480931749908) (lf 972874285930905612) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3482023)) (node (node (lf 8043492070650799079562) (lf 954846689523990552) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064422427) (lf 954875276826345544) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321749) (lf 972881983451938842) (lf 6510321749) (lf 6510321749)) (lf 3522875))) (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (node (lf 55528894341157) (lf 963862685005824040) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575395639430) (lf 1035953266674679908) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8121016393)) (node (node (lf 3288473613) (lf 1026919680147488820) (lf 3288473613) (lf 3288473613)) (node (lf 96218878664867) (lf 8043744281021662281772) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731147) (lf 7674701293364533772296) (lf 7449731147) (lf 7449731147)) (lf 974965)) (node (node (lf 118208171548823) (lf 119856096542810) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879686313) (lf 117653516124214) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748119) (lf 7010483405318030360596) (lf 119311441748119) (lf 119311441748119)) (lf 3227927)) (node (node (lf 88521223397517) (lf 1026904284635856920) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094124085) (lf 119853210615880) (lf 4094124085) (lf 4094124085)) (node (lf 122610177982670) (lf 999917875270238240) (lf 122610177982670) (lf 122610177982670)) (lf 3244363))) (node (node (node (lf 1138699) (lf 1053925885017407512) (lf 1138699) (lf 1138699)) (node (lf 1026919682631049378) (lf 92367030386728) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99739700883462732043010058) (lf 7231754255613330292744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 58830516477995)) (node (node (lf 14027071633) (lf 125353654517814) (lf 14027071633) (lf 14027071633)) (node (lf 26941055131685) (lf 963869282075590708) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 999917873659625480) (lf 53331750395977) (lf 53331750395977)) (lf 135255098540210)) (node (node (lf 84122774184073) (lf 128650914381831) (lf 84122774184073) (lf 84122774184073)) (node (lf 837768498751226002) (lf 1053958868151468086) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076798002144061571222) (lf 7674593214670058078230) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244321)) (node (node (lf 4228112407) (lf 810733699665920028) (lf 4228112407) (lf 4228112407)) (node (lf 1564849) (lf 8634031101774372962380) (lf 1564849) (lf 1564849)) (node (lf 7181459523) (lf 8191264189316566958122) (lf 7181459523) (lf 7181459523)) (lf 3359067)))) (node (node (node (node (lf 548875) (lf 3359083) (lf 548875) (lf 548875)) (node (lf 10625756950164884619280) (lf 8412634117704157593628) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 46734412161093) (lf 981901275053113428) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909249589412) (lf 972891882009526342) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 918828891648401546) (lf 92368037216296) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288670247) (lf 94562832269356) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921925) (lf 7010456377123196321800) (lf 44535388921925) (lf 44535388921925)) (lf 892973)) (node (node (lf 46732801155093) (lf 125353386082376) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 8043735278220454035508) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 7453160222693544607756) (lf 14295916691) (lf 14295916691)) (lf 7449862207)) (node (node (lf 85232590831888008332066826) (lf 810731499434704920) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120623157) (lf 102262635036730) (lf 8120623157) (lf 8120623157)) (node (lf 12765570287405265141786) (lf 8191075029336124031002) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3473717))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 1053928082765594652) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 1026940568519573594) (lf 56630687899719) (lf 56630687899719)) (lf 131407143297191)) (node (node (lf 1433739) (lf 1026915282369413164) (lf 1433739) (lf 1433739)) (node (lf 97318121824393) (lf 1053936877918814252) (lf 97318121824393) (lf 97318121824393)) (node (lf 936861435992506508) (lf 6494001586253917896712) (lf 936861435992506508) (lf 936861435992506508)) (lf 1076488969238724782)) (node (node (lf 954862087519248530) (lf 1026937272601968724) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819226795) (lf 8486529193584326639668) (lf 12819226795) (lf 12819226795)) (node (lf 118761551708356) (lf 7674755338759085572108) (lf 118761551708356) (lf 118761551708356)) (lf 3260681)) (node (node (lf 1286173) (lf 83570937364504) (lf 1286173) (lf 1286173)) (node (lf 11584834534455804051482) (lf 1026932871938015304) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241820701) (lf 7674737332057157451802) (lf 6241820701) (lf 6241820701)) (lf 3309887))) (node (node (node (lf 40133852209157) (lf 3539327) (lf 40133852209157) (lf 40133852209157)) (node (lf 99517145063587) (lf 92367030239272) (lf 99517145063587) (lf 99517145063587)) (node (lf 4899528773) (lf 936825696159399948) (lf 4899528773) (lf 4899528773)) (lf 8121000009)) (node (node (lf 5435957257) (lf 98964099989515) (lf 5435957257) (lf 5435957257)) (node (lf 129204227498147) (lf 8634058105779951190060) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 7453367386077380771848) (lf 14027448523) (lf 14027448523)) (lf 974931)) (node (node (lf 963857191877664902) (lf 9060679776) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 797232803100295312) (lf 126450682888246) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415303) (lf 972888580119150612) (lf 135804250415303) (lf 135804250415303)) (lf 3162395)) (node (node (lf 87971467575444) (lf 1053925883742339096) (lf 87971467575444) (lf 87971467575444)) (node (lf 4094074909) (lf 125351037239368) (lf 4094074909) (lf 4094074909)) (node (lf 122609909481630) (lf 972891879727824932) (lf 122609909481630) (lf 122609909481630)) (lf 3457357))) (node (node (node (lf 614411) (lf 774704907143184412) (lf 614411) (lf 614411)) (node (lf 88858040197222780681601030) (lf 963862687287787560) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113813212455107) (lf 5534689829625983565832) (lf 113813212455107) (lf 113813212455107)) (lf 13355929156955920744490)) (node (node (lf 1543675923) (lf 8053506059) (lf 1543675923) (lf 1543675923)) (node (lf 24741897609229) (lf 837768491569725492) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027440332) (lf 5903624713299868942348) (lf 14027440332) (lf 14027440332)) (lf 958517)) (node (node (lf 119307280507017) (lf 702645109585575960) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074901) (lf 117655797940278) (lf 4094074901) (lf 4094074901)) (node (lf 119311441764505) (lf 7305766419586253045782) (lf 119311441764505) (lf 119311441764505)) (lf 3211559)) (node (node (lf 10805829783) (lf 810733702887145500) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 963882478497087564) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 972886382974910512) (lf 15369789635) (lf 15369789635)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521223381137) (lf 954848889352650780) (lf 88521223381137) (lf 88521223381137)) (node (lf 46734412128261) (lf 8486529211176512684116) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927751) (lf 8191291228506517274698) (lf 7449927751) (lf 7449927751))) (node (node (lf 647185) (lf 1035920282332479528) (lf 647185) (lf 647185)) (node (lf 335911) (lf 94564442882092) (lf 335911) (lf 335911)) (node (lf 42336231399437) (lf 972862191034384392) (lf 42336231399437) (lf 42336231399437)) (lf 1957999)) (node (node (lf 99516071190675) (lf 128652189450312) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 954862085102796852) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 7674539165976971395084) (lf 14698569923) (lf 14698569923)) (lf 210014103650366)) (node (node (lf 102814874558611) (lf 810731503863889944) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557105689) (lf 954865383637680186) (lf 3557105689) (lf 3557105689)) (node (lf 122060489244826) (lf 7010528444612839030810) (lf 122060489244826) (lf 122060489244826)) (lf 3211577))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 774711502937882664) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 1026940569861783642) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1071983720075411622)) (node (node (lf 1695879) (lf 94566053412875) (lf 1695879) (lf 1695879)) (node (lf 92919873962120) (lf 918828888426643500) (lf 92919873962120) (lf 92919873962120)) (node (lf 114362968211596) (lf 7674593206973476683784) (lf 114362968211596) (lf 114362968211596)) (lf 909421)) (node (node (lf 47830836387863) (lf 116556286296075) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 1053941276905127988) (lf 16040583343) (lf 16040583343)) (node (lf 118761551593620) (lf 5903633724897170210836) (lf 118761551593620) (lf 118761551593620)) (lf 3162383)) (node (node (lf 15944730714125) (lf 954846691940007960) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 1026937269984591944) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338139) (lf 8781587012478017601562) (lf 6510338139) (lf 6510338139)) (lf 3227973))) (node (node (node (lf 79791760605864921497911300) (lf 810731505138958360) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229436579) (lf 918826688061177896) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528713) (lf 936836691275677728) (lf 4899528713) (lf 4899528713)) (lf 598057)) (node (node (lf 9731940489) (lf 9060286518) (lf 9731940489) (lf 9731940489)) (node (lf 129205167055019) (lf 94566053838892) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 7674737322161552801800) (lf 13893198023) (lf 13893198023)) (lf 679987)) (node (node (lf 1677910037) (lf 1053967666459263076) (lf 1677910037) (lf 1677910037)) (node (lf 3557187619) (lf 981896874993221686) (lf 3557187619) (lf 3557187619)) (node (lf 122609976631447) (lf 5903651740395191353366) (lf 122609976631447) (lf 122609976631447)) (lf 3293467)) (node (node (lf 1302559) (lf 7527028272577902870556) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 1053967664244621384) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457348688) (lf 972881984257245222) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424597))) (node (node (node (lf 1663115) (lf 981870490002604060) (lf 1663115) (lf 1663115)) (node (lf 88859811120685952352403462) (lf 1053934678895755304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 5682272789415183171592) (lf 129206375243971) (lf 129206375243971)) (lf 129207851638955)) (node (node (lf 12013707411) (lf 102263910301754) (lf 12013707411) (lf 12013707411)) (node (lf 90673421238059478307651620) (lf 954862082686779444) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027440272) (lf 6493920523659648335884) (lf 14027440272) (lf 14027440272)) (lf 8121147447)) (node (node (lf 119307817394313) (lf 756688303906160664) (lf 119307817394313) (lf 119307817394313)) (node (lf 12148162724) (lf 119854821228598) (lf 12148162724) (lf 12148162724)) (node (lf 14564376728) (lf 7674728322658879438870) (lf 14564376728) (lf 14564376728)) (lf 3326247)) (node (node (lf 12819095707) (lf 85768349859868) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 1026932871938179148) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 7674728344649111994430) (lf 15504007331) (lf 15504007331)) (lf 3342687)))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 1597575) (lf 1597575)) (node (lf 725166411895472272) (lf 981870487116922908) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125907840311491) (lf 1035944470581657684) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 8781650092559614853200) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647215) (lf 92368305848360) (lf 647215) (lf 647215)) (node (lf 335909) (lf 837764093523214380) (lf 335909) (lf 335909)) (node (lf 100344827939109294114947084) (lf 7231844327605877866504) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 909391)) (node (node (lf 117110136283283) (lf 9329115208) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 981883681256456244) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 7674566187574735667212) (lf 46734814781461) (lf 46734814781461)) (lf 3252619)) (node (node (lf 120407194820755) (lf 1026904284635512856) (lf 120407194820755) (lf 120407194820755)) (node (lf 1405152774043533336) (lf 102262635233338) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6510321755) (lf 972874286870429722) (lf 6510321755) (lf 6510321755)) (lf 3391803))) (node (node (node (lf 188423) (lf 3506557) (lf 188423) (lf 188423)) (node (lf 55528894275619) (lf 8043591156435308150824) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023044291) (lf 125352379449440) (lf 127008023044291) (lf 127008023044291)) (lf 843877)) (node (node (lf 7600842271574581133446) (lf 98965375221812) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 58827831877675) (lf 954857685445673004) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 972870987127537672) (lf 6376005711) (lf 6376005711)) (lf 7449747505)) (node (node (lf 84023517546408279848181766) (lf 1035947770123173978) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11215841098488869093392) (lf 1053944574500094006) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104422856248672326) (lf 6272586620770541846548) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293455)) (node (node (lf 85837127663781805736280076) (lf 981868288093667352) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 104466155454618) (lf 117654187327560) (lf 104466155454618) (lf 104466155454618)) (node (lf 6376087639) (lf 7674737335355692335136) (lf 6376087639) (lf 6376087639)) (lf 3260743))) (node (node (node (lf 756688309946753158) (lf 954846693215076376) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 125906229502117) (lf 92365419773992) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416009) (lf 999913474338046032) (lf 5436416009) (lf 5436416009)) (lf 59930565173291)) (node (node (lf 10805715081) (lf 119856096297014) (lf 10805715081) (lf 10805715081)) (node (lf 8633913991695816810634) (lf 1053936878858616876) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714439) (lf 7674755336560062316552) (lf 16040714439) (lf 16040714439)) (lf 2023603)) (node (node (lf 2214797333) (lf 1053968765970890854) (lf 2214797333) (lf 2214797333)) (node (lf 12148170915) (lf 112158239719478) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068439) (lf 6272613643467817746454) (lf 135804653068439) (lf 135804653068439)) (lf 3490077)) (node (node (lf 6375612447) (lf 8043555121041219354652) (lf 6375612447) (lf 6375612447)) (node (lf 12819325103) (lf 128650914381896) (lf 12819325103) (lf 12819325103)) (node (lf 1859683) (lf 972891879862042662) (lf 1859683) (lf 1859683)) (lf 3359063))) (node (node (node (lf 42334217805837) (lf 85769960259595) (lf 42334217805837) (lf 42334217805837)) (node (lf 783718705347707014) (lf 1035920281325846568) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 129207314800843) (lf 7231799291609604079624) (lf 129207314800843) (lf 129207314800843)) (lf 129207784521898)) (node (node (lf 14161207443) (lf 102263642062906) (lf 14161207443) (lf 14161207443)) (node (lf 97318390292621) (lf 1026919677798449204) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 7453151215494289850380) (lf 6107603027) (lf 6107603027)) (lf 7986798647)) (node (node (lf 972865490711134344) (lf 7895963151853741735960) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228309043) (lf 8053850166) (lf 4228309043) (lf 4228309043)) (node (lf 51133398278219) (lf 8781541974282720559126) (lf 51133398278219) (lf 51133398278219)) (lf 3260715)) (node (node (lf 14966841503) (lf 837755300651417628) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 8486529206778466173004) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 8781587032269226901566) (lf 1876069) (lf 1876069)) (lf 3490145))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 548869) (lf 548869)) (node (lf 53328528777241) (lf 1026906483658915868) (lf 53328528777241) (lf 53328528777241)) (node (lf 8338874188302428700867) (lf 981901273442500692) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 972891881875308612) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112711552966797) (lf 837761898727817256) (lf 112711552966797) (lf 112711552966797)) (node (lf 1384489) (lf 8412526040109193527340) (lf 1384489) (lf 1384489)) (node (lf 8634058123378647646346) (lf 8191029983444245594120) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7315742765)) (node (node (lf 46732801122323) (lf 119852807815175) (lf 46732801122323) (lf 46732801122323)) (node (lf 96768634470540) (lf 8043699249423435006004) (lf 96768634470540) (lf 96768634470540)) (node (lf 14430150867) (lf 5682272791614206427148) (lf 14430150867) (lf 14430150867)) (lf 892989)) (node (node (lf 50031738724379) (lf 774702703623634968) (lf 50031738724379) (lf 50031738724379)) (node (lf 93696104730988573316399126) (lf 918836583665827898) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765570287955625000986) (lf 7010483408616565243930) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3309873))) (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 85769960816668) (lf 11208532131) (lf 11208532131)) (node (lf 125358554259650) (lf 1026938370838528086) (lf 125358554259650) (lf 125358554259650)) (lf 127008828350631)) (node (node (lf 1433745) (lf 963864887586111532) (lf 1433745) (lf 1433745)) (node (lf 335881) (lf 918828887084433452) (lf 335881) (lf 335881)) (node (lf 112713566560397) (lf 6125057697579801018376) (lf 112713566560397) (lf 112713566560397)) (lf 131407411994799)) (node (node (lf 810733705035423890) (lf 112158239719435) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819243183) (lf 1026919677798645812) (lf 12819243183) (lf 12819243183)) (node (lf 12544308438262509764628) (lf 972881982512414732) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3178761)) (node (node (lf 8043618172539944263818) (lf 963853888912949272) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576050203) (lf 963882476215304264) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 8191210137324945391642) (lf 6510321741) (lf 6510321741)) (lf 3162431))) (node (node (node (lf 1368199) (lf 3441023) (lf 1368199) (lf 1368199)) (node (lf 55528894275589) (lf 92365419626536) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035945575865442438) (lf 1053967665184194660) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 991333)) (node (node (lf 5435957261) (lf 1026919680415924276) (lf 5435957261) (lf 5435957261)) (node (lf 102816082665643) (lf 8412679162496524402732) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 972881982243979272) (lf 6375989319) (lf 6375989319)) (lf 958563)) (node (node (lf 711652314142883974) (lf 125353386082400) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 97318390276241) (lf 119852807815222) (lf 97318390276241) (lf 97318390276241)) (node (lf 122610110881991) (lf 7674566191972782178324) (lf 122610110881991) (lf 122610110881991)) (lf 3277079)) (node (node (lf 86322065875085) (lf 83570937561112) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124077) (lf 1026940568519524424) (lf 4094124077) (lf 4094124077)) (node (lf 1004422578034032798) (lf 7674701308757696561188) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3342667))) (node (node (node (lf 106507) (lf 83571944390680) (lf 106507) (lf 106507)) (node (lf 1026919682631073957) (lf 918826689403387944) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99740291179273090748661770) (lf 7305541231908302716936) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13355938164705535475786)) (node (node (lf 14027202705) (lf 128652189450294) (lf 14027202705) (lf 14027202705)) (node (lf 33538393350187) (lf 98962489393204) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436448841) (lf 1071975467697684488) (lf 5436448841) (lf 5436448841)) (lf 991349)) (node (node (lf 119307280507029) (lf 128651921129578) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482805) (lf 116556286296118) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 972868789043773462) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277089)) (node (node (lf 6375596055) (lf 7822230220953321111580) (lf 6375596055) (lf 6375596055)) (node (lf 1564833) (lf 954875279242330188) (lf 1564833) (lf 1564833)) (node (lf 7181459491) (lf 8191291210914331230250) (lf 7181459491) (lf 7181459491)) (lf 3391835)))) (node (node (node (node (lf 286739) (lf 3391851) (lf 286739) (lf 286739)) (node (lf 88521357631641) (lf 8633995046589074866204) (lf 88521357631641) (lf 88521357631641)) (node (lf 55530505183301) (lf 1026937269984690260) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909249589412) (lf 8781587036667273412678) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 918828892453707914) (lf 92368305651752) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 26940786663433) (lf 918828887084285996) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162635) (lf 7231817306008113594376) (lf 59928820162635) (lf 59928820162635)) (lf 7315693645)) (node (node (lf 46731190509573) (lf 125353654517832) (lf 46731190509573) (lf 46731190509573)) (node (lf 3288719403) (lf 954862083492184116) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 7674521151578461880332) (lf 14698602707) (lf 14698602707)) (lf 210014640652382)) (node (node (lf 85232590957989897410068490) (lf 810731500642664472) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3691323417) (lf 8412634134196832010298) (lf 3691323417) (lf 3691323417)) (node (lf 122610245066955) (lf 972867689800564762) (lf 122610245066955) (lf 122610245066955)) (lf 3506485))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 6641602578033813061672) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 1053962166686449754) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 135805189808295)) (node (node (lf 1695883) (lf 1053936879865249836) (lf 1695883) (lf 1695883)) (node (lf 97318121808009) (lf 94566053642284) (lf 97318121808009) (lf 97318121808009)) (node (lf 936861435992506508) (lf 7010510420318724866056) (lf 936861435992506508) (lf 936861435992506508)) (lf 131407344681134)) (node (node (lf 954862087519273109) (lf 1053958870097805396) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16040452267) (lf 8634103146174271488052) (lf 16040452267) (lf 16040452267)) (node (lf 118761551708308) (lf 972888579582279692) (lf 118761551708308) (lf 118761551708308)) (lf 3293449)) (node (node (lf 18143888236565) (lf 8043699234030272217112) (lf 18143888236565) (lf 18143888236565)) (node (lf 11584834534455803985946) (lf 1053954470104891464) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6241755165) (lf 972886381498515482) (lf 6241755165) (lf 6241755165)) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 9060286475) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905424130211) (lf 837761894499958824) (lf 125905424130211) (lf 125905424130211)) (node (lf 40136939708425) (lf 936831193717538838) (lf 40136939708425) (lf 40136939708425)) (lf 6778593321)) (node (node (lf 3288604689) (lf 98965375615028) (lf 3288604689) (lf 3288604689)) (node (lf 129205167038635) (lf 981879284820557868) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 7674728314962298044424) (lf 14027448519) (lf 14027448519)) (lf 974899)) (node (node (lf 963857191810515078) (lf 8053850123) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466419) (lf 128649974579254) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 972891878654083092) (lf 119311441649815) (lf 119311441649815)) (lf 3195163)) (node (node (lf 87971467575436) (lf 6346436651858344083484) (lf 87971467575436) (lf 87971467575436)) (node (lf 4094009373) (lf 128649974775880) (lf 4094009373) (lf 4094009373)) (node (lf 1004422578034032798) (lf 7674638259462424887334) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490125))) (node (node (node (lf 1155211) (lf 810733704162213916) (lf 1155211) (lf 1155211)) (node (lf 88859811084653856798556166) (lf 8486484150990983086120) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416455883) (lf 5903624711100845686792) (lf 120410416455883) (lf 120410416455883)) (lf 131407411962059)) (node (node (lf 1812127763) (lf 9329115190) (lf 1812127763) (lf 1812127763)) (node (lf 33538124898317) (lf 837768493180338228) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912791199888) (lf 6051198665889813790732) (lf 114912791199888) (lf 114912791199888)) (lf 2023543)) (node (node (lf 88520954912905) (lf 8412417942723020161048) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557072917) (lf 119853210615862) (lf 3557072917) (lf 3557072917)) (node (lf 14564376788) (lf 7674701301061115166742) (lf 14564376788) (lf 14564376788)) (lf 3227943)) (node (node (lf 12819112095) (lf 85766739247132) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 981896875395989580) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 972891880533131312) (lf 15369789603) (lf 15369789603)) (lf 3539291)))) (node (node (node (node (lf 1138823) (lf 3539307) (lf 1138823) (lf 1138823)) (node (lf 10805813401) (lf 8634031075386093895708) (lf 10805813401) (lf 10805813401)) (node (lf 97926681079912863791333380) (lf 8634103163766457532500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 8781650089261079969866) (lf 7449927719) (lf 7449927719))) (node (node (lf 385035) (lf 1053934681110429736) (lf 385035) (lf 385035)) (node (lf 2751782921) (lf 1026915279751790636) (lf 2751782921) (lf 2751782921)) (node (lf 59928820162629) (lf 8781343808202534502408) (lf 59928820162629) (lf 59928820162629)) (lf 7449960551)) (node (node (lf 117108257235091) (lf 8053653511) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 8043744285419708792884) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 972862191302819852) (lf 14698569875) (lf 14698569875)) (lf 3187075)) (node (node (lf 120407060603027) (lf 837753097467379736) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120606761) (lf 963872582892437562) (lf 8120606761) (lf 8120606761)) (node (lf 122060489179290) (lf 972870988335497242) (lf 122060489179290) (lf 122060489179290)) (lf 3277113))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 810740295527727144) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 1035947769116541018) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1108012517094375590)) (node (node (lf 1433759) (lf 94567329103916) (lf 1433759) (lf 1433759)) (node (lf 96768366002312) (lf 8633995055385167888428) (lf 96768366002312) (lf 96768366002312)) (node (lf 1695823) (lf 972868788104249352) (lf 1695823) (lf 1695823)) (lf 7449976913)) (node (node (lf 47832447000599) (lf 116557561659476) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 102259413696566) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 6272568606372032331796) (lf 1761367) (lf 1761367)) (lf 3211535)) (node (node (lf 33537051025421) (lf 8043744270026546003992) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015911211163) (lf 1053958868151468104) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338135) (lf 999917874867585050) (lf 6510338135) (lf 6510338135)) (lf 3162439))) (node (node (node (lf 79791760605869319544422404) (lf 83571943850008) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 99517413531813) (lf 954855485617012776) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416069) (lf 936853183950094398) (lf 5436416069) (lf 5436416069)) (lf 8120770601)) (node (node (lf 10805715085) (lf 9328721974) (lf 10805715085) (lf 10805715085)) (node (lf 129205167022243) (lf 8634103141776224976940) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972619) (lf 972886380290555912) (lf 14966972619) (lf 14966972619)) (lf 13651122103079349665842)) (node (node (lf 18143619768329) (lf 125353386246244) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187603) (lf 112156629106742) (lf 3557187603) (lf 3557187603)) (node (lf 118211661586583) (lf 6051225692985136201750) (lf 118211661586583) (lf 118211661586583)) (lf 3326235)) (node (node (lf 2214846491) (lf 756690505747988508) (lf 2214846491) (lf 2214846491)) (node (lf 4228309039) (lf 125352379449416) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348640) (lf 972885282792177702) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3473749))) (node (node (node (lf 1155085) (lf 85771235885084) (lf 1155085) (lf 1155085)) (node (lf 96218610196643) (lf 92367030583336) (lf 96218610196643) (lf 96218610196643)) (node (lf 129207314784459) (lf 5903633718300100444168) (lf 129207314784459) (lf 129207314784459)) (lf 130857656139978)) (node (node (lf 14161191059) (lf 1026922978682372154) (lf 14161191059) (lf 14161191059)) (node (lf 90673421238057828838834188) (lf 963869282075738164) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027423888) (lf 7010429357724455305228) (lf 14027423888) (lf 14027423888)) (lf 974951)) (node (node (lf 720660063086346376) (lf 6862945483724127797272) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12148162708) (lf 125351037239350) (lf 12148162708) (lf 12148162708)) (node (lf 14564360344) (lf 972885281718435862) (lf 14564360344) (lf 14564360344)) (lf 3162411)) (node (node (lf 14966579355) (lf 1053928081825644572) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 1035940071327137868) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 972886383914434622) (lf 15772442819) (lf 15772442819)) (lf 3375457)))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 8486484144393913319452) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 1053958869091172436) (lf 125908377182403) (lf 125908377182403)) (lf 65427854647335)) (node (node (lf 81605370723245044590002182) (lf 810742500255236140) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 2751766537) (lf 7822257251347178405932) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939107644646129676) (lf 7305631303900850290696) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 909359)) (node (node (lf 99516339658901) (lf 981896878281670732) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 8412697181293080428596) (lf 7449468967) (lf 7449468967)) (node (lf 51132995510293) (lf 7231889365801174908940) (lf 51132995510293) (lf 51132995510293)) (lf 3260675)) (node (node (lf 120409073901723) (lf 1053925882802389016) (lf 120409073901723) (lf 120409073901723)) (node (lf 1405189058061467672) (lf 1026922977675739194) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 6241869909) (lf 7231979445490303877146) (lf 6241869909) (lf 6241869909)) (lf 3440955))) (node (node (node (lf 319495) (lf 3539325) (lf 319495) (lf 319495)) (node (lf 29140078370853) (lf 8412526037910170271784) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023109831) (lf 1053968763756265568) (lf 127008023109831) (lf 127008023109831)) (lf 991335)) (node (node (lf 1187857) (lf 981883684142137396) (lf 1187857) (lf 1187857)) (node (lf 90067113590792198824411146) (lf 8412670155297269645356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 7674638242969750470664) (lf 7449747535) (lf 7449747535)) (lf 893009)) (node (node (lf 84023517546408279781031942) (lf 1053962168901124186) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97318524526761) (lf 102262634922038) (lf 97318524526761) (lf 97318524526761)) (node (lf 12618104422856248672278) (lf 7010456383720266088468) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326223)) (node (node (lf 85837127663780156267462668) (lf 8412697165899917639704) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 104466155389082) (lf 1026938369496236104) (lf 104466155389082) (lf 104466155389082)) (node (lf 105784551419033653416149022) (lf 972886381901168672) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293511))) (node (node (node (lf 83572548509830) (lf 981868290979348504) (lf 83572548509830) (lf 83572548509830)) (node (lf 810742502202319010) (lf 1026913080728682536) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1663051) (lf 1071971068376105040) (lf 1663051) (lf 1663051)) (lf 59930564976683)) (node (node (lf 11879456905) (lf 9060483126) (lf 11879456905) (lf 11879456905)) (node (lf 8633913990596238000266) (lf 98960878780468) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040845519) (lf 972891877848776712) (lf 16040845519) (lf 16040845519)) (lf 1859795)) (node (node (lf 1677893641) (lf 126451891093511) (lf 1677893641) (lf 1677893641)) (node (lf 12148170899) (lf 981901273039798326) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 7674566193072293806102) (lf 135804116066455) (lf 135804116066455)) (lf 3522845)) (node (node (lf 2080595991) (lf 8633850931400998748188) (lf 2080595991) (lf 2080595991)) (node (lf 12819325087) (lf 8043735291414593568844) (lf 12819325087) (lf 12819325087)) (node (lf 6913040483) (lf 8781587019075087368230) (lf 6913040483) (lf 6913040483)) (lf 3408215))) (node (node (node (lf 81000833945388945089052676) (lf 85771236081692) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8486285992611741450374) (lf 1053934679835361320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314768067) (lf 7305586267904576503816) (lf 129207314768067) (lf 129207314768067)) (lf 1071985919098699946)) (node (node (lf 12013756563) (lf 102262634921995) (lf 12013756563) (lf 12013756563)) (node (lf 95119232770189) (lf 1035926877187407924) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933443) (lf 7674512144379207122956) (lf 5704933443) (lf 5704933443)) (lf 7986667575)) (node (node (lf 972865490711117960) (lf 756688306724732952) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228309031) (lf 1053967664244621366) (lf 4228309031) (lf 4228309031)) (node (lf 51133398212635) (lf 7674755344256643710998) (lf 51133398212635) (lf 51133398212635)) (lf 3457325)) (node (node (lf 8191210140627843104918) (lf 918820090991411228) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161600707) (lf 1026932873280389196) (lf 14161600707) (lf 14161600707)) (node (lf 7315693667) (lf 999917877283504190) (lf 7315693667) (lf 7315693667)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p39473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b461478ed08f531d143d44f478b96173479ec50f0b311eb63f987ac9da3032c7a4476f863a00fc0f08f470ede3b423b9cf3d0ee53b7e1c18ede8edf1dbc41587a88f8f1ebc3e3474d905e1d327c2c07103ee3dea7c1c027084d018602180609f0303cc015457f83da02f2178c5830afe38ea062c2f1018a1e0a7b3c03f1ecd1cee06e805e813f1cec04f4f7f81ce3df626780bc9ef7039c7bcc4d101791cd601d809f00761cd4417872700a20a1c13e4f7780d63c4a7bac7b70e4d1c8601d806d0e423d627b9c74f0f713cc6798820c9ea70fcc7a94ef59dea027a7b8c3171da13dbe2d78e3a9edb039c7b44f6b8f721f0e41887c29ed301cc19180bc890b01d42424f6786fe09d277dc03b013e1cd4417872700aa00147a547bb813e3bec09d4739813e1cd439c882f10561c9c3dd8053000e10ba244c07509113d96023832501793d860f080691ec13d8e1c28ede9ec303bc7afc3851e253d763308e3a9ea3032c2608f509eb312e401d83f31eb13d6e01d8f5988a610c27abc09f0e721cac02a473f8e7e027a7aac03b02ae04ea7a9c66308d53d461528f4f88aa1c7601d871c9e9b1cd404f4f4b9da609ba7a4c15b1dbd209641b88250dad3d1e1d383da9e8b1cac3c24f0382ae032414783111dbf00ec78187f30ee609b400780051dbd3c0e01d872f0e923c0a77acef504e51eae40c87aa9dc7027c771820c9e871d143a84ee7802a027c77387189e8301140fd854b02911ed641587b49e7f08a418347c18f5e1f0279ec7f30ea93cee114825e8e6f1cdc04f4ee9874e027c774818a9e2f3c5c1054f3981de04e215fc3a7057d3cde2ce85030b66161a40fc047103d3cd603582be9e6721143cec8370f393cc63a28764811301bc06c830101113cbe10b81cc9e5b0c9413e481f864a207a795c8450fcf20dc3f3473d8e7a027a794c7e30ffe212a3e9c8370fa53c9e37c85b70e253c960fa83e09e470d641e983ac8393035c0e44f2189a602f278fc4df0b953c7606a87228eef20bc3bb4f1b844a187413a4f1990561dba78bc7650e5720ac3954f1582ae082a789c03d013e3bec09f479b90861e6a788c0b907c138ee36b870b1c76208a785c8410e253be63738ebf10831c2c71d88408ef320c43bc4ef59df21dba3b5c03f1e151c8e03780888e431f0404f87230e7d1c5e3b587730e2e1c8439387bf1de93c3e39c809e8e3b027c39a87390e2e1c7439387bb1deb3bd402a4f0d90561eea785c22504dd3c261f9853b086d3c1e0ad8ece9e0b03bc77b4f0380a2000c09c4f0180ea3bfe26680bc9dfb3bec04f4ef79dee027a3a2c82b0e893bee3a28ef990561ce277bc73b1cf204e23c3c7210f0d3bd60038430839301bc0e480888e8320bc3a04ef3807a00bc06481571d9f014404f8ecf0e4d1d4e40c87529de31edc3b04edb9db61daa777c1df0271017e021805e9ddb20bc3b5405d808601723a7c8310e9d1ede41787b69dd7027c774c74f1dcf20c439b4ee58416027c771cecf0ec1069e03881a69dc303c40a347478e8e20643b84edf8272014476ec7411db720bc3934e6b80ea39aa76cc7210ee53b5e422880f906e203a76ac0d104153b4e3b9809f0e421cf2768c22504d91e0e19e809f0f063b3e41787349d9b029c1f04ecb808e0cc440fc22704f9018e02180628e4b1c9440f4ec98b6a1752763c4e109553b1612d8374835701c40d54e719ce21e6a119c23104661b92761c5a9040e175a760c08309693afe37887129d5f1c2c2ec8eaf10693af6737802a9d77175c37584fb0ff61f542914eb98df61c4a75bc11f1d6b0d6c1bb4eb38baa3ac63e98eaf906e1fe2756c2151d5704840e64ea98a0e15b4090852e9ce3210c3c4478b8e1639c43c54ea786b63a960918376904f209c36b47d5905a1f52751c7d10fcb210c3f247dd90861f72750c3bd077e0d8416d4e9f905a1e2a74ec2190106073a74dc6ff026e14fa74cc32d05b13a5e19582da9d2b108425544f788ee12aa276c4ed015213da749c6eb09f61482748c02708453a3e115822907813a361de83c100e608a419682da9d17156c2a981029d13010c06f82af00b93a1e03a84d507fa12225fecbfd0c7a191c6004bfd97fe18fc5fe4dbf9b7e11446e04e8599be114466b4e83814a02a42e547a7905e1e9a740c0a90172087273fc04908861c042204e7d808603740b7805e9cf71ef473cc8190e8d39de1ad83749ceb02bc05a802a9ce71c2c4028e71905a20e2737c22b045a1b92736c04909aa1102735c4d7091139a626f80bc9ccf1b6436f85649ccb07c42e34e6381ba010c0ba805e9cc305c42bb4e5f89a213d272ec04301be0abc0304e5b822a0944015456986521ac22b1c5690db6158a72cc4d109ea02942e54e5783e2087272ac5650ac61c047294e4980ea0fdc7244e53899e172602483f5088517162e480b90b89394626784f49c9f010c07080609c9b07c426885ca9c97010c070805e9c93128c26684809c8f133c2204e458a22144c37183751c8709540154e418b42118c3428e3f8b0a38f638587e51c77210c4194e39845e0b6271bc68508c619aa401c837100538d617a8e338e161dfc410883a9c631684231858a9c5f18b47124e2d8b3a161a715c843108138a608081a49c4f142c286802a9c4b08bc19582849c4716742d985030b09388634585a70935387e27384eb17f5) (ReplayFast.packedGroup 6 0x427612e8378a137142484cc4210a65425e3e587f88cd71a1c41987f30cd542562838530a127096c1bd50919052202c336508f8dbe18241fc8422a11b141c297508b8332422623b8598a10f1084307508584ba39da841c2cf0781420634c866aa0ff17ac33b507d88ee164a83dc7f30f9124463288910a0f31fe42ea50778332165283ac5ef005541ce2da8588a0e313f4837c7e920db1f54291506b89d241a6345849ca0cf17bc2f6802aa0cb1fcc419506389c21752830c5230a42041420481d3096a080427085daa0bf14242c950418b3e410282ec12506f1416e08881bea0b30b3c33c50578bd6182a82ac83306a61e6c1d85053859e0eea828c7cd0fd5413e1ad83baa09b0d4c1d8504b84520b6a822c06d00ce4112824c06d00d6410a823c12506f54116274849ca0871784336504189fa162a81fc32d076e3c9281ec03f0f7e3c3476c8f0f001609ba81dc06d098a1ec281cce9d017a01bc0e74da7834e369a81bc3f308aa40d621890339eea0152818c1f101ca3de273dc03d0a7620b473d813ea05f0c4c1ed502d8062032c152845b00a940ae2f88676a0530c4c813c73d0f5a0f6a812c031089e10c4811cf7500a540862e0901f8a1e164a80ec3810271406e3728e6f005617b4132501983ca0e1409c5017828e053c2a5817ea02b03cc0f581c30345099e133826106ba0dda0d3c1a3034e04042c95013817613c27c6c5f91f19404601380f501ee1124311c6230c521b92807c3851f31403620083ff0dc9402e3e0842e9dd301ac18c8ee89db73b6c1374f39870a3ce43a3826ca01312ac046500785263dc2802cf4b0845400e2678442a003134c3584fff8a0e14b27fec80d0fd216127fdc1d71fa93fe627e85849fef13742214ff589b611227f9c78b06e13fc602281f901793fbe0fd81469fdb20944228eb89fd717ac3044fe986fe3dc22bfc0450afd177e2ef86069fcf0b8c1a64fe5874e07840c54fe387be02f27f0c32703fa3dea734c1fd1cd13f7e094812f01ea0dd27eec6b10d5e3f6e2f8867c9fb303c40a74f9183f201147c84fd79e96109a7eac02d03623c5a7e9c5ab0e153f4626f8fae9f9f0fd42204e69866a39a27e6c5f10c6d3f2e1c18eef1f931d1c1394fc789a217327e2c4db08813d867b08f709f870e0c7774fc186a60eaa7dfc4cf09dd3ef63f685849f771e6c4194fb987ea151c2204fb787ea108a7dac02908493ece3d8873f0e4e1f0402a8007085d3ec629d813e9f5f0cd43584fad82323eae126802a9f533a3c12f4fa78a6e171a7d2c3f508913e8e1d183e09f4339bc1324f9f89ba17227cec3ef08613e6e0fc8f7f81e2051a7b0c7710f2e0e727adc3351eab137405e4e739ce6181a7a9c7411ddd3d4606a80609e9b0fd42134f4b87f60fe43724f1b80a23b747774f0981ba05bc02e4f0390723bd63fe85d49de7126c710c7cf1071210e0ab8eee8e6b011c39a40c580ce031241fc03f1e9520f601f8ef4907701b47a8472189821c8238bc0410e2d20de0ec8ef2857f01ac15f483580da3d4a418c31d1ec120be0208f1a905b130c784482b80923dfa413c1d91ea920860ec8f02903312ec7ad405580760152028c03b00a1015e01d805680a700ec029405980760162303c6e90c0d062e034818a84db00fc13642c180d60b020c6c0690319063e034818e886701042194431808210c2233c06d08cd10be020842e886f010421b4435808210d2138c03f04e109d601f827484df00fc1374273807e09ca09fc03d027d04ee01e813a827b00f409e4139807a04e2232c06d08c911a6036846880ff019c03f481389d238821b8c6ed06e1149e37585268a4b1bac29245238dd6148a161c06b058511ae036846a8a431bac290480d905a209a3f0c82d0fc11e4e4168792900b20b440247ff906e20d23e5c8370f951d6e41b875a8e3720ac38d47b1905e3d323d2c7b10f491e463d887908f031ec43c0475f8f621d7a3fec7ff0ff91fb63ff87ec8fc71ffc3f147d98ffe1f623e7c7ff0f9d1d763ff875c9017208440948079042202a3e6c8210f991fd641088068e3f210c38f47f3908620323d7c7af0fe91e663f987988fe320643f8479790321e5a3b3c8190ecd1c6641887188ed320c43b4470b907e1c2a41cc83d0e1520d641a870a906720cc385482990761c2a411c8390e151b5e41486d68e3f208c36b40158e3e005238dc71b00291c6638c80149e2f032401d8f169f330e9c0f0831907b53dc601f8f709ddf03bc01e8eee9e5b011c7964e9780e63a5a74cc0731d31391e0248e469f2f03847284f9581ca397a240c0750901023e037808e811b01bc0464e2f808e38ba13ec04704f9120e03a8482890f01d42434285808e0a12140c047050109fe023827e8507011c14142e180e60b8216cc07305b10b6e03982da85bb01cc16e4e3980e638e216fc07305bd110e0248442828f01140a3414d808a05320a7c045029d022e037808a829701140a54149808a0522714c0711c51069603881a4834701c40d141a980e206a2222c0490889111e0248446888301242204e6d87fa39b2712c0471c493e4e06a805e9f230cd47904f8f8bda101a78bcf1700a13b860f6804502c63b827c6c5f700551dfe410877e9f1717ac33e4169808a07b40b481469f130c4c7c3c0cf06793ce60f0803f070a3ce27a4c019004e110a224c0490891)) (q (ReplayFast.packedGroup 6 0x17fc45688ab84b6182a454c3c90b5a361c3739093115a22a441c85ff0dad22a63ec85210822228a429c06f00e20e4c1c68853113e085c08f81ca914f2284453839310a5229e0378071114e21b409081d0914f0e1c45481871b161fbc455838711523cdc453838d0a0e15b444f81230a5d362e1c388a9030e0f243d28f229b0f01d403884f909fa166445448b180ea01cc3478685115a3e2c4584d4b8b5e168c48f4d43820a074269ec70b0ebe06fa473c07300e221c446c88dd11ce22e40c38111057a34f247ac85d07262362461c07500e61a1c34888c29107118c2c247db89fa148a1c3c07500e20e1a3c9c7910fb50e1e2848598821f02b4055837d11ea043c6a183e1070d00b60168050870f007c055814702a204c4037807300e221fc47783c906b2352c6ca8d13075a1e7c74f879311060414770816507d6361c64680c3005a1bec1c38293113a01441a2872d116e1e5c17683710741220e038801f0156051c441816b1b49352e00f80ab029e061c7ea89449a87043c6a1837c98a301cc03883b118a23eea6a2c80b0f41350e1e988ee9a7f202c3344d27898240da68dc2bd192b4194334492590821c42491c3c7224d230e4928f8b124522fe340868d1161223e12b8308910701bc03888c3111d21d643a88b9072e221243ac38d0722220a087c875003e02ac0a3810f029e153c2b688f506fa02bc05680a100ea01bc1f084f5096222fc32888d6917f028405784f51b5201cc03a80af015a3f7433d86e7117e194443948bf8046108c1e48187117e2414481891509fa16d472048bf80e20f4c6d18d9f0896368243ac01f0156051c087814f02d6059c7ea88f506fa02bc05680a100de01c446e8875127224241e983e109ea230c2758da2821f02ac00f814f1faa23d41be80ad117e043c43a83e10156007c0a78fd511ba0f4c0378da71a9606d469348c3a25e35140da8d1a911f34fc6c341698d1620e2087c0ab003e053c45f908d11ea0df40a3815100de01c46c581691bfe061c44788d91a86345c64a8111021e0304461839d00a21e663cc872e918702b40108071050e0a4c13e8d92911f37fc0c3913b11860ddc1bd86e100ea01cc0388d970722223c12b88ab057a19f44a4513b86b2061c2d183c904021b9c1e983ad0f461e943fe870b0d7e176a6ffc87110ee02bc055807500e20f9c7a38dfe9b1702ac45f88f506fa02bc056807500e244ec1f08f471b1621dc6ffc3d30b6a37fa89dc8711b17061c03780711b16350a461c38d1185362e6c581b91a2d22fe05580ad07c222fa89cc1871f760eb268ac07500e61a1c3488d1511cd36ee27a84b0917f007c055814f1faa22fc49c88f506fa23846d4c877015e02b403a807300e2061c7ee867b07a6252434c8da8917f007c055814702ca3b84082814f1faa23d41be88bf024636ec43888d911ba16a40c384fd0a461f443f28e178b6a161a6ddcfd500de01c470b83d310ea36946dd81b11a4d3f5603a80711e79385e0a883d300de369c0c48dbb1a4e331c1c88fd49b4f01c46d248bf80ea007c05588f506fa053c0578071025a141c2cc8e17117222fc43781871e8e0f4c2da8da69c2f01d403880ab003e053c47a812d0a0e16641be8075015e02ac038838d10e223747a381870b6a36da700c217039d34567c588e491eb01bc03888f31dc20742479c06f00e2073a469c06f00e207421bec8d312021b9c37a837c8b0706e40d78d1486fb234c05780ad015601d4039807107c23d1c7ee88f50b2e19ec47988f90b6a1a646f48e011b72385c387866506fa160c89bc80d108d44d619b86c2a26702bc05084f4a0db41b44115131a14e148269fcd3f0372344a897c1af036233da896cedd027144ae1928227055209fa894c6870d421ffc4229114a24f1a1c15e88330f360eaa892c235046e1b92891c6e5046e0f02279c5cd014a13ca7b5c4c107e610dc7b5846aa24313141f9861d086d447e30e8434a23b03bc3dd511ba17e122288cc31d03d23c3a17ec0d905fa023288bc1f5076e068a88ac6f70e21444e07181ef01794446071910f83e202f2886c4dd088d442e19182fb221308a416c510787522092882c0dd00b943e602290f8a207143c83b51018bc2181a87fd0ed017a01c41e050fd8922123467c5023a04610ba87dcf2b0b0d43e60248562a1ef039406b8cfea06712ec2299033086943d62298434a1e711646bb50f18c5a0a12877c7fd107143b6039832d017943ae07680ef19d51eee01e87baa1d3077c0c58f430275439e05480a70d5d43961a48085060d0b06187822305ca0b02871c4c90c2a10c2870c1f301f2053a86fc54709b6111a859c4d521653bf60ec8efd027943761db8e98a1b719a486cc3d121af0aec1dd47eb8fda212c3f5880b0d32199c86ac6cb0e1d434e06c808c9bc70af434c8de2a1a3021c0e950cf89be15a2866ce2b0e1d3aee3848eba9acf0e046b350cb89f6148a862c4fb2189432638485b71e4e175c863c7fd10954316793852321871f5442350c1823e0dda85fc50f0b2942f607981a2a1771a6438850b98dbe182285bc5090a5942d62ee8676a1670ff422150b1810e0c2a857d0a70a4d42b625284eca157129c4b0c3f7084524464888960a1531b8430750a78fb220e2852c5b50b3a175a851c5090a5d41263419048a1430d6c1e050818d02420284fc5090a65) (q (ReplayFast.packedGroup 6 0x43bc2ed51618af2171a8afc1d9019e1eea8aec1e722b714ec09d4e0388b6117470151598c12455e36f8532a2ab15dc2ba91538a0e14ca89fc0490086332e89f8ccb08ae335289fc451227d45461c28820a29f012402286df0db215aa8a6c6e30dba15aa8a5c0cb051e0c443d887bb0e4e000c028514988b638128a3c225107d1dae18b876aa28b337424a8c6aa287167c3ed514188ba383289fc44d199d44f62f4860aa2771b7c36c8566a25f17a43074f638f861db231cc31d1ec518d631c86d90c6944762c981a4a18b1d0409c50a98de21c3a81bc4770ced40d61c2831d1df940be04384b4a04b077c88e4fdb8026001481a4c6f808a010c6374fbb8b3a3c2a772c10d0a4d3b7e1f7902498df34d4637815d18db05646364c6f808a34d40218c7702aa31ba69ac16102be056c69a4edb84ea1d1c09f4e21a19a1fda700c19903991f763ee8e9a9bff3acc2904de384ba36ee85483749b5301140218da9190605646504da982c2056c6af4da78092011c6d2c5e90c6d1f763ee87f69b471cb43de8453085e001c0294da18ce619d43184d9f83b640ba6cec311107d365e0ad8ede8e2f1c5c1374d958442364e18f826e9b1f39d42214d8b8be219fa6c3c33107c135d625383f7090135ae0ed8ee49ad308cc13e4d5d8b02063a6adc1df01de04fa6acc0d7038a1c8a6abc0a3014235561fb802a82c7058c0a44d37862e09d268bc1e5027d345623790209a270aec22f867e9a1f20a440586669a171a4c24d4d098a1e164c859856a9a0f07bc8764c518d0216d462886d10d9a199c76b870e98a316d434087eb11e91476368851d0c0d25862d290c492770f3c49d4955811a073a4a9c477096520263e7880892932584304493f8bd60b2433c493b8d2601f4498c8290f9a1282496c471096124ae1af811d06f123d62ce85b50b0923ce2d38e211025239e34b85e30ccd2396043830691c301d40398fda90eb04b447086470ca6224c46c887491c304b4477889d0c96256c46c8389119d23761a2830691b701bc039830891b301bc039825d061123260378073111d231e12b8302915b01bc0388217039521de76d8054825b04b41be42e98fa21f7429f412d825a0ba443b88a9070e251445b806f00e222b443f81d102420494435838b119d22b6494810f015a02ac037807100fa061c683838107c2344a454c0af014201d40378dba90ef04b445b83c712a20ba41ac810f126e1bac2d288a90d1a22b44b58951015e028427a807310ee13ac48e48c38dfa178c71d48ad80ea01cc33e85dd0be238ec37e8962915301d403884f909fa16644a248858b4a1bac44b4879866e38d243bc359057a248c1c08d6890cb0414291486380ea01c42cb486190c2343c2468d0a90c3124424a8d7490bb0fcc773485389d23c0a428d0ef0bad0ba6477812d825a23840878853025a2144430838710ee24e41ac83c70dce02b4037802100e2168c0c3838d0726218c3858c510f4a21741d682e905da0dfc1c08d591aae21946ad48638a3601d403786930d22230c43184b308422212432c2a904f92186429812d10a221e4430892b06b216b4373888090c304b405780ad00ea01cc4a4885f8cf619f42f886b090bb0d64683838107592146452885111c11b5e36b87d90a4121461c98860825b214c0378071025a219442e88511c02214c09688a890a3217c1c9885090bf01bc03881d1024a0e4c1c6885490bb219445488a510be16941c9885c91431f7474d485f914a23cc47a820111421f643fe85d70b6201d40378071072607442cb81050a4613f442f48a990ca21e605780ad015601d403983e11fba0f4c33d8de310f1229603780711c0121c634988c290cb0f1c3738d1510e2219446c85a510721f643fe806f00e2229410081ce914b16942eb85b10b4a01d4037807103a2165c08287db11b921960378071039e074410b812510b20e6445c412d90a60f1c373810f0b5204b44328d1511b21c2c41983870ebe1f9446e81871e6e236c45285a9035a02ac050807110b2087410381bb02aa3552452c06f00e601c42b68d171b2e0ba41768d9d1b1e0fa472e817c90cb043c429812d0c8e219244bc35911030f4c491486586b216a437380ab014201bc039838d0726218c4428865110224c2432c39307220e3445288c910ca225c0919092914b16a437380ab014201bc0398880910b0f1c4968955070e1a1c15e893b030e3142431c07500e63e2c4968863118e3a94370867c825b214c087812d110a191c4724885821e16a437380ab014201d403780730c8e22044aa863f1fb6254a440c3c70d0e3eec454412d8b5222843ec851b035a01d400f807300e23e2c4408367022204b429184f9071a1664473488191020e4432b88d6910316a445087d9078e1b9c452870b0f4a220444288b92126096c08283750a4e1b84455c4090c19220603985a90dce02ac050806f110222a61ac81ad078e0af449183b1070234246b581b1036a357469b81710439220603a80731f1617f446488971102096c453c6e106e9229603a80731f1622fa450c3c70dce01d403980711072345434386910dea0d641c8838d11021b7c2ee85990dae13f449f8f8b1275220603a80730cfa255444b88ab1191214e37388a10dea0d6445388a510a621b41e485ad071a0e4444f88811b0e22a408285230fa21f6438f88390bba) (ReplayFast.packedGroup 6 0x30cc61c83cb0d2209143789071107220a43ec87f506d2492c28e86018c0238ea96bc59f0b4a30ba96ac10506e128762cf85a514394b4e35086f70e1d4b4627e9130a59f0e3454a52cd871a2dba549c38d15254b2e51f839115d14b262cf86eb242a48dc71e52c7904620141b492c58a3a38ea961c3cb25412c762cf85a516394b062cf85ab0b4a2fba838c6eb20e21a4412288231d3e1f549195071959a41c456952bf83020efa95ec38d15194aee29d8d02a32b1b541b842f3882616ac4088815100a1f3c8ca82f3093d4ae62db870ea56f16ac41452a18b564a824fac5a513e94ad694f8adc950f1a0c3438a86a0eb41d430552b3871a2d82958c5b71e154abe940846f0332471c2ca86df0dc63a341de860f065a129c16d81cf248e006c68352ad8dc23a32946c6eb0e1620e43c887d90a46149c36a8409251a0dc2898c6eb2261491e04181cf248e074294ad29517094aae1c68b7ea55306040dd52a7871a2a5a404c49f1012181a952c38d16c52d4e1c68b52a5470e3454852a188261a143758839104647743e78805093e0bb48ca529f871a2a6294ec8291016239a94dc38d151d48ce919837095071a1c3428a82a53301f424f51cda39a47040cc81cf03a2085c0955297900a465294ac3511fe54a4e1a88370a52338cc17b51cd804a009c8e6528f80fa20e43e7849ea5134a241b8528d84761842945c25906094a2636a8524a50f1a143418bfea50b0ae48c0830aa507060485f52818a2e06842ca527f8e0218c293ec3b30dc949ee2db8850a4f30ff426a8482a4ef1b8c1de5275877607d40d24d0f8bc21a0c687527389461334296850b0a121222938c4cd09e949be0548488a4db0d14159526b830e281a934c11b0055499e2de8584a4cb1be42de8f0aa4c7431c2ea52618912133425a4f8180ea14b429783f71f0130862db8c20a4bf191c3248bdca4bb1b9c3748b30a4b71b9c37688caa4b302e40a35257804a009c17080bb091149563f39078a4a700940d5525193860e2c5ba5241803a4902927c34506154936288802aa497149c290836f0a39410e3419042a45748ac5955249841e02f2923c21502554916820810503020742921c191039d490605a8488a0c313f490a87e90fce1f543fc9060a47f1c042b0523d9c7a410291dc40507ee182291cc2370452182a90dcb0d24362c4a91bc4fd242a48b43f4523588121822919c6d50a4522ae11d88aaa463039427a522f89b21aba916c7d506da148a912d225187148ae6288b24a45306041de5071a0e24852913c4eb21dd489671e9214a4470d3c1de5221868a487e12c830aa43b1bdc34d870ea43731445874c1b8d36306a90cc31d1b2d485e3f388f4a42b13f447a521380560d8c908c5130dc9483e47a8ea30a41483662185b51871482e3f287f6a4133a7c3f4519da33a05f2826c3c52099481e1a4830aa40b08a4307520388223a4a900c651160147fe2f08824a3fb420434c91fb9016212438851f98dce1bac58a51f78d3644528fac38d16ed47ce6218b7b871a2dea77ec03d1df947c61c8898ca3df044451650658d0241928f6c38d07320e5c4ba51eb84020faa8f4c6e923b9479e117832b05c147961c68b64a3c72d941c68c1ea3c33ccc38851dd8d0647728efc7f3210141561e29054a3bb178484851db8dd60f340888d3ca3b31a2462351d7865e1aba832d065210124ee2d7893aa02f07ec80b4ee983c23ba26d1c0cd1b45365e1498d96a23300fc88c44f389a213ca819c0cd206539ee0f38e7a9e730c7479c501189ba4042768c3111da11c860668720a32b1a0c8ca514988aa4522628c69918a135760f18d5c8fd71a043f5511f8992447a889c327222547560f885cca1d303bc874501d83ca4072839c59d20e541163459044857f0c6415f4835898220d2417c31b105d20b6020882ca2d707dc8b5416383da058a880c6832201361e0fc8d86a3a71a0447350f1866643c28e8c5a52195470e1e291c291631a4c4584e39865638e28e0d1c10119473e24284830a120fdc29951cd85b602ec24151cb8c3a1c5a8e4c1990b2d471e0cc91c58b2a1b8c1e051c380d201ac82651c1814e02a416d8029090546fe26f91bd865e02f27dcc4db1f7146ee27485d4a3731c2c3af81bca36f1bb41e28828a36b1b741dd51b3848a0bda8d8c19922f946be41487cd093946b671587c8a3570c9414147398e7200040069022a353089c14051a78dc218da8d2c0cb0e2d468e1c188d4a3433b74029519f86b60ef240fc2a9103d46760a68fd902fd466e1728f889fb7136419786730d591c5e7ed8716a3330884144826ca32f137c0fe85ca9a6f089469b5195882644028c9c68d158146461e683cf1515463e69a8c8502aa31ca8c4c6492311463632486410ca231128a0d1410c7e194c530514194ca190c5ed4e859d0a11548a0518ba3122f5c3298a5ea31319543288a7aa30f30742098c00a30b18f4324864717b52f4e5eb863f17a5460e3a3813ca3030354045517f845209828bec5090b2945ee0fb90bca2f31b947a591778bea00aa8bac3f51c8d45ce1e083e09d2f08bc74b5171863a0dfc41e516f82c20324028516d8072115c3028416a2d7135c2c885caa2d317dc23a86768d57089c14246a98d5202ec3555167859e0c128b2cf43031d34ee639815b1a75364e30e8d92a2c7167c27e8520a1df)))) (q (q (ReplayFast.packedGroup 6 0x1d422f85a1156e0f4456b848517d602ec28185bd1d421fac0c0858c95af46c4525c421149618222bdd1d30bc64b7c408857b10192ade2d08ab725de4c5a55bc421157a1a1c4739311071a2de2525c6df2609283e34c908106d2199c15d83d10da20efc4efc1810b15267e281926692cb0f441b4c6990cce1b2c38840c5a56a267c062836923c647cc2d289df13ee1bb44b2824510461f5474f85a513be283c0889232941f191c51649659496311a497c6ed104620a474f877f06e20bdc03b8d42915f08040e64369818a267c8f9892f115e2f6420183f720ee12141b484cd07962b5c55b8acd09d2104c2da8e08915f267c8f98a0f079622bc6058199238e11bc2ca8e9d0dc625941de4c0b88be48da507c99f141e06648e3928108de165437183bd26060cb400d924707be43fa507c99f018a47cc4978369818a27dc22f85a50dda20cc3f2921506d124be4fb86ed15820f2c50791c7125e4732507c45f25c6302c41988390b6a38ac3f287fd0b0a1b34504c70f0d721752497c92f0332471c23792810b2a1b8c1de924712cb0f7c87640c5941e0314204899f20c2259461789df1412169437688230faa10248f785269413277c61785a50ca24a340888a08a0c3277c3768c1115a6289434685ad022242ba507c0c507ee267c22f8bd9255e283c8c9923720c1464e97191930d1a2ab456684eb0b6a495490a5061a5c6129c376845f185e4894830901b8ca22f22617cbb70ca2307a507c99f018a0fdc5ec86ed15a60f2c5074bd9890e47348e34a0f95a61a34608840908be129c9578c2f25ae13f441188330faa1f949228524818b4ca44ef899f0dda117c99580c5235e2f649918ee913be1bb422f88390f9e4c94507901b081a2822996c5b70ba94c9656e8c03093b13a403e849ca35f4c8c7748ac117ca285c274807d235d03160628965a6421a3494f40c5933e4ca44ef932526562f6460f85a50dda208c41c87d50eba28b456e811123a230ac85f818123b606ec03b8203096a138406285e90c1e08ec94a40c592ca1bb43ff881d106638ac624869b243a47dc5c292950d8616e41eb823f01894cae99489df133e30445128ad30d1a16b4088928ca653267c9929327a38e4abc8e65325933e2f648f9932108be307c9648c38a46f4b8c1e58ac1246e2b32971c5a50b3a302a8bcce8d0c1d2ebe015836122f1267e5d7899f24bd406e4798a0e933f2ebc4cf91b113be1bb422f8c43203610242108ee911e6300a80dc99f236214242ca8baf1886277c0c086ed08be406c9918ee910721d743e78a2d18064b8c56e501b933e11bc28491b10b2a2ebc621928100ea406c990c68d15b94b862db8ec2a03714249708533020a277c0c086ed10721d7451681bf00ee12d428484f50146182430886e10db2406a970c5a914592ebe5b5899f236214242ca818126423ba422f86ed13be4b8499188390ca21d743e78baf155a4b8c50453238b52169c50752e19dd24b82990c42117b3194431f86090bd22f6255ec5e90c11267e4cf8abd24bf497c6234de7840e214255ecabd08420fdc2434abd88be310c55e8485090e02ec25b84cd00522fc46f38c38a19b20cc37b869b0b6e43326f3c2db0dda3ba46f38fbd87962b72774c68b0d1a2ada6f3c8390f9e20cc3f28add12ca300c27485b511ea41cc24e8de70d9a141403d807d1dd23c2a55ecc4318723ef455e8533020a2b7434683cb0dda20cc3f288231d3e117c47a86d506e208ec9829086a63f14f43f087e8957b4904743807508be13e436d86df0dc6142c30784890176136455e8e27044e3a3c1dd863b03020f442c587ed109647dc6244fbd8b3a30e25b9c503107216f47de499f933e2dae3238a4b8ca22f524fbc68d0d122b5a4cfcb7b0dda117c5258bf1071a0e645ad8a9916e6267c274868b079620e43e787ed093a388c03e8b6b1d5227da98ec6511559292e210838d072e292c98286089497108492080750dbe183c525824f1c4d4c16210853324821b842f784052606122407980b9099a4c140d2531b828e15aa98cc5b51e152fc62d3859d17e1277e1e683cb13bd4b865fc8a2525c22b4a97ac3cb048a4bd2610c5b518414c5e98b85a10b3a2fea98bcc310b4e2fca98ac3cb13c14c4e0908574a6234c442ce88e718814c464738c36a61f30d42ce8c3ca61b0364391530b8b7a16d46125309a61230c42d18a26a61316742d48a20a60f1c042ba530580ea00ac1fb84b5038e14ca981c3c1077a0cb416d5301963e1674593499d8732267297fc38d16ee16745b84a49871a0e5c52452fd89ca175297dc6d524094be61e883bea5ef1b841dd52e18b5e4b8297ac823240b3a7c4028371240a181a979c4090a654bc61c58b5ca5c70f3c97152e58a124b92977c38d16ad4bb62d4887aa5d717bc127860a8393072425a52e988124402973c7010dc94b9629683f708494b8641c807d0eba1f3c97052e380fa4b8624f81bf240b1024082853297eb2fd450885a7144d2fd62d785a917f5288e4e4856d184d283651185a70b522832511cbf50b5e288a473c6a111ce3b5c88a4abda40a0b6a55dcb5f0b3a2d8250acabb0b3a2af2509ca130b3a168c50a4a13980e16a450952df91ce3b5c96952dd89f6308a50ec5ad14394b6e1c98992a5b3085c0e94b55871a2d52902c5ef240941c62ee860886d34b5c3758acd1646) (q (ReplayFast.packedGroup 6 0x2c48a7c5cb229d22e61c988b89d5b3ab409090b925694c162318b54a5f302cc16d52e3839a074410c808ca5af0804967c33707d53ab629a8ead0ae9478e0f781cc9d5b478c9288eaca59b19443298a38a57f194457f52ad96564a4e3288afaa4572cd45928b0b08c648aa928c21703a602348709250a3c74a4c8f192ad256b15d429652ad8dbe1b8c28590871d1a071c88a529382424562584c69316112c1e2d3859d160d4a361de83bf00e6491a934c07100e60efa933d2470056065498152618152171a92ccacf1e6e2b22928c0d502ed491e1b08363005549162f68a4700de4452912ce87090a49642b54ead82420744756808ca3c7455429a5115a4c212ca5f8c4b3175f036c27a45bb85760efa062c0c50a1206642cc91b109ae241c29983870af61734296854917d2046c75485b10b762ebc91b8fbd005611cc78291150e120f2c5f891c7953613a4774c6990df63ba288ac6ed222a46be2d38852a22b4bc44d84f05a46e1bb46018add09d2169c7824fbd91d60e2c4334d538d3213a46a94baf871a0e6456bc651133116ee06291b10a1206642cc84d7070e15ec2e68ea90b75241e21087a787ee120a2ddc58d138e0e2c5be458d871a2b5a062c0c5120e2ebc2d886ed0b1a1e9c55985bb262e2fc480d84e91e0a2b3a5f8c6ed15722ec41e58e1f1e0516ee1d191150b751e9e37683a317e22acc3d38c0315ba13a4782c3cb1e052fa61b085ef0dc92ebe72c8e94927b16cc92a8e22920f24f42108ab3120d262601e8f04920f24f4210858d0dda241c4c484ed17d248945d74ef58b6e1be434c870e975f3bd42d388390ffa13a42ea85b71dea169c20f8409126243bc03b8201039e074c03881950a5214ac34c8e1b0d5225046118701175d3bd62108bf297d310843768be90796478a774d2630e1d2fa62da859d105220cc4058e2b0fca3ba24c4c907127a10842c68bf1131230e2554c8390b6e3bd24c4c6ed0b6a3ef441c87fd237610846014907927a10844c4858c8b772fa42dd83cb0ca22aa22ddc5a70dda20cc71590ff0b7616e437685a7106638ac41487250f9a1bc41c686990ca213a482286c30e222aa4483833b205144568d783cb238d406e2318c50954f194455347a7835a2fc480d86f10dda16d498e83cb106620e478588511c561ff41c6839903b642a42ea832101a20f6c10587a70ec1425e2f186a121b644524d7c49b212e175249ec93d135e48de34093209a87350c34286871571350e56e8693180526be49e89af1a8648961e58ace9a8726bc49e858d0dda350c61c8699244a16dc37c870f108a4c5c3ff52258dda4c5c4a2894118461c2c28387910a660414523860d04764a4c5ba4d43818a12cc03789411a8547be7549250956f0e2c4e149af927a1634062859d0b6a2adc1e58fbd135e478e6288463157126be4d787f90fee203c71586990e1e1c5436583d10cd2182415d92f6956f16d42ce86ed105220cc41c880b1c561f943fe89af156e3ba634c870f0e2a1b2c566c6cd07a219a47168ac585764afa55bc59d0dda20e43fe85b52376300a4d7d0631d2924f64d7893c95671a0477449af871a1a043468a98927b163449e8989956e26bc38483cb159a2acc34c84e9239a2b147548399131147362db8d53a4c642a24d7c6ed20361a644d790a9108a1ffc2d38be98ca22ea24d7c6f10dda16dc1cc89af0b4e13a441488330e4a38ac3618711066e0f448f590ee935f2fa475489ae956f2adc1e58d53238f31443288463154d41862728e149aa7418455bc5b50b3a1bb44198e2b21521a641c68651169d261609092d8927b03142c68e950966138406d899b130a01bc31f86090bd224f452349858b6a2adc8d783cb06da0e341cc898502421a646a951af8b6a16743769193906638ac87fc69921512ade55b906187964c7255bc5b50b3a1bb4781458d8b1a2ada704c6511861350e3048a478dbe17bc2f692690a6516366a1858d1c12291c2108d430b1a1a04376906108424c5a523cd430b1a03145238e090d021bb498b9061905220cc4058e2b0fca2fec34c84631c6e0da433382bb07a21b441df81811c6138261e58ad4948f12cc52381c722b1291e30492ad0c21266e26984f48b1b1a044cd8421141e1a04376858c85fb0bf41f5496588c61684832882910660aec4058e2b12ca0eea4cdc99b141f0f2c967499b818a1bb44cd858d871a16344148833101638ac3f28b5708c6283a4cdc4b300de0e341cc8397148e237c4cd81210a661b7c713824f210d350e6218c2f8ca22f3a605c6370c66292e26e8440818b01d406284d722d6172c2bdc0b703fa3a82062c367149615ec8d880c518162a4c5674c0b88be31425aac59d1815292e062857b23621a1c1e586ed08be2d54414870b10161e4434c8a4b0cce121c2ee86d308060fdc299810506e208ec3064c0b90661f94414880b0b6a41cc47a81810da21b343368f0b17ef0aec97c4b558b4e16745258b55262d15ee2bd8bd9952a0e3456a457ba36203141e586870af61bb441987e51c5620a4405845f141e292c243840307ee14cc090838d16f30e2c4e34a0f941e2dba2c6cb6f0b422d5a2bdd1b10b1a2adc7548507018a1a1c8d88e870dda117c2d08a4b090a121c98b8b570172009c3788351028e15ec2b5870117ed2b5e1cc899a8b1b46c42c68ab7a59a30c22c6c0c52362) (ReplayFast.packedGroup 6 0x1c3a19dc8330fe61ffc422881d16ba23a454d88ed09d21a6475787150e1e1b0c0ed86cb067640a42308666960f307c5f38b670b4e2ac255ac6ed1566304c5fd8ad518862df42d583cb15631bec549c699151f1ffc422870e941f031400a877b0b6212a45078a930e120f2c94f838d1aa62a3a549c1990dda2acc8da80c51526169441188510faa08040e68a99820a48d42934a938dda2d4c2d3919323c9283e5078015018a12a45598a930dda1dec2d8919316f52a4e54984a90b564bba549c0c525652a0e2d28f029297135c24148ab820a07323ebc40d1d251dee0cc93270b2d1c6e2878c0a8bcf16c48e445e5821a450a178c2230e361dec79a4033a5822f7a00ac4a9002a2a0c06292ad160e0bc45858b03162a2c9459a84fd08c600ca178c01509524ab417885e50ca22be22f2cb07150617942f3901b1601179e27e840d09ca00cc8b184630fa64ca483c45e58ca22bca178c015095238c2083d25511e90056254801480671034272852109361f343eb4015818a2ac4960801500660f2c0838acf15ba2ae455784fd08c61034907410787962a4c08384fd07961c1c96485b5245a118c3fd92fd1559041e1e5929a80671bb40198d4310721f640838bcb17e61034272852721de24c4082820100ee074a083c6ed106638ac41c87ed15a6041c178840d25a10bc65848bdc820f1bb46018b5d16aa1bec2da835105e21984387403380660e3408386930d0a2a620c5c5dd1155041e5ad8687151d00ce1c680330ca22d1a019c6ed10721ff41c692d1006610345a78463259100ce5a085b508ae175200ac0c5156206b455a801507962f6200ad2c10dda0e8c41c87cf0fb21fb45ab8b7d17f62f444a7894b1c9e30c46218c0706a2103437d8e411c76118c24f8c6f03c6179c2f28033020e062c3a9801496af4b0437688390fb20e345ab8b4916de10348b14ab1a1f22ac45af838d18192ac65588b6507964a8c5614b658dda2d9460f930517cd2d963768b53071a4c145b24ab195621a4c3428ac095632f943438ab0a1f34acc6094b0988c64852544c181081246d48bc4a8395062c245444e31818a2c145868b1308c6486a70bc4fd1c59301e5fd8e4f186238c46214be18052108a5efcbe10b4e16745ef4be197c216846034bf9a36a3a343054bb3974a169c5d94ad389fa385a55acad30d0a1a1c55a4ad397f21a4c56950398bde17b49334fa9883a183a523c5ef049e183a254c8a91f5212a48da86090c1610747469039248e0f945234fa9895246d47d4860a962f1bec38844a9895203140388199032206548a7860b0c121074937824f1cea499c24485cb008a028c87c84f50aee2c5c258526f833201c4254914f0c12107499a860b25f23b2c1ee933d24de4b3498e8b02a4df12a40cc914f00e2182420e93350c164be476583dd267a0f442048181018a48ac91b933f231e4cdc937533f94d619545dc533d8e0218dc3198e87087e3f7299bc4fd231e148489887d107961f9456a8e17159d4be679d825f255f0d841dd526f8dda30e45678c37079644a2915c397071a1944521514f832a06440cc80710bde17b473a914f24cd46d637085ef2605463e2d2859f186140e61de83bf231e0d8497c4e4f986213f46094c6f9862304c2cf8524962f01c40e381c502ee010c7a8824f24cd12a62548199018a2c5c2bd85cd015e02d42378c6f0b3210743718517005648e41e04d519e4e3ae45b6457b815615ea637c4d108de12aa58bd2af239126361f383bc90b7135c2e6485789f644c2254c0c5245615bc254841d18de215c00c8043008a216a42bc41d18de215c03880ab015a02bc81c4857883a4cd4923926707820094870812b20ea05f41278e4f24de0182254c0c5245615bc20e885711a64ab458b85c5266e12a410883e7029a4cf44c644a99aa2074c6e284a902ba3864275898ea31f01c400b928c98df085c1f381c302560064946485b82fa04aa42bd22b083a234c99a885b07ce46d442b485ba456073487080c50ade107499b88570db2182c469841d03a612a47c9918f18de499c0248e8510b531be8c7824f18de49064c18655135931be328865312f1215e062856f266e234c99f926725f2006405180b52482369c28c84f510ae12c463781c507ce0efa99fc0250a322fa299ec0471d2e4cee92383ba85a3006c11c82d10179215e3818be924ce3ef41c68856a67316746065337842e07348708178a66b48e497cd2f924cd4cce2208634a66301c401093029c9f10747468071038e499c258824f1c9d3b060728ec0931b17149568b171aa237846c2815507062632992c59d264948ae915932f8bda1822915d11500de020c99784ab09ea02d4915532fa22a01bc920922ba4ce17bc3044a478086011c15b40c5a48a291c0628509236206642cc84d7120d03160628a47084248aa995c4e909d62bca994c5b516454c9679b85b324a94c8e2f186970cd14c862ce85d524161622989c52d262614ca523c0c5148e14241c391b1033214b429985990af6049426b85cd0a8e15245f493030dc2183412f9311263a2c0c57fc63f15fd4c76328864116654c4631b863104f61aba95ac651166949161ad8ead824a0dda58bc5b70b6a2c5a523c0c51d5a141c2998125148e48ae915920125261944579901b15f1291e7568609248a005c2838533023617bc2f68a471cea))) (q (ReplayFast.packedGroup 6 0x3b1c37482ef0796091438588330f221f941b88105021a38c46038c39139a2b4c795c2172071301e12286e90b4a0f2c41487f50e161e441b8851d0bc238ec37d8b75180e2d543318ac49c6309141e586e90e161e441b88105033238c40e682bb042e0efc4d083d109590bbe2d28ec70dd22cd457585e10df60bbc59284fd101a2b363f48811108e2b32177cb350bc23b1c0cc8c6f20ee16642d8857b0b82117c5808b0b08260bbc9504b019196233c74e80bd07ba16ee2dd82ea8bcf0b9c2d280c51d8e1ba42f38b01166a30e41e585b50ffe20cc42287e515a606041de8b8507a23ae2580c5e11d8e16943748b0107960914385883310521e443f287f5180e0aec7828b7506a21bec9628370980f1ba42d283cb10661fcc2f08b5b8d3219a2580c5a515d62c942da8b011613060456987ed10961182580c5b5077a0f4475c88450fa6301c58145e78b4a3b1c3748199077a0f442f38b35170a091425645e783320f0415d83bd07a2169476386e90bc22c041e587ff1c62477442286cf08be179c3894b0183320f0474b83bd07a24c0c746933116124b8c5808105042e25840e78b1b23823cf2584c19915d60f0411b82bb077a0f7c74e82d108de2c248e440c5818a22863248bd08e3f16d42d28e2b0fca2d6c75c40c585ce0d6c2d2871f1cee3a340c08ad30fd21f54062471f85ce2a241ad933116ea0ddc1ad90c1138639dc0828f2b0e3e308c3e885b709f62282795c9410c9629cc31e8fad186e3b5e28885f325cd3b1e348868315b92b062d285b515a63cac75c4a5b8b6a270a173cc1315822b0c1738b1516ce0f2c60f8a5b1d8e303252dc2450bc21ba40cc8a5b077a0efc37182bb20ee2c262d882ea94b70664499893707a20f7c1ee84ad0b4e2f9c74e80bd08de34542cc8c0509f24354497c8471e4d12b60cc86fb06a20f2c4978f0b057616c48e242e798262a246068b670b6a307c2f08ac315822c2417383d1209e0aec175c69908c23b5c33442e783021bec2da859d06b61ba475c8f0b108a1f9c839846317ce1a647aa82eb05ce296c25642f3871a2c62177c2f30cda0bac17751938dd2464c2f08add18720f2c71e5193a36a0f2c92c9193153546d6411883921aa1fb479b8b74a32743543f448ab830222aa5bdc6e916f52b063488683158120063f0853e8e3f47448a18c2285df0bbc404451f8bc21ba427d871f10021e24880851f06e145e637c85030b7a43ec3894beb8b7a2faa8a7c7e70b0d44fe2399246a247142463750ff8ffe211437d8eb91c760f4491150f996e20e2c4df50db89f2481286ac3510dfe203281cc18103991dee58c8f3703020734082812123a22c4238ad0e1029600941b19302895b16d4628869908be1c543bd86c3108a138440192e909593d5669f8ed70e293cd686a86689e0b16d42ce83bb07820f440c08f0b0d9a38b2774c4e921dd2b162da86eb0ffe2b1442290d49d8f167437487ff106621143f287f3159b16d42f086990e2a2b343874ac58b6a16743ff8833108a1f943f9871515a619a41e88ac493ef1a044fb4e219c42175a71ece3d1e6d3afe34c86f9151d38c6122892e9aa7169450a49b78b6a16dc4db4d43a3f634fe2f086689a17448c9814c6f833241dc2cc857b10b530262d2859d18112c362d2859d1619301e208916297f320a42f08d3e97cb135c2e34bdf80923d525dbc46309352dee94b882296cb15942b384db0b952c060128b0096a704ac0e64b05866635a219dc0a90b99005619d8015151306645844a7592c22b2252dc1c706ed26a605c84ee8fbb1f742ea44a988be3b1a0a9c1530bad041e2ce8106818b2c148a1403389ae121200ac01506b63b1401984a9018a2f2432b8a70818b12a4019801506b63b1406289a914ea195c5e749a996be19445db44a98066031460f8bdd18722a246214033806612a400a865106b63b143298a5a895300cc5e5801506b63b1432a8a72806700541ad8ec5018a00cc254835b0ca229741cd90c1135112a65af86510ca6295a019c015006612a44a68b64895300541ad8ec5018a12a4544865514d52a265a9801492cb06042ea920b15a512a648c8b64806700541ad80c50066350c5448bfb15aa2f44609840d0dd6118c273869912ca12a468586c30f920b9c8ef4a89818a2a2480d8be695130d6c5bd8a890ff12dee2da8b7b17b313ac2ea4b7ba0362ec25adcb5b15a52d961ad8bf9032a4cc481c86090c1610747214b5f8b6a13f42d2835b16261fa44238ad31d7e2d6e0c08b5787a2467a589c7d516252d4e2da85a506b64cc45fc818115a61fa43f387d50ff2458c2ea840908b21384304913f20712a2627e87d30fce14845448ad296272c142914b0986b63a3473b4b078fca161a582c10506ed2c0609592e295333acc8b14a0f8fd21f548b1481b844e18da3bdc81d1036203c715870f0e2a1b2c86d44a9903a206c4078e2b210243641b4433b802a0314254833b141e2cac58584e9162a16ac59a877b0b623ba45754a0f941e031400a819909520cec8fc91b50ef616c454c8709156a43fc42587fd2656175255ad2b516012a665598ab5160a16941008823039a1f5454c4b05956a16944284ab5960a2c4c2d39192941f4ab419dc4a9018a00543bd85b1141e2ad419d870907962b748e38ab886771bb455983a3160e16943ff88451e0a0cec230c6990df6) (q (ReplayFast.packedGroup 6 0x16cc72787d10a3f2a5c1e58ae885e70bcc5b442ef9d5a0b4699880c505ce005417785a50b4e30245f181990b7631bc74683bd26060f0474e86db0dbe0f7c74b82d108de472431f84df09b618c460a42ef8a3e16ec06282e7002a0bbc4088715093e1f4454b8ae907961a6456247d1871a194457e45e78bce267457445e7871a4b6a24fd2a516210bbe28f85bb018a0b9c00a849f05de43042f342efa182005428f85bb05ce0bbc062451f802a0b9c06287d10a3e1c5634392a7150d147e17380150a3e03143e88c210b8a1b9c38a8811125e085c574877b88c221143e987e70ef520465b8838d163d1c5637385710e2a36144088847125f0e3454b8b690796393a423cb1915d204dc4c94811a1f22c7a3e8c51f002a0b9c06290c1093e0bbc2f3c39316be26ca28fc01505ce03140cc8c6f077a13e41e889f71512147c2f383cb157e2b1c916892e8bcf3be41c685b716d1147e37886e716222c642db89610bce3c2a24fcb6316be2dc2177cb71072626fa062c01505ce2b641778b3107961bb4343849f0dc62e040628c35261e16d455840c585ce00545c080c518de3aa41c589c8893f0b9c00a8ad905de2cc41e586ed0d0e03146858c35261e16d43ff88291066211440587e51e0a0aec34c8f3485df0d6c3e842e78a3e0d6c24f82e723e62ca2173c647093e147c1ad8b2b0dc60b9c3418ad5069e17845be894d12a20d8c1b0881105de4c5c015841b0a6604845bc42ef893e147c5be86e3069e1a0c2f082e706b62cac56a83cb048a481442382ee8f1b167c5b7449f8c8e2504173878d0a3e0d3c37186e91d8e2e1456e83cb0df6259c61c859d0b6a3c2c408882307020e2c36887e1139a14fc24f49678f1a2b741e5824512ce3b1c4b582e70a3e0d8c1b086e30dd2066463790770b3217047f68105252a00ac2d38473180525063c6851f06b62cd41ad9200806700cc912478d8c8e1e32408c6e925e91e36408878d1282031428f834f0dc629d42f086830dd209141e59205104616748f748118a3e0d6c457478d9282031428f835b06c60d84370834f0dc646c40cc85990b62170c2e08fed020a2adc22f85b1070e3aa4341878d116600ac2398aaf135e2ae23c6c45f0b620e1c2f086830dd209141e5920506e22044411878d0cce169c3fa86952202102429685471f7a49fc015847325be300255bc45f0bc21a0c5758b0116162c0c4d7c5a7081e13944d74941818a178428f834f0dc61ba4637894115362b2456786ff0b66140c412880d0fbe1fa474d92591e5e262a4a0c6e90a3e0d3c1ad85e1018a1b8c63790c90d060d8c1b0824507964814411859d262e25144a08b750056106c2998121156d43265758b1b0dfe2c942d98503104a20343ef87e91d363cdc4ca8f2f830204847974fed8a66074425391ce8a3f191c28f88a09eab1c043728f298be645da727c503107249943f683d12452161a6a8c5f504f218da685c5bb2245301e0cc83bc96ab106c2994b0980520982566cf290a7d1f4675680c48e3f080442846efa0723cda28fc6470a3d15ee1f38b528a3f147c062857b0fa2141c2ce8ec70dd216d445786ef030229d412283cb104620e43f6871f1c5929d63248aae8ddf3b1c37483bd0782342c1e882bb0dde1c043898f0b108a0f2c4078add15b61a8469f48af8c922c0a3e8c57b0b3a0314763851f0dd229d40c088af0fa230ac5b68ac90bc20d4437d82450796208c86d8e3a915f16d42ce8b1b22f20f441dd82bb115d29d62da859d1d8e1ba41de83c107a20aec6a88845108e1ffc45783cb15ba2a6c56485e10a0638c2457cb3515d6178417547d18b3a15e4763850323251c7e36892fa8af7031428f857b0b7647bc59245bba6620664746930307823a5c53a457b818a3b1c28f9123159e30e46118b25048a0f2c2db8b750df217841a884610dd2211442390db1049147e75682e6893f3aa461542e78c8e031600a80c5187a2b6460c8c470b4a1a1c37582e70dc60d3c1ad8b3117020f2c37d87ff108a127c61a84fd16aa12b67ae8ac4893f2e0462382efa0ee16c423042e7802a031460c86eb188e2b643438c3d0b4a0b9c61a84fd05de2cc41e5882316aa2b143308e3117010bbe2da85a5188e2e0438f87d1228604141bc8b091d190b9e0628015187a30643758c4715b21a1c2d2895b03322a241de83c11d1a4c0c5988b8107a23a5c53a83cb0df64ac461340c585ce3b1c06282ef18862b54595849f07962df437d834f0bc21ba4256918f1c9e38ea256c6e312a225340cc859908be4b0c89f8bfa893f0bbc56a80c516560f2c62185e11d8e0b9c374849f231e393c4118e3116f9127e56a8245079625446218ec70dd206641de83c11d1a4c0c5be83d11d2e0d4437d84ad14ea147c61242ef818a3b1c17386e90b4a0bbc5458add0bc222bc3718a9b093e2b3c27e8e311599127e56e85e11d8e066463790770b3216c42bd85c108be16ec45b88b307a20f7475c80bd108a3a7410c87cb1572073c2098077093d22be2d288af159e13f42da8c0703022b4c3f48a9b1c630d4437d880c980f0ef454d83d106a21bec7f648af916e16940cc83bd07823a349818a9b07a23a5c53a8c6f159222bc27c85b721fd29d60cc83c1046e00a41de83df2206143c2e0859905a23a7424148af94ea2b242f3c105115e4322177c2e7018a179c1a786e30b4a) (ReplayFast.packedGroup 6 0x32c02a48bba376194445d52f98be241626d4c4eb1b5123ce34588f2a4ef066493b52f58cf20aec82652e988be19da8ddc38d0ca2235279bc217024205da4a6c5a72375251e0c38f3691bf0d4c1e283ac918316b4293488da5d2223446f88c1008e010c15a825b128e191c4a648df91be0e344a652e9a5d22532977c7d31d254ba61c888dea5bb416416792f69da30e0c7684d3f810e12ca423c683108d28763418d3e9427287450950458b4e411292ec6ed24b9058e0788162a06b00fc81a4ef7807a3bda814c1db20514b6e22c803100a5408e3b8872d00a200141374da382ae368c2298e79104e00440019022a04b01a481252d18baa431c38952c98dd21ffa962c349068202f2961ce9102514b0612c913ca56b095c1ba47d78b561f5a959c14f25630d7c1bb52ab81ca3c82953c2571ced4a961949110a5471a043458c02a5430c2c184834105c14a7e2da8eb8a40f0204903529b816e02e43575297a2ee0d3294ac25b114d49fe03780750965452603880750b313a768a48e9d19a149be708845519c9499e36d86dd02052d9636e8b64a4cb10843045261810612c28fdd2470056044c0ca851323f5496606a808ca4ab17b4929c41f0c114926308860b0bda108a91ac59f25a148b631586e4a45313f429252258b26166481081f701792ece5d985a50b562eaa911c5ef04a6182a90dd23905c148460f581aaa41f074c905c1cf01e604aa594d30b165230c27eacfd51c9e00aa902c02b032a4a32900c511080d47ee0a18102a3f313945544a0f941e48528fac2bd05e90ebe15d8181075d24f62ce893ca3e7107c2858532a3df1c0490851e580e201cc1e051dfa3be304c2d38be6a3bf16942d58bfa9de713942d28ef2a3bb494c16c4d5580ea35528e7c1fd0779471e2d285daa38b16c485f51c18bda46d620e86088e371b6c38d49af8c6a26bc7364a87832e2a1a8c9c9af266545de19183290cf1452e4a4907ea27f0c8c16c49a9814a26a2891c22905bd43fe115825ea1f70e3c1ca8aea9a7734ec0af8155190943e60f980f9028d436e0fa81aa9847009412f47d198461f446154fc1878a3f02864c04503f203f4926814ea0ab049429986e306ed3fbe05292609fdb1bb48fc485b90b616627f1c4db08853ef629d90249e5f06ac0e64f05878e3c8a77cc47309553ab623f907e9d3b113466b4e4f8a2e065c7278e9b92961662727c5930b2a120c0cb8e749c7b0b4496e8c0c9b4f02f46c2c5c303261652685ca5712c229725f1ce4316be2f8a656cb5f0dc931be5ce85b7172d30ce34982f898430fd45af4c1581fa1b925f1c11906ed2de62a085491cdd229e453860a96e3182c37085ed0bde0de45b7c11900552da62f5867d1e76182a5afc35d06be00aa59acb3502ee05140d54b598aa215143724b35828605da597c33304fd2cb601f914a965316dc6114b27832e1662107c5c50b9a064c10781cc9633389c015811b0a5d2c1e0a281fe9603021c2584ac7823e0dea4dec68b13731bb482a49b7936e26f42de89b88e73010439c4ac583261662151c2a705460a546564ab781ea03dc372449f8de2127a10ac21524912a0e3758a82820f16d408349c589ca2712558c5a124c92a2604081ce950f145c2ca4a7589d613a45d449c5881a381a00ec5eb059e19e433e84d900ea26fc4e286dd003a06648e283bf1cd2369c7e8401d803a0b3c2f5867d0cf213644df89c50dba01d44728475248e369c2b4401d859e17ac33e867909b226fc03a8481003a28fc1df8191017a0d0418381c507d528fe1ee8fe2938b01d41e083bb032206641ee80bd003a12041f288e4937f02041a483068e2b007c38a49b389fa167c2dd49af8e0218ca4cec38913270e2c4c149678ace3fbc2b04941a1c20732497c1990b31238e56d8245166523161228243146921961fa8444908f1784333481180be0ada3e8c46317d91dee7d5837485cf104c17347158256234a2ddcb071065147e37c8acd0e1d12b63e98864893f1be437d8b6c85e71be42de850321f61c3a177c84123ed0b9e2088bb085a313f42818c04818b0e34593401585ce00540628c3d05de0d6c16842ef85ce031400a8c3d05a20b9c0628015187a43045bb839313890b468fa8b26818b005417380c5188e0b449558b2e85a3491400a82e7018a2dfc00a82e7018a311c60b82ef002a0b9c0628c4715120b42177cc3316be0b461c68b2e818b0bcc168835b018a0b9c00a871505de1694168835b018a0b9c00a849e85e70bbc168835b0dc60314173801518de4bfc98042ef85de0bcc754801505a20d6c06282e70bcd0bce00a82d113ee0d6c1a780c505ce0bcc37886e71022127c27e87d109590bce00a82e7018a0b441ad89f705de440c2d886e30332166422f92df0b823f54373849f05e6238c28f913f150613a45ac42f386b61b8c0cc85990dc21b741c68391118a2cb451f913f24f24c42177c01505a227dc1ad86e3018a0b9c63785bb0dce20441798c210bce048410b82ef039a147c0c08e3c8b770b9c00a82d10dc631bc062835b18421bc4408834f0dce127c17984fb0bce0bbc256cae90a3e12b496442ef842e0e343bd42d185ce0b4468580150b7616745b880c50b760b9c00a82d11a160bbc1c693008b770bbc00a82d1018a0b9c2dd87159d52179a2ddc2ef002a0b444fb8d0b018a0b9c373881105e6))))) (q (q (q (ReplayFast.packedGroup 6 0x5c1c3894512a2239c05780750046196c48e844109ca141c2b6852d084a4fa44b584631c25196e0508fbe802f239c00b8023003e0084a0085f11b1d005e9ff896b015e02b43578937128a13f44a885b5015e02ac2e586eb002e240445b8cdb0cb624a266dc07500e6390423183a51bc922de03a807300e236646dc86631b61196e2d2807500de12c493f84e1081237fa00bc9370dd6254405780ab0b9625142da84fd19b6258c27e85b50b4a1bac05780ad0156005c050807300e20efc1e088ef07a20d3c36e86e10df63ae489b8633108a17849c487e712b622942c2939f10fe196c9ef88b699b701cc03886f70bc61a849698db91bd221148838cdb1049343e3748d0e99b70d3c1e0890091cf336c44788e69b1701d40398d8aa2531b743708630911f42840378073111e04b2773c6890d02256c9f4896a91cf3b9c66d88e70096233c37688a510fe0f3446e83d111de02bc05680ab00ea01bc039802100e225442d49129056e0a1447083071e8e165c45f89450df64c62894c8dd07a223bc05680ab00ea01cc0388345116e45cc34686fb1e161b8c2d885b527f93b9e46788ef071621aa701c4551c052176260885c99b7239c153889c830b140c2c3418383060614773495d8c32336a473d40911ce257489485e927d202bc05680ab00e60084038926927f245cca068f2ca25317a49f480af015a02ac00b80a1025a4e7c9c486af0c692576a0488e712ba01bc039912928060964184512981420184157807300e204b49a483c091cf50249f480ad015601cc038940b07a2503c90f90a1282245cc371834f117e23bc4b588cf116e258c8fb86fd0bc61bb41e588e7108a44a4412857d280d50460378073060d487e037812d243e21d24aec95d12c5503ea05940927d202bc05680ab00e6008403885e927f209f48b9940d8dba4c429fcc0ad015601cc03891a722e52576056940927d202bc3598021050a4fe430c895ca81701bc0399269060e04b2a04c95b0c922472a03d1491289469e36e91a6a80b33bc3028cf8a8070284030495d815a02bc35880ad00420a1403a8cb300e632ac65c86150cf62572a00c07500e619f2655ccab0cc632e29ffc07500e2165c05780ab00ea01c47a353fba7f6256a9fec59b12892376037807324d2237409653fb913a193c48e50a180e601c48504f73905a3dcc6ae53f999b6185c65853f78052009c1b253f584ae2b1a8abc42122ae421a9f9c0270a2a4fc62cc936b0b25289e50c85a5144d4fbe10b812121a14fb601581a125194fae2f58027059e0d8c82c8f8b078213640d08480a7d301cc03a8f8aa7cf0b3c8b393e58612036404553e38bde094c84353e184ae0c129d6d3ad1ced4f7e1e793dd8b521ffa9edc63b1cda19da9ecc3831e614f5e2e881dd04194f5619a8678a7a7271c27489b0a79f4f3c58a53d18b6241f29e7c41316154f362c88e64a797090c4ec53c9810e26c2588c38d16214f1e7ba80568f671edc3d953c582222c2a9e1ca270222304a9e0c64717694efe4ca824513914ef650c810d13d94eee0a393b9804a0a129dbc21702fd4ed63478930a767272c0868b32a7631bec1e983c912494ebe2f88678a75b0b3c16b8260a7570d1c18553a98a8e39b29d3cab700554e96284852f22f716648bd8592a3eb0f1c8fa53a385960f029d0c25d22794e7e12c860aa73b037410e539b884214b2952c4df2549472623b91c8a733137c26b902aa39f07dc8e7539783be075c0f18d62a72b00ec01e804118fd3d169b982991e8942a62da90a8959b1be45668712a7270f4c1ac83aa9107140c441539181e603dc2ca51cb863a09ca6a8c7011aa24d0c01548498992472a362c32f05c10da634086c51016199c1b486c710811b1642488290d8a1c429c7c2bb03020e9c1df8b94a7171bac2d687fe9f9b1abc7e686b094f329e49c5538d94f629041228a34848308fc1208b3094f3194c323863f14f14e2e9c58a650c9229ea9c5c65522814e2605e802104f94dce0179372a70f0a9402c5385805e014a9c1c3350d5d32160ac81611909408e1479022a703008c212537f81de04ea9becab7024d4dee89282d8a6f307d41db81a6a6ef15e40d25375a24a3a627a2cf4506794dce14c8050a6e31a343448aaa8f4f13343d3536f80fa262a9b6c35907594dae0fb81a29a6b07ec0a64c6d82ba080469a8c6ca6d3009c21253678052009c1b28f4a9e6307647988138a6cb08bc195827ca6c713541fe8448a6c30ab4030535fa07a10c49aec00d002620fa9adc3f712954d661a28304a6af3e4c15853558d3a16e4387535381e2052a9a8c33305054d3e2ca859909ae0fdc51f928ca69b048c1bd4aa7954e2ae29a5c5a910a14d26370860aa68f2d7c015811506ed4d161ad86e4a68717cc21e8636a6831b7c2ca8599080a252a89bd1370e254cfe37186dd0ac94cd699a8a26a67b11fc2c95337865a0f8299ac65114094cce10b83ea841f0484754820e94131fe44228a0897f31ba45fc51a586224692998cc470d1e300a77fc2d5058e0052072c1eb00e2039477f532983d6068a7abc03b1ead097e12f8eb51d314c9e1559305844e09f2803c383200d3de6070804303fa3de2980c073065602f297fc4c107e610ba11bc2dd05b208dc33b4fb183ce3ec28ebc67323ad129606d84a501154bf62f586789e6f01140218f36a377) (ReplayFast.packedGroup 6 0x27421887c10e62024c00b830f270e33cc1178e250c5618940ad8ce91b0e432493e5449802e51246798093061a039c7b2882b09a6133467d8d0519fa18549b08c6326ca207c14393fd19dd5126187831b19ea341407384d31ec94d8606f936085370a6c677457f81c615fa9ddd349005e11749c487270f6e136426f8cfd1a063d6497f853b1a0233a430980b9005e11749c4872d0ece0c949dd816b19da4f5e066816127ad511e1568db08ba7186411082710ee2487c67680d102b207646258e790ece1e5c777820d04160e742e983cd037e1d7c35f870aa88b002409c5443870233a2a20c5370b9950fe3868d04a87b1aec67a543b8d7233faa1cc6bb1a09505e26e93489f933f2409e540b88b63d6e22183f519f13b6e00b86190c2e33ec7ad8d049b3b079401e838500163c3c7898f19001e09d2005c00900163b6a6adc06b044a3674143828f00c2318a60ac30d064a0c9c6788cf7044a0e143b4c2750e8e356a394cd05014e12fc2658cff1cbe340a160c4f519fd092605480a5014e02841248c6301c25084145d33319fd0926111823b0c5a33ec30980bf015200bc22a829f00aa349c393872919fa1ddc145876919ea0b9416082490cb2501436083f719fe128c241428b81ce33fc14584bb097e33ec3168d048517038c67680e719fe02fc05480a5005e184c035828b19f640cc29b940b06363414312862b182a33a429d9416982b053c07d8c14a81700ec41b87b119d2075c8708cea8517039c67f802f08ba4e2430987271dda0a2c678862d26910a2e1118317051609ba9c2c0e719fe12e425d84bd097e33f467d8d031a0a0ff42ad8a4a8aa7037c63180e319da039c67f80bf014e50e467893850aa60a129c2c0bf01be318c0718ced287233c4053938519f650ec142538581c633b406f8c6302ae0764035803b01ce33fc05f84531b4614ec9c28d030e4e1cac3d894190636502c67b543b805202a42214553897212ec25e8cfd19f6340c2a99362a873076418b8d96a86f05440ab9435828e33a2a19c30f05ca3d129fdc5370a764feaa18c7b7285f38bc7128cfb0c26115421a542d83fa19cc2cc85cea857365c67854298cb20b82a13c011002604ec3a3826ea84b1ef43df8e791db204eca11c00f04dd508602180df0179507e1d181ad034550762e38d02a837076c18987b09eeb115415384311eea0162a0cc06b06323c3aa0bc5cd1a053db6188831719ea3db467954158c261ac2a09c4d30b993d060b58f409e973d2c015540f83aa07640eb8ce919d605b42a580f90291503626f86aea8173f4468254099b7233a2a03c6190861500e14f93fd805e349a9fdc14f19d14aee73492ba9ef3131c7bc8d02a7f31af46825389819a01529a4c6b91a094cce3608cf4a6330f8c67b52d388a649fe631921f9cc634028a3c2a700ad449e30a83f30cc620d47b587c50a763c346748d0121c61154631816d1c95441e01f873f107e1f1c009846aa18701ac8a340d381a60c7c147845310911e9e67c84a30f4d3de626084bb19fa33fc03a8f78a0df33fc309831110ee005c02583371df612ec25f84bd19f6341468180491dd233b40748e6919ee4544674855b1cd921de000800b10ed3ce603684b91df53c567688ce89dd33e543608cfe9c833f4467b81e122d633aa6ffccf707ce33b26f2c29919dd36c635e8cf4829b07e46d8814d0a9634026d8cdb118c636e60b68d009b6307e42298d0119fe152c7e34d999cba0a246774d61802e1ae435d8cff19ea0c9c4154d4b8a9e3402690c61d07de132421b4d118ab6336e3868d02810302040e94ca7824242f2651cca319a2114c7034ca38896113c66f45598a9a150c37245538aa61564119493992720a0a4b5cca302b635824a8c0c91e2924e635582b8926f157c37249218c5a443248fc157027903b60768ef69227088479c41418282040a485c4cb106d0a7614e82a7194d24161e081f5077524065738a95048a2dda47cc4fd20de1612473c3d325a1234e2e593ff017922fe07f81a291731a3c3ff488ba186458a438c4571c1921be4a4842890db141c9734855824a234a00bc8b927d2005c42a8651122921569f4888b117e21b44378855002e1b9c328863f1192239c47c88f12142224c45283cb10721f64438891291f3005c328863f11f208ec43788550dce0f1c15e883310521e6c3f9877f23ea0cdc35d86690da6449c1d883d1030e4ccc43948f9a27a244a473c59f1209232600b8651114521c62f488730c12241420484fd02221492436c88b1192196c42a88a527d22454437889d1206118c451801710e215e4373886d11ce20a43e68873093a242a473cd4b10e5222e00b88c90ca618fc44592c1122523263288016913f096c89e486fa7fe2322436c86f079a21b2437c86f079e227a46ec5a71dd1232600b8651121122e600b8647002e194448748b1857a01d4037807300e201f46908d1108c6061c47c486d879621b244ec42124fd224e00b86511179215600b865b10a9216642c89210b3a247a42cc5a10b4e24e242ac89310aa0e3442c4893873222e2438c87111622a9a32dd0a1002e04b444788d90cb6194c449465b8c8e005a1cac0ad01560f8446e4017802e227446783952821005e00b886b0cb622de850812c913b236446493fa872b005c4358345072a227232dc8cf071623ba00bc8a91252)) (q (ReplayFast.packedGroup 6 0x9ae7ba8cff019a09a40588cf103aa0a5c77d831d19ee07e40fa82e519d233ac02c87270e823f0a0f7cf7519fe03340588cf103aa487c0f681ef18c633a490c8cf6819b0334068855284d3184c134826b18c50afe11482fb05b509ae90f8ced0ba633ec7ba8cff016233c405c80a50886111c85983f507fe14dc67e84af00be01b487e8151028a33a481a8cf703ea07f4675859b1a0616045d442698c26174c67d80b119e2075405c8269088642cc1fa8cfd19f201b401882931ead09a60588cf1063a09ac1348cf705ca1ddc15f45d3816233c42e98ce903f233dc18e8f7519fe07b467680d11e8a318c22984bb1fce18747c38d049fcf0a4c38b4f87817202dca0a4f458ba633a4680816d1f0d174e7ba8cff097602c467881d51e8a33b406885d30a76340c0fe81f719ee33ac875831d070a01a477b815102ae318c7c3c0a500bd174e7ba8cff1e8a33b406884bb1f0e33dc0fa8ceb0ba6056481245d3816233c41888cf51eea33fc7a28ced097603446d18c63016233c472e8cef05120e0c2e94f879eea33fc7a28ced097603440588cf1063a18646ce4f459eea33fc25d80b119e2487c0f581f103de318c6758d0319ee033429d88308eef3b7402c42e583de07e4676815719d1087e89282e0816302c410f8ced243e07b4a098c62843f02c410f820105ca318c156815919d207e41f542e582c202c610f8f870e820b9467a82ad18c602c4a278f4519ee340c39687670eee33b49eb8cff1eeb02e405284f48eef07b4a21877685cb0b943c2c0cf0196154e93f8cec81633e1c3a0821f03aa07e40fa8fe719d243ac67d80b1027634142a990f085cb3e1c3a082e50f0a1cac7a28c6322b63dd467d515ba43e0cdc7f383ea9eeb087c7ba862d1a0a02c4a284f75817202dc142802908850b9619b821f05ca3dd467d82b9225b089c7c4d0f128713dd61728c631e8a1cac01d8f870e82075405b8fe719ee0c4c7c486ab0c26513c68184c71e1e00347ba4f89866e0ae410f42e59f0e1d0410f9459016e487c1558ced19de1aec68282e519e608bc7178cfb00823f9c67b8f8905c60b6c3398cfd00da1304a0d4fe783aa07e40fa81fd19d243ac8ad8d029f0f1c9c7a28fe718c50b9618782e51f0d3f9e10f82ad19ea02e405286c105813d1610f94591fce33d41548cef005e3d148b7805719da11540f68cfb19d218b40588d049fcf087c05c80b7019640b49c3937319f211546778d0119f61aac3168fcf1a0a153c0588ce89e8b014402b80cd08b6115467f8cf91ca633ea3bbc1ed03d633a47778cea857f07bc0fc81f519da3d146744279888e33ea10fc21f28aa318a10fc27903da33b40b0912d04f207b467680c903e633ac0fc8cf728b2029405b80510e4e1cbc3bb878704fa4d9410f822719e633bc8cd82bf1fce33d2896c0b7005e4c14677497782b6318a48fc15919d909e6052806119d2318c48f8ce904f2340248fc15b289a33b40f78cf703d633aca2c8231045e33cc1e183a7042625da13ccc6328b203240ab82791a0a51341138cef005e01443938741123e07540fa855321d604ea13ccc6302ae0324a2c81d51f7a09e48968001000600bc77b8cef062a207c67a512d82ae516413c80c903aa512c02880092259512ea25803b28b2075406482791e363b3c675832103ea33daa2cc287014a0184a295457850e51560528060a8a333a40fc81fb28a1514e1538c62a89f07ec0fe81f119d2247c676544d816e09f2a25c16119da07b4a09c15b19d13ef626484cb098a33ec68193a919f90a0e29d843481630a1c14181ef19da02c40ab8fbd18c50a0e7de828292171c9c3a0901c8507318c0ad8cf7123e33b40f88cda816307d467580691f7a318c05882831216512a7dec2ad28790a0e0fe8d03099607d4675806903aa02e405b8c63019202c47de941319f509e605280b704fa4d94141822719e633bc035831b280a242c13c8c62a80b0e0467b491f98c60a9c67b8381280a341463180c903aa5134677802f1e360144675872703ee1d04681891f0a6e14ec4908cfaa89b50146828c63019233dca278cfb08aa513402c8d030e4e07dc3a08f45908633aa683cc63054a33dc18980c91a0e33bc0178f4505c60b94679822f1c5e389416d8cfb0c2619cc6938cfca80b318c064940519d607dca28ccdb19ed513e100862d22560faaa26c0c903aa029405b84550a76131c39c8313063233d467982a905f60d32a25c22719dd501667b8c631a0e33bc017829f07023c6a683c201103e0faa058c0b9014a02dc0588c6301260c6c190831519e633dc67a822f1a0e07e40fa81fd19da33a48758d0302ae207c677802f053e01443938741050a209c8ae853719f605dc3138fcf19f21834a02845b1355504e03490250e6a14dc01894039f9e33e29e3c049002e02f4193943ca577185422a93c70869242e0f781fd19da242c681427984f201822a9c22f19e6089c67780210036154c3168249257633ea2a9c22f19e6089c67785370052008400d844919f614ec68184df1cd207f42a991d5282603a2224c4dd08914d4618d8d05061e33d41248552a193115404e8093061a011c00b83f32192184c9a88e25050a1aac1438cf3004a33bc187802f19ea015439387b7085e14dc93e8ce90a76154c7348d02a4fb07e40a750c98126432467a881f280633ba864c45507e6) (q (ReplayFast.packedGroup 6 0x94142831919f6163e313862f0dc90c6607e80fb004a0a143128d050c2609f407c8ceb049210ac18c858f18c61ee43a681e31a06135c2688cfd19fe3a5c6d847b9899203ac01280cd19fe13342688cfd1a060fcc2c084550862449c3dc8cf30e9e1f0c6ae875188d60e8ca14474d8c4a163c6318d0509920a1c30980691e9d163e682842b04e250f218cc0fd01f6009414286251a0a09f400c801f012e02f418c8c63288e038467f4319803e006404b80bd017e03f407d8025050a189468284c904fa0a1c30980f919d601a41248f4f003e006404b80bd03c6075c6818ced21ee44446d84249804a0c343a8874d1a0a0a141248ce901f603f43124249803e0c3400c809704921d3468280250ea20a1435280bd04fa0c6467d809901d6163c7b68c6302b61d2e04b915d0e9604ea7b6c2ad051703841454f45812e3ec409f874ba882340a2c7c01f061a006404b82490e9a34140128751050a1a9405e827d050e184c18c8cfb013a024c013874b1cf21f043968f4108a210c41418435000e0fcc1f78d030a6e015467e8cf90b9e318c2c7859121121094993913c9e8333fc87b80e701c233b467a8c6302ae11549c34f3188aa01623a6c3190ea2024c18680250d2a0c5467a874d19fa3a5e67d828504fa207c309828704e233bc9fe8c628e9b0c5467a831b19e60c8467b8695063233ec1248751061a007c0128097050a09f440f828704e233bc6318da1289240fc9338cff06964eec7f843198ea21d3418c8d048e9b00948784319803e0c3400c8097063233f426a80bd0ea2009418a8cf5069609f2359c019003e03847be431988be09243a8830d004a0a14878902a84931d4418680eb0032007c012809704923414190831b062a33dc6798cf523ce3a5c1db83a305f633ac677827d050e0d1c15680bd18c651240178cff08ba4eec9c48cfb0e4e136c26a874d1a06357467e42498ea20c3401282850492137467d84d919fa0fcc26f8d0309a633fc3a8809d01d6009c00c801f0c26114421887b90e9e0c641d192471aba18940808cea86330c34012809705c233cc18c83e119ed09263a8830d0032007c0128097017a1acc1708cf3061e33d435682490f5f207c67746b3803e0c3400c8751004e491c3d786b30c4b189491647af804e0e8c3a8830d01d6025c07e85170202144c674848919d633f435986130c5a33ec7b9941c8ea30c34678831f1a0a1d443578cf1062e33cc18e8cf71e620edc013801f0032491c3a8831f1a0a009404b86710f5e340c7a08513242615740814f41a85a145c2e747af99e20c5c679831f1a0a19cc67e8659063a33dc79883b719d60e8c1888cf5003e1d4400c911319da3c8467f809d013203ac01385d10b0235743ab87c70f5e11ac2df83f30a6e292c67d4f3199e20c4467a8097003e0c343a8831d19ee006405e831719e600941a48e988ea333c418e8cf7061a025c1f0831f1a0a136467e84dd19f60fcc26f8d0300323c8467f831719e60c7467b809d01d60e8c1db8ceb1aba1d447868451280d3c8618f8d05012e134c7b6466f89b219bc88d4769863e14ec30e87689dfb12fc26484c519fe33ec67e807510553bee1438097002e3bec1a58f649dc70794395803d019a506467987270f6e002400887b1063a0c4c6788cf526c2318c7718e249df713749dd8cfa9dc7184c316881919f5014e22e80528eef079401e80cd0002001c001802f027233bc3a5874522561f04309881919f618b468284bf06423c3a2e9cf411a01154e14791ba888f137404b8329002e50820b6ccf1044233ec6c987710eea3b6473c87c1088e05b4681853b281105b66788cfb0442364c3b88e791e32132418f8151007e487c676826919fe0334680816d281e33a478783832889111e264831f0c3a00fc90f8ced086e003400884471a0609a467f80cd0e7a138ea078d00888f05448ae940885cb0ca479042898eea3bb43e087270862001c02b4271855a18d2135d3bb19dd09a60708e5e83df0e148c191ca81633b6469b409783aa02c46788f7519fe033404b81ef18c6487c67682691a0607ec0fe81f719d233dc67590eb063a0e14034826b1dee138c798426b83de318c052855284d307bc63180a50aa63dd467f81ef18c6487c67685d1097a03340588cf1007e07541348ce903f207cc67b8ceb063a01a477142699eea33fc25e81ef18c6487c67680cd0ba633ec0588cf1017209a40fa8cf7063a0e141728613088e42cc29b8cfd00da3bf2134c0b119e207bc6318269062233d472e8cef044233ac7ba8cff243e33b42e884bd0ba633ec0ea80b907063f0c14487490e963b643d782710c26111c859853719fa16042df426999d601a48758f7519fe12f406680b119e207541c18ef683df025c7ba845d19fd025e7ba8cff012e12e467e84bd1a06174c67d93a91a01025e7ba8cff019a07bc676809719ee07e4674815903fa340c2e881f521d602c49ec8cf0812f3dd467f80cd04d209ac631809703de33b40588cf1007e0754052831d013e1d9c1728ce903f6340c2e8820d0aa7054402f42e5816233c47ba8cff019a025c0ea831d070a515c41e40979eea33fc06685d319f602c467880b900da01a404b8cfd19d60ff40f981f519d233dc6ce8537088109ae0f78ced1eea33fc06680b119e209ac0348001001233ac0f981f519d233dc0ab91a12031) (ReplayFast.packedGroup 6 0xccc67a8cf719e633c43c283a7007e0e941028cfb1d16340c2248cfd1aba130c775420581960c64682832919ea0ccc678828d066a33dc1978cf31fd2032c18c8d05066633c401f80f919d60cd467b832f19e60e9c112832919ea1e140a680bb00d2092407580270eda3c643bc874f1e1e0b0c0c784c10cb208121d2c0cb063234141998cf1065e33cc112832919ea1e1419a8cf7017603e467580fd01f60924309862319f60a4474b877304dd0c6606586bb19ea0c9c191832519ee33cc67883190eda0e94309837f1a6d0e9618c876d01961aec67a832519e20c9c67b832319e60e9467d837f105d0e9606580bb1e910c6607c8ceb01961aec67a832719ee0c8c67983a7064a33c4112814d0176092407580270ef21d3c161818f0cb2198c102c579091233f20f0c0311eb5053606580bb014e03e46758019003e078c0eb81e11a0633b467b8e69243e444c1988d0518c633d4678814d19f6034c160414d812e4f1a065c097019633ec1d28d050786358467b40cb874a3414102801f0032025c06580bd017e0f0c67b831919e200fc07c8ceb00d20924075861d09920fc467681d7013e053481e883f0ea6340c00984370b7a3e8c0c743f1817e487c87b83a9a5a6212463143a581961ac404b80f901f603f41e18cf707520fc467e86130c460e9467d43f18ce645ca1d4c0cb0d5d0e96102801f0032025c06580bd017e0f0c67b831919e203e4675824901d613041d28d03029a075c676921f21ee4b4c38b8c62829b05349af43a5807e01a40f1809f0ea60f841d18d5c840b032c00f8319126e33c2065c31919e21df418c8cf101961a8c67984b7007e03e4675806901fa09241028cfb09b6135426e8d030b3633f468281e30b02198c39e873f0cde3b643e38a711ee20fc48498b23071a30e2102c20519fe0c6467880cb0d4633cc11284b7007e03e46758069049203ac62587511a0a137c26c8d0319fa078c2c0845107e6027c787873f107e1d4c78687c70c36187c6ae818d25fe11ac23283a5075214e432f8f6e8ea3089425b80f919d609246c9861d0eea430c3e081e30ea2340c1f984d719f9081606586a319e612dc05483c319ee0c6467880f919d6092400f84cf1f22134467d8d051a0618740f190c281970f0c67b831919e203e407e80cd0e9a33fc26884cd0b361df41028c630196032467a89c187c633b2102cceb019a33fc2668cfd09a2340c2c084cf1a0a487c0e58635243e33b40678cf519e2033467f84cf19f6187450f8a6f040a0abc4e0816d19dd1df61488cf50526366463146a3896e0c6467880f919d6092435181e303ae340c67684df09b6134490f8d0519f633fc631861d25a63f9a351c4b7078633dc18c8cf1007e03e467580690492027c39e8f0f0e7e1d4c76c8f0d0f8e173c68286a309aa133467d8cff0c3a1d440098d9305220f9467a4751815220646318db900bd1a8e07c8ceb00d2092425b831919e200fc04f87530e7e1f1c2e78d051e1e3c341e18cf701d6009467e866f05c20e8c6ae8d0309b633ec30e83f3029a10c2337ccfd1a0a12dc0348249007e1cfc3e38f0f1e1a196483f83f10b02340c26d84d119f633fc30e83f30862139c23343f1896e009c235846907e2122c2128cf88b9f12dc075802509ba137c26c8cfb1a0633f42c08d5d07e61d421e1c31919e200fc07c8ceb00d203ec12480eb004a0f440f083c30e9a336c3a985cf096e137426f84d90e7e33ec6818cfd0f8e16046ae83f3074e1df423545cf99b61d4c1e1874d01f233ac0f083d1063233c403480fd01f6092400f8025012e19bc309862319f624dc74b8cf30d46173c32c86731a0633f42638581220d3a5e0f0824901d6009c11283a721861dac0c784c10eda15e467e8779091219641614937812e0a4414b8cf52842318a2e7c6a30ce219cc37285990aba173a337c6b107851126224866f126d3a2e2ad844899b70f0c3a680f919d6078418c8cf1007e01a407e80fb0492009c04f8e8b1a06336c25d84b919f633f42ad862326c5336e01380fb01fa0f0c07c8ceb03c201a4124831919e200fc3a6809f003e006404b84b7017a3a2c681877107a2009467f8f7b01c233d4631828f19b633ec2608cfd0d62184c3b58cf30ce61a8a745c4c719f6336e3118ff68e9b006400f8097017e033405e84d319fd0f0e00c801f012e34141e180bf019a1d3405e477d8cb21a8c67943c39a0a03e467581e1063233c401f806904920f0c3be873d1e1e3b647868cdb0a6e344467d861d086e004c7b34cdb99b60c64678803f01f233ac034824903c21df439e8ed9004e3fd467d861d06fe45c48cc8291052633bc67a8b3d9cba318a3bec0fb01f2132c26484c51a0633ec67e8e8b26c50f0e68286130efa1c041e18d050e1a340c9cc80970b990f0e07c8ceb07a20c6467880fb049200943518cf306fe0f0a3becd0501f233ac0f083d1063233c401f806901fa03ec12480eb004e009437285f10d4633cc11283a70efa0b0c3318cfd167a027c3a9818f0af239ac66d4b3d81f603e401384cb097e13246818cff19f63a2c723477d80d20924075877d0ef21d4c39b818f099213142bc8cfb1d0e33f2351c3bd05c10f0e0f083d1007e01a415d83a71a6e0f0c59e8f190d463c3a3dcc73d0f5a3e623a6ccff09a2336a38ec4c9050e511c63184530c2a1c7218cc0fd01f6)))) (q (q (ReplayFast.packedGroup 6 0x171a0c7c03d0e7e1cd43e08007050a184c40c414d8016340c072804f19d6014c67d80cb19d200f41248019003e025c67f903109a233b405e81d901c2318c0ab814d0a6e171c2c88cfd00da1ec43938f40829b002c681804f19d6014c67d80cb19d2092407587bb0e7201b42278cfd19f2164472440e58032007c04b80bf019a02f42688cfe8017013c675810101fe014c67d80cb19d2009429d800b19e20534198828504fa18941438d0501ca1e1467a881f055a33bc631802f02b64aea072c04f19d60534012800b19e20cc4142810101fe189481f8cf300d63414309827d019633a40f3805319f614ec01e824901d600643dd873f0e3a1f0467f882d19fa05640728cec829b002c678805319f6006400f809719ee05340c780bf019a1e1467f8cf505ca0c9468286150b35063e67b805319f603ac0658ce9029a3ec43a2800b19e2079c29d803d04923c4ca0c8cf306560f0ca1f400b8c3e063c67a805319f610bc682861d040a032c67481e70a760924075859b00163c4a102c05319f6032c67480eb06460c9c6798cf7070a08147d8442f831e33d40658ce903ce014c67d853b049203ac194874d07863c4c2178385263233b21e1c04f19d6009c012806b00da33cc1e18cfc885f063c67a83290e9a032c67481e700a633ec29d824901d61a8a0c7c0cb19d2079c0298cfb0a7609240758785031e318c90f8ced0b9e341421786a382b21eea217c02500d601b46798cfd085e19cc36245cf8f0a032c67481e700a633ec29d82490c3a0a4407e442f809e33ac0298cfb019633a407583a3076e33dc1c28fb10f52367a0c7c785031d0f0e26c867305c20684244418f819633a412481e71b2d03f681e935d086d013e07e804f1a0a0f0c67880cb19d2077c124801f012e0ca43a6818f2842365c631418f809e34140658ce903be01a40298cfb007a092425b84d909be134c39f8cfd1a0633fc3e083f30a76114421740fd819633a41e18cf1070633d407e83c319e2014c67d80cb19d2006400f8097031e33dc2e784b709763de405e90f718c6208467645cf99ea1e140278d05019633a40ef806900a633ec12480eb012e3c4c29b853b1a060e9e26f85cc831f03f43c2804f1a0a0f0c67880cb19d2077c034805319f600f41248019003e009404b818f0e6e20c435186b30e9e1f0c29b853b19e60e8c68185cf05c202f432c867319fa0fcc23585791fdd063e0298cfb019633a400c801f012e12dc25d80bd19fe038487b8c6322a233b207ec785009e34141e18cf1019633a40ef805319f603ac04b8335065e33dc6798385074e03f4351818f098e15e478f8d02809f50f402780bb00a633ec1e18cf10c3a032c67481df01d6025c191832719e633dc1128c15074e0e143b48537105e340c3b6874f22c2063a027c05319f60f0c678861d019633a402783830b35013e0658ce9078633c41c1805319f613240658ce903be0924034803d0e7e1f0439e8ed9078633c430e80eb1dee20f413a82910026088467a843119de013c59e459b80a633ec0658ce901d6006400f8097017e033405e8cff09a213346818e7b19f90f0e01283c30b361e1467a83250509166e1e1859b019633a4394832b066233cc67b83810d451ca61e193b88b37014c67d802509923414199828487870604065805307861d1c67f81810b360cc439480cb19d2077c0298cfb01d6006400f809709a64aac05e8ced1e8203843938c630e82055c3a54747a66606042cd83310e52032c67481df00d2014c67d8249004a1d1c67f8f2d103e1c741568cef1a0a3bec63147478302014c0658019003e025c07382e507851ca602980cb0e9a0f0a359c0cb19d201a40ef8249007a409a351c0cb19d201a40ef8249007a1ee22cdccf70302014c67d80cb19d2006400f809707860ccc2cd84b7097602f467f90f701ce03846768cf518c619be0ab8d068b37032c029818107860ccc3a68ce903be01a467d803d049203ac04f8e79029a3ec468184df1e890f0e93391290c621b7c081405380a60f0c0a68cf687870f0c2cd8cf10c5a341404b8d608cbf133c67f461f81960e0c674461ba07e33aa2cdc0cb19d20e0c029453999ee43b46794449819633a400c801f012e11221e1c0270786110a224cfe101ce33dc7b2838519e10f0e02980cb19d2009405d8285070633c2029c05309b6340c0658ce9096e079c2678cff019a03ac12484d519fa01b477b81510152017c4bb4053819633a41248027012e110422185370c260f0c67f805318c6487c35980e119da018402f81d9050e09ec0a88fc919e1014e0298cf5004e110428985370886032c67480eb1a02151c68181e7027e39e40ad87850c26032c6748249204633c42c7862d01fe341467584cb2049014e1e18cff0032007c04b805301ce20ac17287288787009c22083c307e3340c2a38d008787033401384430c2611042898537019633a412480eb03ce12f47898069001633ac67880ff0b1d0e961478553000a09b218cc29710ee20f2029c0cb19d203ac0138053064a0c9c1918cf119ee33cc22084430a6e184c68b82058e8e34da029c0cb19d209240758019003e025c05e882b284202fc0718cff18c633b40ab81d902723bdc73c80010e5a014a0a6c0cb288503f63aa87ad201d032e12480eb004e03e407d80fd19d601a4065814d063234141948335065e) (q (ReplayFast.packedGroup 6 0x1f0473c873122ba000c8a341018f0a33d406483e919d90176631878519ea033467f80bf01760ca419283231a0a33c46798617052e1dac3ba87c100ba33ec01e83f307de33f4075ccf901cb128c277405d98c61e1467a83291a0a0c9c67b80c919da017405880cb82d63402058c00b012e34440a4405d99d21e1467a832519e20a5c1948d050c2e0c8c679876b1dda1c9c3b88e79064e33dc0668cff0122056c0f7901d0a6e000c02b845b22ea33e2029c097017e033467f80170f0a33d41728d05105602f467d84cd007a0fcc67e404f835633aa01ec45521c5006607382e48027318c04a809b013a006400b809700260ca47bd4019808e50aa009cced18c633d401e8cf10032318c009866e803333b4631803d19e212dc00c916b19fa130467d862d1f5d006604b801321d633ac7d18018807b025404d809d1b2d006604d84b70b9a465c29b857922ca209a009c333066a33c48a88cf68017014c67d804f19d6002c26384c11a0645ac67e400b809e33ac0658ce9049203ac00c801f012e002c68180130162017468283c309be02f401e8cff21ee3e140708ced19ea318c0ab915e807b02c40058d0300ba34141e180e50026032c674824901d600f467681d90d4500f609a80b100ba34141e1800b1a060394009810119e2014c67d80cb19d200f41248019003e487c95292d318c633d47d9813f0f7e1f0476c8731074a04cc02c413f80a633ec0808cf125a6007c00c805d1a0a002c68192a519ea04d490f8c63234a184c0658ce9049200f400980b101ca0f0c7d992ff1c8233f209ac05d1a0a0404678800b1a06006400f8287026a33b490f92a518c60a3c67a41358162017468283c30016340c072801300a633ec0658ce9049203ac0ec8da3026a1eea02ec00b1a0602c40728013009e33ac0298cfb019633a412480eb0032007c04b813f19ea3e1467f814d050e063c67681d91b46318ca1080df09ae017467e815100da1eea0c7c0b10016340c09f8cf50026032c674810119e20394124805319f618746ce9318829b02c40058d030032013c675813f19ea3e1467f805319f60404678861d01ca004c0658ce9049203f40ec8ced243e0ea209fc05319f60404678861d0016340c05880e50026032c67482490032007c14880fd03b233b490f903118c6034c67f40b180260404678805319f6032c6748249029a02c40c78d050c3a367467b8327065a33d467982910d7a1dac67f87750f8244846908cfd1c9233e2058c0bb00260404678800b1a06014c67d80cb19d203ac04880cd0f0a33fc67a844906520c8c09f8d0519e61d2430e80b0831f004c0808cf1019633a412480eb066a0cbc67b8cf303ca0e147bb414d80260404678800b1a06013c67580cb19d20924075859119fa01b40a6818f1a0a0cd467b81e51ebd063e0a6804f19d6002c681859119fa15e4009810119e2014c67d80cb19d2092430e8d9d1ed633dc331832d19e5053605d80130016340c0658ce901d60244066878519fe33d42248329064604fc6828cf30e861f0c0a64013820233c40058d0300a633ec04b8537002603343c280e519fe33d405d844906520c8c2e38d0519e6187469b8f630299004e0298cfb019633a429b810119e2002c68182490032007c00981d919da487c2e78c631a0a063c8188cff25a60a4c424418f81764752009c0cb19d204046788383019633a429b800b1a060924075818f002634141e185cf123e3bda009c18f020233c40058d03009e33ac0298cfb019633a401e824901d6006430e82051e1e3bdc41e8f0d1e320544148827519ea004c1108f85086233bc67f84531d12318a102c00b1a06013c6758019003e025c0368cfd09ae16447f780bc831f002c681804f19d6025c05d818f00da081467e418f831e33d4053810119e2032c674803d049203ac7878ef71e3205442178d05065e33cc7b88287051e0174631442f80a633ec124861d052209ca0c7c10119e2014c67d80cb19d200f4124832906463414679861d00d63b4c69b413582a2018c63141018016340c080832b19e60ccc682806b04920c9467a8785019633a401e833119ee079439f87c7029a02ec0758097026a33b47d386a2829b013c675805319f615e42c8883519f904d6080832b19e601ac124832519ea1e140658ce9007a0cc467b81e50e7e1f1c1998d050176002c681804f19d6014c67d81350a6e166c7328cfd0af220d209ac101064a33d43c280cb19d20cc467b81e5065633cc03583331a0a029c0058d03009e33ac12480eb0f76054472b8db1032e393467f4101809e33ac08080ff004a187c09a814d0016340c072805319f6032c6748025085e318c6d1845319da063c30984350f821cc413e805319f6114c0658ce9050e09ae0ad8058831f10bc631805319f6006400f802504fe0a1c6d8912b04d6444209ac14d0016340c072804f19d6014c67d80cb19d209240128537031e04d43598d05085e318c0ab8ced0b3633f403687210e3a184c13f46b3819633a40c78135026e002c68180e500a633ec01e824901d60f0c26f809f1cf23d120c7c14d009e33ac08080ff004a063c631842f0c3f34143128284885f4d846d8418f80a633ec0658ce90a6e05340058d0301ca0924012842f031e07640f28dfe8b9f137c8ea459b89ae4f32217c00b1a06013c675809700da33f426b82058b22) (ReplayFast.packedGroup 6 0x15467883110a6e36746888ce8819b017467d83fd099e0254024801900aa33c43c2809721da33cc72390b30c26356c680854f275233a40f38d02812b340425b80951a0612f416040959f7a34140488ce900ba33ec00c803f1f72151c67c809519fe3ba40094095807e318c04d805d19f6006402a8cf10972116467e81ef26c5024602e8cfb0016025c6a5814e80bb002c04b80950136024402e8537029d02c6005809702a204cca1a4095807e318c00c878500aa33c4188828f0c3205b2049c4cd01c901760488045012613042638cfd00ba340a049c01900aa33c4188803f18c60a3c3c2861901f9017602e8cff09a200fc63180971e02024c22780ea8127006402a8cf1062200fc631828f0f0a2124682832f0c3233cc3b587751dda1f043938433000e154a048c01900aa33c401f813e80bb10ac00c805519e20c4401f8c63051e1e1404b80d3012a114c25d8d050e2e184c02e8cf300e60cbc05e804519d20244427803b0f623c3c7ab8fb30e4e3c640028059026e09b2048c1e5012633da02ec05519e200fc6318019051e0c4425d878508a61c5c30980d31a0a10ac04a800b00ba33dc19a8091012633a47f8807119d6078c0eb8d030ba633b2049c1e71fa2340a048c05519e2089403584bb007e318c229801906220a3c3c2803b0016025c3d88f0f1f661c9c78c853700b209b40a881370121017602a8cf1044a01ac25d803f18c6114c00c8311051e1e1401d800b012e01743d88f0f1f661c9c78c853700b209b40a8838501230524674405d897600fc6318453003201546788311051e1e14005809703ca33a402e826d0eea3bb4393855300b2001c0a881490a6e402a02ec05506fe33c202ac0550666341435d801880af1a5c276848b08cd015602a8cff008e006404b8017017a134ca1c40558d82006600c8cf480a7114c9c4403da86e33b200cc03f18c6025c00b803d0c26024c0298cf1008e09cc8958cef00aa33ec30a8d050032078202ac03f18c60a0c32f4053807a005c04b86170c32341467d832917bd00f601e8049008e00fc6318cfb08aa33c402291a319d100f601f8c63054e02446828017007e318c04b8055007a33c431a831f05163da405e8cf300ba0c9c035876b19ee3c64776872700a601640a880b119d234040f283851f7a0c62029c03f18c6116c67c8d011f723ef488c8d02807b02446828017007e318c00580971eca040467d8455019a33fc2668cfd07e600f43e08731103e33bc017829f00ae0a4402940cd819a0a7c3d74101864a005c04b826880ab005c01f8c63012e01546788273064a44ac6778101053e33ec415828319fd0a7e01f8c63005e349c67e84cd03c34eec67f40558122341400b803f18c6025c18f828b1ed202f4679805d0ed63bb4393805519f613240b64055807e318ca05803f18c6078402a428b863e005c01f8c63012e02ec25b810102da33ec134c82b287505b622a8716820300fc0808c628123005c04b8329012202f2049c03f18c60a5c14f8cf1225633ba048c097002e006467f803f18c6136467e84dd19f63d643e087311e1a01b426f8d03096e1174066809119e2024c1538054812700fc631802f0f5d024601f8c630016025c14b911900b233dca1b89c0807f00fc03080df051500fe2248cf501be00fc0668cff1ca20a1c2248cf5055e33bc1568cf1012e005c021803f019a33fc00c8d050c2e36543b887ab0122024c06f921f001605b47b4942119e60c9c67b837f0ede0f6c67583a303a6068a0b6ccfb050e112467a82af19de0ab46788097002e010c01f80cd19fe006468286171b2a1dd43e0800b099a134467e8d03224220b429b8ce902da052201fc44919ea0ab467880df002e487c67680430016025c1349421096e00fc04c8f21063e0c7418b8cff1a0a33dc67984470786137c76d8cfb19fa340c22883f30ba210c43de87f127f616fc2c0861a807f005c04b844919ea09a4a1084b7055a33c4143921f19da010c01f8d050032111c26f8cff19f6340c228861903ba4d7a01fc017012e112467a8269284212dc1568cf1007e0abc6778287243e33b430b8d951e320c3478781dd09c6340a186ccf10c2e1a54036891119fa135431a4269889233d41568cf1050e487c676830d06520c9c1918d0519ee33cc30b81db218612fc265826919fd11263608cff01c21aec4cd8d0484d309a4681442f9a9633ea1e1c4d9065250821d4d03f07d50b9625d844b1f39025667d8cf10622033425b86bd1a0a136426f8cfd1a06114404a861926bd0256005809703ba079c6768ce9243e025463192ff0f821cc402c829182a2051a144c1dd19d90a0ea0b801704e509d686f8d0084e7025c7b28249a25633bc0738cff23563bec9a44221a02e340a102d43319e507be270828f06221e143098f3920de33f20c7ce5319f105ae2f5860e829b33cc88b8cea827f3c54631413589a6032e07384f4812b002c04b853701960522029c0170f0a33d40668cff012e012c02e882b19f6115404a809319d2504c029853b1a063dec02382a719e218641c1828904e5014ea098ce9002e1e1467a80cd19fe025c025805d105633ec22a80950122024c0298d031ef613440238cf1126e1864a1394250861014ea098ce9002e1e1467a80cd19fe025c025805d105633ec22a8095026a014c14180470c3233c209ac4550f7a))) (q (ReplayFast.packedGroup 6 0x39c77e8cff1a0a12ec3168cfa800b003c0028cf100620136143803f18c63b2c14d4031801a33a401f8c6302b60034674803101ca006487b800f000a33c4027804d266500c6007800519e2013c0268cf5003202fc01f8c6300763b3c018802f012a33e2027c019001601ac0348cf319d608bc88b90dd07ce0202002c03f18c60034674815b0efa003c0068ce9003202fc01f8c630076312c0278cf5000a1c9c396872f00aa1d9c3c38ced067a07644a8820d0d1a1ec42d483cf00d234f2002c77d003202fc01f8c6300a2014c000800480ab3bb43a0800d19d2006401f8c63001608648038fc30299014e00c800d19d2076467690f703ce340c05f803f18c64b6c02c8cf925a633ec7dc8d00800b013c67a877d001a33a400c80bf015200fc631803b0f623c3c7678b2d0e4e3c64002853700b209bc216861304f1013e0068ce9003202fc01f8c6301c633b40ec8d96809b0034674801901c633b40ec80e719fe02fc054803f18c600ec3d88ecf0e4e000c01880590f7633e422985371f9e33ea007c00d19d2006405f803f18c633dc0f2800f19ea038c6768157009a33c414b8638809b0034674803f18c600640078cf501c633b40ab8cf7017e207c677802f009a20dc02880091215013601f8c63103e0a6a007c03f18c6003c14c828f00ae33bc1138cf0801f006405f803f18c600ec0068ce919ee079402a8f0f1e321d143d887610e4e02a401e8cf9012233c41c28639107a0e9402e804f0c26013400780531a2e33ec29b8fa4812300346748cf703ca00fc631803b003202fc02a87b10e4e00f467c8091005e025667782270032029c05180a1007e318c00582850c2600ac6aa83f519fa20ec67d4091801a33a467b81e5007e318c01d8019017e0154783403d807e318c018803c80ab33dc0068ce90032028c01f8c63001601ac0368001001233cc67e805519de08a46aa8cf900ae00f4393874102b6407202ec38504d9015e00c80a7007e318c143828f04fa33c201ec019017e00fc631800b012e015c02890f70079015667b803f18c60034674815b007e318c004800d19d2079400c80bf070204e476e9372809f003467481e5003202fc01f8c630076002c04b8cff21ee039c6768cf5108640a4675941f12a1003600c803f18c600340718ced02c200340698019007e318c0278cf104921c0402e404f812e002c0a38019001a038c069803f00aa013c3db8019001a038c67680e719fe034c29b80bf007e318c00584530976447c97f84351a0a33f43098fdb19e60c5c39c81dd0441017604b800b028e013c3db8019001a039c67f80d30a6e029c01f8c630492207c3098cef005e01746b4855719f64e1487a405d803200fc631800d0492184c0738cff01c6034c29b8287206601560bf854f19f5013e00c800d01c633b40738cff01a602fc01f8c630016025c393804f19e209243808d010a9e151467d823308a63cb4a1b828700b1013e393803f18c60a4c00c800d01c633b40738cff01a602fc01f8c631a02153c67d845302c20162006c0d3085e01543938cf5009e33c418880d30a6e340430c854b001a340a02ac03f18c633d40278cf1051e006405f800b012e051c0a88f30809f002c04b814719ea034c0278cfb0aae157c1198f88809f054467a8019017e029c01f8c63009e1c9c9b98cef044e09f41438f30809f1edc0698cf50a6e00fc631804f1a06131c02a8315061e3414a178cf280ab00fc00c80a7001a184c49c400d898e1edc00c80bf007e318c01d8435086e114c00690f705121ec2027c0d30a6e0064053803f001615542ae9017046643dc96982850976184c21a40198032017467d804f19fe02c402e8cfb007e318c02a8cf1012a024467481e519ee025c02490ed19e603343938eed200d034e0058097029d0336066804f19fe017467d803f18c6006402a8cf1051e015ca0140cd80ba33ec6a5805d19f6025467481e707e1025604a8cf300e6013c67f805d19f6012400c8097019a02f419793f8819b006402e8cfb009e33fc058c4dd27f102560278cff012a017467d801900aa33c4188803f18c60a3c3c2803b00d6430c78786130e56015c67c83f51fee4fe202bc03108b24e22027c09500ba33ec024801900aa33c4188803f18c60a3c3c2803b012e133c0278017017a0cbc679806b00ae3c3c861872b0c2640b40c74057809e017467d8049099e025c00b80bd066a034a027c05d19f6133c024803f18c6006402a8cf1051e1e1404b805701a643b4679804f0c26394c67c8031019a1f143958f1900a202c47b840cd80ba33ec267804f0c26110c1f680cd19fa341404b804900ae034c8768cf30cc60254233848b1f7d03960ec8cec809f033467e8d0500ba33ec26780970092015c06990ed19e6198c02a8cf1044a025400c8311007e318c147800b0ed61db43bc87c305860e8c278848b08d215e40c4804e80af033467e806d00ba33ec26780950092006402a8cf1062200fc631828f0f0a025c02b90c301ca14e202bc01900aa33c41888785019a33f4036803f18c600ec04a873f0f8e341402e8cfb099e184c22183ed00ad039604a801900aa33c4188803f18c60a3c3c2803b0016025c41f883d000a0e14767829119d1034e67b84cf012e07940f48ce91a06156c2e640cd80ba33ec85986131a0a033467b805d19f639b404a80190f0a) (q (ReplayFast.packedGroup 6 0x1cae3418d428e531a3c5bd42eb8d020baa24ec5a909391c9e34788088e4316b48ed471b8a2a1c6a38ec6ed1c611c5e37690d48d7b1a448d946b3879a416a351c5a720d51a5e1c6899c8cdf167c569466987ea0ffc2994663977616dc5e2465f9cda45d425846398cee19f426e91bc8c631b9c3768b248c3f141c754911c829b16440a6461b83be4dfa2e9c21307d5173e1fb84a7084902061db80a5014e436c8ee80f30101171e19786732095040665181011c0909d636c86e104e916fe09180e4852320e491a87ed052216122ddc5a7117112a62ea84a90b09166e2768c5c8b0f16dc968455b826e36022aac4091275154e2db853987a63c2a277c5b525a107c60c08598827307c409c44e38dd641b2265c5a3030e16ea264c4fd0fb622ac2c344c78bd2421a0ebc6eb03ad13161e7868d1045130e1ac91388983093c11041018202383225ec345251512e61e18e250775125e08888c0892704442d681ba89231a6434d8c48891f11cc20e84b288d340747a18fe488cf489423e8da688cb0f3c03e85af1c660be2227c19925c5112637486eb1769111e07d8364886b19f433b8433865e1ac2218c5e925cd10be9fb900c885b159c078896684730b5c11c43f18a563a4409543db86a60f141b843c386620a121d2c503091e125c2c28ea31d250cf62da8ec2864f0f4c55243258a1e41f2191c9cd185615b460f431d80aa1b7c84443178dda169408683170dda16940868ff28633104416043178daa41b218ac33503fa073c1f08199232d0c3e2d58f0a861b152c69a42df8a1211dc8bd853280a317ac02a816b12a608a417f80508587012461042c18dd642ba0d4c1a3035207dc2c942af999e124466642a590c235ca14fd00d08810a760128128853700940149075084d0a6608c8f28852f1a6450e4291891a124c781428f80da2172145c2bd017d0a2607b924c850719a46a283aa84f3419c12e860e834b03cc0d24275a01a1112139c5170a2a390a137c5b51c4109b65f98693159d09ae33e830909b235d2134c295053900668c68018849300a416c82df065e45a2117c5f900a9089601282608443419c306420d8d062fe2102cb5f06f107be30686e106f10796288843d0acd07862f9843d0c61075e2d681d683bb16b450141d7821641b20c7c027024d062656a84e9157105b603a84d7221d055e0ab8d3902be320a0abc15502b631c20a6c1f717c904fe09f8d6302b6329209fc16102b2321a09cce810b9904ce6728ce70e1a331a080cca308b2335a07ec0e71cbd03ae642896a81d3141c9cd40e58ada4232069c35f02324272066c3cf0d264a3a063c3cf0d2601f42d79290817f1a0499140b184764b5204ec69525f9026e15e835907a60f1c1d5409982264342048c7010db6422483e81930121025e27d84130b56148204ac94102ed02469cc85cc80ff07f42e6405d859e19f202cc9530836015e01585f905ae015623b867c80a74bb444640518e46029c06d84f705b5013e51385ad0b52304a026c02b1c4e2d5201fd18f2672304a01ec4ab0966036c39140318dd626ca003c4bd018e12442c0818d0eae1d4c3e3873308ca001c03f4019a30a2f4a009c6a90d62136433e400f88e240aa006c38d15f9002e253808c800b0034674800b280a00f4678800d19d2001400c800f103e33bc9a88cf306964d92007c03d19e20034674803f18c6004c6768157000a027400c80bf19ea03a418a830f001e34146798cfb1c4a4324309862b19fa3b7c6d087a6801700f4678800d19d200fc631801319da055c0028019017e002c0188cf5061e0c4c0078cf319ee33ec1178455270e01343938f5319d500c601e8cf1000a00346748019006233cc9a887ae8063013c67b803d19e200c40068ce9007e318c0098ced02ae006405f800b045e01346758f1b005e33bc15482fb04bd013e00c80e719fe00f46788031001a33a401f8c63002633b40ab8005013a026405f83210eee341402887271dc64312026d1170102437201ec013000a002c18e831719ee33cc01e8ceb03a6445a01ec00d19d2001400c80a31e4233fc018803f18c6004c6768157017e3f0c73c872d08ba0162018c03f28a5004e002801901c633d4188831319e233dc02680050032038c67a830f19e60c54682831119e202740068ce9007e318c0078cfb00261c9ca1885370a76173c6814013803243dc01f8c6301c633d40078cfb08a6003467480bf04d5003e002830f19e60c5468283111c5e33c2002c00d19d2006405f803f18c6001404d800f0026013c87b400f80a633d401f8c63051e003c6784013800a00fc029801901d2004c67e8ced006233ec0068ce918c60154678803d0e4e1d047768e6d216614dc3099423104d004e0068ce9007e13142618012807b33b402a8cf1001a33a401f8c6302ae014c00c80e919ea00140188cfb017e014401e800319f2394c8ba86130a6e408c73c882680ab014c67a8005006233ec02a912d19dd01560068ce9007e318c0ab805319ea006405f820500a633d4002803119f638bca1c400f80a633d4002803f18c6003c6f24053800a026c0068ce9003202fc01f8c6301ce33fc027d42b006233ec25e84bf1a0634143168274806300346748019007e12ec26484c719fe43dc009cd050026340a007c2270032029c01f8c63050e09fc00782a519e9003e00c80a7012e) (ReplayFast.packedGroup 6 0xf94475893705260dfc4a04937808e01146b283811ba5235649b80470086373c1498cbe8caf0e4432b88d491830494460905c926f011c02182a1126d25ae0228043042e25aa4d9c75d038126760928532931315e42404535824a14d24bbc6871185180630091308993167c264496b823e05da4a8c25b056125060238045008632bc1c18c7a926f0a3465a43198b5a0c6248fd0370dbe41f2485c2191511234616b83c08cb727bc1c689e48a7b1424714437d8dca0ee49bd43239d4a0dec468865b0dba1b841af837d1f560c8c023863700310df6468856d06fa3a9437187db1d4e2d54485853d0dce19943238651141a4dc45a58bcd177e154e37f85528a7b3a943718b550fb6242c1be8bf50f3e247c29e86e90c9223442b68b5117861bfc49b453d86fa1f6c4688ea50dc62d54485879f17ea15b45c08c3d17fe309c56c8bd71452139403e92f3094214f43e4493786fa154c5e8491f878e0f244f048b9923e196c752835f1172048c1bd802b23e6099a48fc12306f61f6c47ec25d0f8123de37086dd0dc618dc582912891a3048c75288c18dc614ba443c6770cfa0cbc9bd432d865a1b121becea50dc6048c1be853290c3117c711464f89d613a45c3437d9d4e048c1bd837d04ba1f6c4308b9f14a6193c5c648619d4e048c1be87db10c2293c1c88b3690c33a9c091837b06fa1f6c12e88610c9a2cea430c3910c9a29421bec12311823a9c1be8ea506be22e4430891f005623dc46888fd21260e44443491f8246102475286e31d4e2d5420f8b8f12162a8c5c58b9f09ca27ec373893a90c33a9c32388609217048c75488f9a4a24b8a460cea706fa3a941af88b9111a2e744608b890056107c3268b9a91833a9c446812306fa20f245cc35d1d4922ae210915887df0f341f7488397d2484a294cab70a523af243bc5ef044e182a0dac877036a06c46a34877800a06bc68e46c18d721b046f94871830e26e2430c6491719217657e838d1695213e5b5925e8f831f04323918a8f8346248c5864b14c91ece61a85b5187915960528f7e8557089c15587c0889b113443844178d8238621f7c49702221592172ce1108a2386201bc499006e112c1f782e50f66105a424c0691311210e0c3917886d31a641b4483f8dd21bac60c483d9c4e14ca41dc5ab08264ed241bcc3d188e314461a4835866609f2298c7510a610a9628b85150055079e43082a51a1a12646bf4131826207649cb81e71b1920c62f5882f8ee610d2416c05d09b24162410c3c9078a27b240cce250561202605480a50a9217323f8c5f9059a19e23efc2cf060d1f6e12b837a8207145c08147d180e646fa1dac1f5076a22fa3e1c5f70bf21d423bac7751ccd1f0603080a704f91efe02193a68f7b16bc2d58a008397044c0e547bb9c361aec6f747b995362a2c1c5898a8f6f02bc23e85970b3239a436f867e8f5f02dc052834c8f5b07e40a347ab8dca0ddc07b8f4a8f531b7437086328f4f1c8c258479f8f3e2ffc3498ad88f3f1a443478ab88f273b1c56c8687188d1b5623b902a875b1e743f383ad0daa38b23c3c79f0faa450a3c2c0dd00c11df626c84808ef31a0455a477785764eba3bacfe322751dce353902a8183092c015402d818200b23b8c771277a042c0848b148ee326d44b8811113291dbe32388ae83734e2c3fc86eb081a139416085db037224c23b6c5a513d51dae07f93f08ed30604791473d830216c47918f331d711bce712828506664bf22b2c79306e113562b1856507fa135473f46c58dba1b8c10f46658c8e19445c583c9140d198607d927c888b1b8436e86e3224a479c362863286471b8436e856d088a0c8c1188c0a8a7b38ac29cc3d31e4d10ae1e98eb8864715b47368a4b0dc219dc3b4856d088202bc26d80bb1496391c736834f02a210ac19186e70a72199437985030e7a19843b585bd1d2a14f45e691ff0fbd1cf63b4856d02a2194419146658a7219943288bbc8ccb391c73686512036191c5d38e95177d14e629c8651178114e62158c2f0a061bcc2ce85b30a7a1f8c3f0884b0ff6175435c874a8647146c215853906462f7462185030b3a16cc37c853d0fc21fec5ec45399cda110426d905f015e391c1a7842b009214e4281866516521be439e853d17f61f7c74a8c3d0dd247fa332c0491cda391c22080af09b614e428180bb149610ac2ce85b30df21cf429e87e10ff6199474a8bd917611996024866116be4972330c34f08560124330924705c114e682f8c250b3a1db45948e95184e491c5af86e90d062e5c5b6849f16360f1429c46618a0616cc29e87df0fce209471186610cca37a23b6c7d117862fb459490608e7b140c39e476b97a22ef45e78bab0de2140c2de873da63e1cf23b4c7690ada110473684db20be292c723876b178a2f2c82f875517921a643238e1d178e3a5453a476b8ada110473684db20be38242b687691cda110426d905f1496391c3aa8651187213ac34c8e1c8ed315b42208e6d09b6417c33187578ca22ca23aac6e10ced1d4e27584e717dd1d4608b802a8e9b49a47504493879a124a3a5c6f925711d262cf88f88e8f11cc9f947438d022d6a3a0c68723e91cf62d088828e730094727471b8dbe1c6a35ec3cb0d791ace2d686b283c31c040f047378e024d0a39ac4d923ad1cce02393008e631bac77946d78dd61b5a397c50f2449)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23745e8485d96060e2c4d681211d52085c5e181cd17a23c9c0c088450f3a3c8a1c7c3d31c561e6c75c85b1071e4db2261c5b51f750e3e0c0917c83bb2d441e383c5155e2c0c5d68125135a1f6c1c78a64801b07745ea84c317aa0774006476f9682169c5a445ff830e168c2ff4665857a0a5a224d365135d077604b8bd50c8e297a04bc09703ba2e3458183c516a20f4c37d8bd70d122ee4224876f179619943d28f232726060415d84990df62f5c34484490ffe3c2c42285b10e2242ec2ca869517ba1b7c33c476f878a2f8a246c8b31685077604b848d03ba130e1c6876e891b22ec0eec85d012f11240ee84c3091a2f5c5a88b8d17721a2437d83d30cca1e9404b4665909a1c2c38891f7217616ac34a8bdb17ba1b545d8409787a61bec791939303020aec04b84998b4a2f4204bc6891e1620cc41c85b11c561f6485f859521762f0c36f8bdd012e01545d8448d8986077433288cb27821bc43238bd507a600642248a07091a16b4422871121761a5435a884f10661e6c3bb9392891b1e745da8b4b140e3c8c9c9938b03020aec246831d0931199626188cb0de21f045ea83930c8e12b49b883d3155626ac10b811f158e074c0e6823b00ee060479187a10f4a1dfc42682f90d761c42261c4c30cca2e341e48a0a8ccb1994261c4c3171a0f1c55784ad0f81130e3e088cb078e12b43238aaa895b4fd412b83450572481c02f41dd895a130c5a88b8d14160f4c1e481dc898712b44658bd52782191c1e98bc709862b045e645ff90661e6c79144ad8f82232c5ea83d317ca2ee45e585ff09fa167c1e38aaf17be1f6c256884497cb1bec1e9844927822fbc1c98647178e2f942cf868d1e1616d45e64bef878e0e4c3238be593564fd45554be38df61a241e9859f1e1616d45e84bdfa53e2f42261d26b178d07762248bb917ae2d445c68bcb1416077434484c297ab22ec5a545ff88922ee45eb8b5117960d6437d84fd0bfd2a7635286a7017917fe2cf85fe91ab2a7446a8aec97770e345dd4bd3a57a2a025e7c34b068602f25d6c123064622e24ccc99907260e444bc499993320e6c5214bab871e2d4252fc39114be0e4c4d5812306452ea62838b86940b168c2d78ba893ff16844ff4347868e16bc2d48baa868f28142d389fe867f0cfc1a380bc89331a243408bd4891b1a2c3448bac83cf195c33f404783ce056c0239145091a126463440b38166074254ec3c507962a725e4c46d01952f169b384249783117c8154bbb95f6169c57948cb91962e325d3c1f523c52e3e14e83788a530f341e78a808037006c294483d803620f23e8c01b0fa10a9600d82a48a63006c29847c380361f0a441c01b110522e600d88b89717006c75e47ab80361eaa060c01b01811d4600d87508f6f006c3db4639803618e2233c01b08cd088600d8220840b006c1024273803609ca13cc01b04f105b600d816c8537006c14d428980360a225c4c01b1e512e1e00d8f548533006c14c4b7b803632b25b8c01b1e012dbe00d8f4a809b006c0264b6b80364fb25afc01b20cd234e00d88d296b7006c9094b3d8036354259dc01b26752cb600d92c49647006c9a74b1980364d1a589c01b1fa92c1600d920495a7006c8fd421580360852397c01b0e5d2a8e00d8b709513006c6aa4a7580362f8a51fc01b147d29c600d8b1894df006c5af4a5180363eaa513c01b248d287e00d928c943b006c83a4a0d80363e02500c01b21d927ee00d903093d7006c7d649df803639a24e0c01b1cb525ae00d8e4292af006c72240bd803602f2015c01b0055246600d8e268daf2ec4173891917a1180e27d8b128c0316b42d589fe834f069c2cb45ff8c0217fc30186d69267177481b491989d2381a486c399071a2662475c0871a7e074422f89de83bb167c0ee48d5878e0f1454044a9906620e491a87e50ffa102425448cb8c8e2e2a45dc64716a122ce1c68af491371a5471b48958d2a42d202bc41b00ad224616792f700b9016600d8058911349dc49743b791120edc844488d89be3d1a444c47700aa19ec2f88fd090f741f48e486df08ee01549bc859685cf2ee41738bd690cf006c152933d0055015e00d84252112068402b477b8dca195e00d8f8c8c8b15b485144c188be204a18cc01b0ef50abe3e3846a816b006c26040b3a422074a029c41b0a59012600d8b6e808f0abc632401b91aa006c05a804910ce011c48c888d019636a2023c3e911a901161f48176808713ec271401b8092006c0218f3712661694446404380360124029401b8092235432b889b068a22cc0238043056a006c12d88cb0796496c346823b10463a7c022810506e20d4447540458092195c44d804700860ad400d825b24b601140bb82170166246200dc04911aa195c44d8345008e010c15a801b12ae099448c88d50cae226c1a288b312d621ec1e786e90d1a011402180b302ee04140918319126502ce46a865711360d14459887b079e1a34100888d00a6489a051c25d114d012645d80490cae011c0218889056a096c48640499176195c02480471382028c1ba91a70c8a2252051c8d51176270405980a3112209741a648918cae193444849c1808e010c15a825b0ca22436323890c92830974185493787c20faa46ac8d50cae19440238043056e222246ac043008e195c15b889a8caf223432b8919016a028c27a84eb11aa) (ReplayFast.packedGroup 6 0x303e6048c0e999729bc665450d8dc614342858318995b09643ddc34505711b0636087ba97a732b45e948eb881223aa673d2a700292c4694d940d263503160628b10812b085c04a40c58b4a0312666c6c307a24b3a45cc2551171064e052819299972c64012831886030c048694cbf8a0616f42654c87888a27da638d19d03f205f2634c105213d17fe1e485fe97df05fc078817c97a7134c3574bbb81de3dca597c19f145e165c37191ce945f067c2cc493992720ada4e8c6df165e2d7a4e7c9d1079a0f2c4e749d193a20f3c51743b5876a07d485e837693ab2cdc12689d4971f07f42b54b4d8dc60d7c4b34b3794de0dd24fac04906f127c60fe81f90ac52756537804906ed23764fa8b610b5227c246ac5a90b4e2752460c413127522ee1ba8377044a04a216dc0b705b61b4245cc35d171d1dbe109817c8da30f7c82746078da2181a1a3c63f0ca20d1c3b78019169a0e4494a8a609157065458283e70399217621088aa8287050c3ba476f868e32fc328838d068e123631f8b4c868f12341a386512742180a246c651068e33bc96086012599035e06b8306868f1234328860310ba1944246860315da0d1c5dd8347091a19443018aed0edd0d1e24686510c0621741a346f5824a47cc460852f0a1a25aa1a3c65111761b9c1a3801511aa20a439288331c5622e4246860315da1bd245cc347091a19443018aed11762d0456f86e7151a0f2c41c87fd0f9e2d3c00a8b49166e23744a682bd137208042d8818122fa073c5a3807708c61a8a1a3c651091a180c1a3885d949e22e44cc43478ca212343018aed068e1b9c29488bb10521c944198e2b10ba1bd637a86e7071a2ad49498af30d3242ec1e88ce690bb1234328860315da22ec3738b4f151a27bc42e8b41079e20e43ae87cf169201f41e784e90d4624ec22f846308122d1c84f85090b3204145dac181037d2bb62f4926494bb096c5634a4f802e31c48498ec51487107c1ae8a0291f33aa409088f8946f380c66549738ada141c02988cb8ea203920cdc8cb071a0e4c4b94141833605024bcca6f12eb280c1bb48cb946e0e644ba48bf8a0e164c2cc8bb50b8622fa32dc25b1171194e3788710891b33bc24692c1274248ac96646018ca60e34521448d891a1804328865314ae227c677448d8c02194424646018ca2180467786531196196c12d8a4314c628c400a8a5d110a293a465c6510ca61804677865b04b6274c3738a311486095411d85e9002e29741c98979163246d46348a55011e13b4666807d09d20d6c75a8d31119615ba556d29b07c10016097800491771a043468aac8c03180432888d5002a14a2300c65b19de17a43288bd30c0222ec55a8adf002a4a4c4428aec91771b9c1c68b4f0d321a1c3048409002a22ec67a8b368c0308ec5e986e7002e18242048bef156a2b7c4f292cd0d321a1c37885ad2716093c9d88601246a211457691b515f242ec1e88b6a97df0e345a789ef0d0216b4373870b0f220e344f78111232a2fba4edc5ad17dd196e89e8cee8a5314a44ed83cb13c9180620486010dce208c32d87d5092e2bcc64384e9252527d62d689f499eb0f1c15e91310da23252679c0ff0b3133c61e7927a888b095c9538375088a4d62408c0a704f62042677c6510c0533b600b88f719d710f45374acb883e29c250acd53142a167c5654c0b956e04a24f3c5e91b4a0fd4605476d8eda279c2d48b0e997f18fc95f4c7184b632fa35ac5a90d6922ae4558611023631c2674c50d19ad21062d388410e95339e27488dd25ae1b0a66dc0872441335e975802a999b19443298a3114c60af45274cbf802e18340f78caf8bda17bc5014cad814e404a652c6512281328e3288bb29337439c4cd4c6598e23192643ca8115e624ec4f24c71a4aa005c30486df0db22e2a597c11b0a6524fe6998db70362371213fc27f165e24fa636c08b060d31a651889d3018e2952632c01716be182a617c6e1185d318e21090b92735312e00b8a1d8c22107450e4c2fa1fe182a610c01724aa108445586090bde1d4260ac56d01d11dd62f6877497f31a14231929c97df0f3408884e297cb0f3c0dd4be3a24a0c125efc5070ad5064e108819312a92f362878d84978f08dc33d4bbf8a1245ea19dc0a506752ef610c81cc976b14243724ba5a5de2112555c9190a5e14b420d875094bf17340fb859894133f5c2554a078092074a502c5091f411db62d6876c88cb1a4c2324a03823a00aa0ebc4fb03ad27fe1a583ea9087168c42149ab823600aa35ac5b70dce1ad2487c68b11b91ad650487ff0d7e1ad48e6485d93de16bc5a046038c8e180a14cceb506b60dd412692a70512232c5c382990be2047408a885c91970a2497348bb969216945a148b38a222e1a42ec35b06ea3a3475a87bd81e604a2331ca0513fe280a300c6010f7a2e92301c00d0dce243c5a587c100320e341c98afd13560d6c95a8eb5175a43049b88aab020a04545da8a070b5a0f3c41184e30c0613e45c38bbe895b10241d6c4e912750c8e1e483d3253e16d40c383ad1089077633185b50b7a2ef204bc087039d003604b800d17ae2d445c686e90d12077450583c90bfe2f2c1c788330b522f420eec00d16a22e341e9809703ba1f0400c885d17ae1a24374891d024a12b4191905506ee0dec4d6835f06ba01341618bb125c6469c87c82ab18da)) (q (ReplayFast.packedGroup 6 0x35c2134cd671ba904ce09988a71ae504ce09982690ade138c50b825b04ae0d1c41f8c4715ba28b46158c1f17ba480c3ea84c489c734d46c2416f82de35d2134c2690266250473b837b057204141a28347145a30ac60f8ba3246e138a4a0c13304d2096c4274269826609a41a38a4e84eb31c41f542698266250413a83751cee1b841ae812d04d2213c14fc2c30c1909d64a0856f02660afc1098d6906e604546b982550be6298c742829f04ea21943044a6394c636365a7839117b90a7e2f48e85053e18bc314860907ea39d48c94d738266213a6b4d2b302f525062b781331ad2213c1ba86dd0dc635cc4a04d6982660974427426991ee0a04134834714fd34a65848426997f0f2465f4133868e04ca65ec42309da321e1fa8e84955b029c5564c719a863dd476684f4955b02dc10e48b987d61ea62b78c708e4710746dd45f389da44cc68e42bf98e235a41f54133857e0dec7ef82bf114e0afc1ba835d06f604cc73b816f126e01844478b1902e617cc15983eb06620f845568f750d8117ce1a182ad00320e863d491a708761aba099c2bf1cee00341bd837506ba04cc109821b02e21f0415c82b5111e0d0c7b28b19050a10ec2f9912882670afc73b800d02a20dd41b387c1050e0ae444783a106860d2c1a287970e461cb42b7919d02fa31c405c8f7503f61abc74282c31a5204ca15fc2bf0ae633d464380a304b622e491b8063224649040758c851a7604a401385731d0234cc6ce8441054e3a1465e8aaf057a2e32643c2bf0ae6321c02f8e5d01c2439c3604c87857e1e6467a857301d6321469d8129004e109c3e0801904ae321c41f8573009e364c6c647999aa226b215fc2bf04b615bc3cc8d358f0a018472e80a901c20fac9c186c08f3315bc15f82551a6a096c051879904020fa46ce8d99054536760278a6b13b2299451a8a770dd60f3c9134d998ade09f4199827d017648c436047998f32096c0518d68857f1f0412b9237107e15bc02782bf0402084c6c68d991cfa0aac75a8377025a1b8c5378019234e39b47cb82c3087617342c98b291c32115c7054d998436084c2b780170032332c6cb82b704f602f421d8e9d1d0a0fdc1fc8f950b262ca49374d9786860aa405e843b0c6a17ce09a8e84857f00643e0856f04ae0afc78e8e5d07d6005c66580270556016c12685f324fa05e41b98d971b3a366405d833509ea1b026cec42907ee0fd4258899b0c69366636d8d991f2e18a43604d998be618d491784069b2f0a7c31b42bf8ade0afc3cccc7107d50afe3e0834301120afc0a883670ade005c665817d18e2413c8ce800d1eea07ec94d8e8507ea1e640994d95899e032a6c9ce811a6611040804d8d9786282c5578cf117a1361673b837b1cfa35d60308937814e029406f8936928339dc1028941060a022c053821e9ae70fa41ba835d1cee46746b480a5040a022c950429fa01a39d414f4d698f5e4672685ca0b03ba24fa655c2a7195532ce6598a8899570a546554cb387ee09542134799854e34a43cc83a0955b0cd45564a599a162962655ccab196534a6016845d08b634a2635c0c318d5358e3248d61984e16f461a4d5d8a56356e20d8d169aab13b48998d538a1a14b4297841b023a29bc18c45f58dc217cc2fa4d518c9227226a5c64114f935162d6859f14410e9e94d83a69a8702ec7884d3d83fa01fc05d83e09a6f0ca435644e389f616b41e484e28cb7196c9a64d35a46e08149514a4f97ba213c32a8a4f19ee29fa527c655149e29fa699ce812461349e12e8a959fbe0dea41ec89d084247cc88a883d27c61c8c05480db09123a52548c5091a220fdc2cc49d794ce16bc4eb40cd88120332512ca910b4a2a5250bca170b4a16b45124c2d87a647da607c70b0f4a3c12475c19926810de621093e3107909e68a19163020a23aa102c8d904ba081408a8279083a2cda102c25d06f208143708fa8840b097446c82049813097460445058ada3ffa178c50505e130261ba86e106be0d74307841d00550c6e6078c090b3e30b2178d049108e410c18d82f090b30e1c42c4d21824247943a8836105960f0448281a49a3b47044b58a1c9a2f29bc1bb4d118a123a6c8be4b6396c60dda686c41d1df1341e15d93929a0b17a44364d03a0aa215420f8a74917322e41ad8eb50f7a4c0a680d157210e046c5af4cff9d964d948274cfda08e04941334cafa58209646574aa391b22a8a657c305061638949ab4bada10e2274657915682830d8c0a047758bd21dd214dc02105351bd642a86f48cb7196c5d64739804e1ce241fc6e7107d0cb61d9832c96ab142c5aa418380d2060a135c26b0cf12c8e8a48b22874b16841d2428f80820a3a066c5af019909be2ce826e8e630f449c7425f8452097a234c40d0e61119e287846683c703bc234400783c6001a02cc38700b12dae9348b6a8e5316ac394449d8d26127213cc8d904f12cee9348b3a94eb29d459b4cfb887a33e62bb896699ef096c7ef909299eb4d4c958814a8d8b4a9c3624c11810a4eaa5bbc4070db618da362c3450d89231e38086e116ee29ba362c257060a479c95a825705623e4c02f88c7014e1b122fac5f512e92dde21e863a942f30442d48a168e571a643954299a1420a625b1c6e316aa29ba568cb630b4a2dda55fcad10b4a2afa677ca0314a20dea55dc35b1fad1e3655d85a50f19) (q (ReplayFast.packedGroup 6 0xfaa0fcc37506ba01bc4bc865b0d8a0d0479683a083eb106c454897883d7077429640e789da45d44cd80e683bb00b409ac65b0ae904ce12e802d0cb61b143e040e7883622a48948974806f1d4c2758bea805b04cc073802d006e0dd473b837b111e1b8c36e86e106ba1efc09a81dd110e0fdc0b5801883bb00b4073803706f60dd437081330dba302c0b98e771cfa24dc447835d0f7e077473683f708ea11ec23f816b09e200340f583eb00fe016a0f5c2ad234d077609a803706ea1b8409986dd1cee1b8c443413581ce00dc1bd802d06ea1b8409986dd181605cc73b8e7d126e223c1ae87bf06be1b8c1a293e1249e0fac88b91812112081409a81d71a7a003425583f5051905be6c08e0d0c92194429d8c26806f00b407381331cba0aac12d8257006e017c39d80a7014a0fac0b78e6d003217c44d791a707c2171c1bb87bd078105be073825b003200b401b805f01ce397439d833b0ae60fac07080a5014e04cc12b825b049a3c742f8902b0cfa0f8486e8eb50b2e04a4808805b0c06342a02dc2e50c9219446b04037805a039c12b8f1d049a096c1558e5d026615bc01b81eb09da10a402d8075199611fc0ee85c5082d016e00c805b111e05bc66541eb80b604d425881d780ea11d4665403784b600dc00c413589ea02bc2699169199500de72e856f00b6054412b824d04b60aac30985f1111e332c09a84ed085205bc73689af153a174c0fa81f90c9200da0b7c5f116ee10ec0b785d30c7105be51f816e826b17c423a91690ee619f454e82d907be174a016c02d01ce04d415c416384b6006209ac0e704b6006401680e70572058c073813319ee093412b81eb026a180c9b889ad14162f0c5dc8aaf079e075a0f5c5f1084e0fdc33e80270ee60b640948eb4826b04d407381630ae600b415b81010c5a1b0209ac0e704ae058c2b981330be233dc0168cf51a6613b41f580eb18e20d2475a8c0b02521b6c01380f3084e422401e84a50b8a112a016c163152a039c12d801902c6039c1548089049a096c1a18345069633d4099838307c615cc1b3821d026a3a040f5919f001a3a14220802707ea04a41498d3b00590e0e073813302c60d0c1a2834b19ea096c2b980eb0c5204d41c146298c0626b21c1c57301d60aa42f88089049a096c1b38e851cda0e0c2148293005a0d6c2718676889726dc49f402d8f2e44fc016845719bd0e0e2f8825b205619f425786291576442a09acf75026a2dc4815425f870632c430a8cb882c7039c0b182b901ce058c447837514de0d741af86e11cee04cc1a28343227e112c18882b5050a00342b7825f020239b4316867e889705ac5448f8a86232a2433e416381ce04cc0b182b71172223c10d82131996009c18889391c4a0ccc4784311953a09ec815847b0179058e073825b055215bc188821307c635a40b18269111e332c5ea834b1b2e0062188c56f01ce0d0c12b825b026605f45f783e5111e467487086571eea467c00691091d0a0b56736867c83cf13c42698b71015e079a15fc4f1135220ac2698634852b443433f425f89da04d48b4416f9d3219f2073c0e700c6039c099825f06f639dc0b7425f8f0a3974155806107d6028405380a901c20cec2b783d10f823fac05182551632009c1fb83f5057e219c7ee825f020a0a3452c81dd052a3782146c75705c900de16a828d0f5200dc18887ab089636bc7e58d7a8f5736ac7e58d768f5337bc6c08db306223f2a146c7a9051a00de6928deb006e37b23d4c28d1bdd0b566ed8dd70896377215fc8f100e645fc32b8d1d2295039e073813320ae1f02073c0e7057e0b5475a812901e61cb61f3919e85ab0afc073835b214204cc10d82131d6a04540b886570f82095412e8feb0f56038c659885720fe0b5405e86a50e050afe15f80e70ae633fc75a8cf5020a04a407580f3233e0f4439644e389c6443215fc7a904ba0afa0d8c9d314ae28c452a86eb08c9001e153845910de327c63f8c6719aa324466c8cd301de06c4003486f88a2324c6418ce11776337222cc45508ba34ac6de8ffb1b590a9e153829508b11ea60738133275a1ea48274013802619e2396c3e5054225f44bd896112fd0afe2b782be81cf039c2b781330e5a1f0405182550bd6038c45188579fd617ac7c592fd1cda21bc26c84770946399474281dd082f105c6f840e381c64a5a396c0e70ade04cc1098d69022a1f0405182551fd632cc7c5907f0c8f0cbc16c434992de191c4b840e7826615bc1a48cf501d61f0405182550bd63fac07383eb076a3a647c592fd1cda42ac43784d900aa128c03f872c81cf04cc7f584090bd6442c8bb8f8b069a39b443780e700aa3a14509898712da269c4d2868d079e215a1a4c8b90ade2fbc099910b06924fa42f58d1d12050d260bf8bef057e442c1288341069221cc4788569002617dc73a487391e20dcc43986a50c4613d4742800c920725247c548f18cf219ec03a8656916328dc00648a3955a0b62439c5f111c22704201867c8f2f381c22e8cd08e5b26dc742893f12d9138e525862920191166658845119690e0e30b895c805b00b41c190f31b010a4e1498cb684c339bc3728b8b0bda09821cec915120623c4451887311622422149cdd708b23772016c2931ec20e743cb872d005a347c22c8d2285430a84146829319810a8665b82a11ba109a6134838306fe) (ReplayFast.packedGroup 6 0xd22181ce7706ea0d742ad8b1900e601bc181812c8ab70dd429a802c8a77398477085668a1b059c2b044e3805a1c040a58577026a17a4605414b89da00b432d84e30a1a0dec75a9093049a003429d814b040914ee7408d4307d5052e1bd888f06ee29bc21e835f049a1f6c75a814b1c7209ec0f08a3715123f720a5c37706be1b8436e8eb50a0e196c4639153151222fc0a583eb110e2ab4357414b94de0d7c3d6814a8a1b138c28683730571143608e888f0cb600b41ba8ba9049a0812271c4e309630dec47e837706be0dec45b84b106ee00b428388f7058614ca271c4e306b614ec286812c8a77138c1b9835d0dba047432d802d140614d429d83f504421f0229dc11d0a0e259c295822114f114d621e88f689c70dd447e84e28a1b01cc0508c6c89c70dd408e802d116e2ea4258ca7924aa25aa252cee11cc2158a23cc701171218ea22dcee12562051a225cc87084d10ee21d84418aee052221dc507133900ce0198027090d0e8605d80a906990e761e7807d18650d267428fb702910cd6532863f14c10c664c1863f13010b962f882d485b709542f482d4826b13b4214813485ab47bc459802a851b17c4436416f89d6139c533414b8dba231c21e919717bd04d60a4816e80b7180c532402d826a016c0a5802d06f60ddc72e835f051a0fac0e9927d02f23e4a146c2170e75016e0a5802d023e04640928e7d00c6392c7c9805f06960fac0e7802d0296017c05089d50052029c05281ef04ae437412d833b026a0f84146819919ce016c32b82d483df39dc1f0414b829604d609a856e829700b40f7814b05b610744548a7485b700b40ee8cf505b60b9469d42db83de00b40a581f5084e0fdc1fa83f903ba18a416d8e8485cb07bc016814b03ea077467a842707ee0fd41fc80eb03861664172872d00190b962e2865106910b6e7ba8fc724de164c4db41f590aa04946ad414b805a07bc0fa86f505ca077465e8e9104b6052c4cc82da85cb07bc01681f50dea3a440ee9057029632f41a382db89da0b6a0fac42927023ed409289190a5d07be0fa802d03ba378c67a88b714ea07bc01391c104b617cc0a4899905b70b6c4d641ef8c1a07bc2f785ed00910b6e5e18b5101ce156a0fac02d03ea052416d8eb700190b6e016853503ea0524146c6030c520a345e18bd116a22ee427d85b7026e1ae428f41f5805a3dd40fa8217233907d6016853503ea3a74270828d8c0618a45e18bd116a22ee427d85a50b6e1f720fac4ed1cda133c25981e7810613d20eec11f276d05be30184ed0dad05263cb845708b6337a073cbb109d22f42070c35b26060b6c0d24037866a18d2016c02d0cb6039c02f8063014214342ba852f023a00dc014835d063100de016865b01ce017c052806306960374050850d0aea14bc08e81491aa614b405483eb00fe038405389791aae0fd420f905f034a0f841ad8e77254e0f0411d82bb073a0b940b784e7006d039e0fa80e7005a0abc0ee828d12560dd473b837b20ae0ae4447835d058629bc006913f0a560d0c1a5841b03ce3a12146c1f5111e07d401681dd049a0afc14682b7055e039c32d850d12f217dc1028811063e0d6c312902a873b180c5578bd71762282c37480c68693358c937431fa21219f215fc07507ee25e2146c1f506960d0c154824d04b60774016865b19ea223c4bc802707ea106c14682bf06b61c0c5b742bf83ea00b4073888f049a25e42fb910b0cf9079e4d481e6851b196c8d382bf06ee14ac1d041dd83ea0abc073802d1fd607741ba8e7705720ad444786e306ba00341a1834b12f20a141468e6d08f611d42788a3683bb07d4016865b049a077418f8205856e24e41e18204863f07d40ee82b7049a039c7f582af005a196c408888f0a1a25e4146845f1cda11d423f84ed146e4dc43318603155e2f5c5058bc317961ba41e78b72851b17c4203858f0c5e24841ad937b0cfd07760fa824d01ce3fac01682a906860d2c0ee80751cda14344bc85f708f611d427880bd146e0e744d7800d0e6a1b420eec1f5049a0abc073802d111e14344bc85f7080e0c7c14681dd227d0c7e2fb8407205619f4271835b227d0abe12b87ba852b338c6498c83196a0c7c7e54293855e1cfa146ce6d052907d6016834906ea0d7437086dd0dc639dc49580e720ae10ec544888706f614ac1ba835d052607d41464349805a10ec47e88b706921f0221dc0e71fd61f0220bc4e9169107ae23c80bc826726645328999135a26645d540e7805a039c1ba835d06f604cc73b812d12f207ac29583f51486106c0fcc1f9001907ae07383750dc607ac016439d801a0776381934481cf039c0b181dd005a039c099841710ca29e412a8c63083e13b44bc8e85070e42841ce441794f20954997897907c7428443a40e7826600b432d81dd01ce096c12683471aaa27dc1f1888f19ea354c4bc8bf507ea3a143148bd714162f0c5578bd1190a1ba467843e3805a0774073888f0a1a14b21d0ce8507d203ac31440e7805a077409983a10f82095420f842101ce25e4057838721421104742839c87432af43e043838a5a227448c434984aa107c4bc432d8c121f0216cc0a1015a0d32099c02d0cb61b140998293814629e20fcc4ed1d0904ce016813303f10a36371852d27020b0c47b41f986ea0d7436e86e31cee196c95081f9060a0cb410f8205955a)))) (q (q (ReplayFast.packedGroup 6 0x1c01683430696022410b8177028a074c05e83011a2a3cba059c007005a049482a924519fa0ddc0fa842507ee0d0c1a5835f06021cbc05940cb800e0dd401688b7208e2b1c73b837b0232022636e86e3001a15dc67c8d9505860522042c8e105c901164548656800f038404280071152011485980a301120ddc37082c3065a1f6c01e40a3a166133c7298bf08113022485984ab07ea3d34221825d01521e9a044d0b3115200b41ba835d05863f7c58c843917e212aa022c00711520384016843d1a2e00b407080450112028c1b982db0f81028e016843d166d022615c8373049a0b5431382b6808b038404280071b2a04a4051837b1d6a0ddc044835f058612bc1fe896b001a052402285768147001c04280e11b2a04a407190b30146032c0448115095d04a60378075214204b425788d91e9904561fa8f4d088609741d040cba16600b41ba835d05863f7c58c8439019612aa051d0b306860d1498680a304b63d342578f751055038e0708085000e00b4380843f087a032c0948b3701120dcc071825d1fae12d2071c373011210fc0658701022a089445d8d2917122e1c25785590a1e155c74380e302f904a6070802d0e02021444f8299001a04a41ba8fd7049a05bc0a44129805a33ac070411586e6255c13086e5022a03c42bb877481c30214094816301c2001c0bd837681c3021409480e102c605fc8d480070392347412e811501e215dc0998e851a66069407581b08393058c3e041a58742032a0bfc0850252058c003837502f70d7c68e87c082c7021409480e102c6028e05182b88253008c05080af214204b446c84f5084e22c2070c02d0e020214070817f02f60ddc094822d103505ee47b80e1805a1c040428007113e0a6400680e104ae093409483770dc61b841af8a6f19f209248d3912904f605ec4cd81d7063d05ee51b8cb30622439c3d341298e020dcc1448b87022a15dc21640e1913e00b414c870106f60dd437186e106be0d7429d8cf91996016c3a38e5902520d0c1a2930d227e03848948311281904a615883eb04f60692042c007005a05ec09488a9039242cc102808506ee0b0c8a94085805a0724859811d1a3a02142218d8f200602a412887a6810b106c5848439095612cc04284f4840b22a432d802d1cee0dd41618a6f087212ac69980cb04e9072621e85f514de21b2094c17b000e00b4283865b111e354c6ae854d22aa047409481c917160dcc80641c98cb60dd41ae80a3040904a621e812882f7001c0bd83e316c605ec00383e3023a34740bd87c083630a8c18c417f91ee0dd20bdc0070cb600b44478d531aba455408e817b02fe096c12b824d14a208141a1834b011203847ba8e5f028e2dc45ef86d9240103862578a3708ea11cc070800c82ff223c6a98d5d005a141c32d8e7706ea2eb4370835d14de00342038205179228da0bdc65b000e223c6a98d5d22aa04740168507113e0a645c381290bea00341b9840708ea11b4222817b02fe032c51b417f84f61c040bf8d3304e905fe0bf8f9b17be06960fe83e082ff07241f5417b8e02223c283865b056211e41a18b1082df15dc2ac84011631028e1a1814a80b714342b540078146001c02d834302c6052e1ba82b506ba0a12051c05b111e13b40168299014610f4094814b04b60934214800d163211020a5c88f166d04a62fa886d06be0d7467740a380b600b414c84ed0146227c21488b08147016c4478007005a17d4436835f0146207c59e40a380b6223c01685f510da1c0432d8b4d053213b41bd852b225e22c202dc0070146016c094837b1d6a0ddc43a86e106be05ec16186091d6a21d41bb82c306f613b4016816f029600340a48a6f0a9e10e40bb8213165905ee885823b23560cdc53c825d074218246598f8b1a6e05ec0d88cab1b1904a6003805b014613b4016829d06e605fc0948115034a0b640a58b5f0ab20d248a041a5805a09446c78023201a10e4596854d0abe1dba094c12902de349c01383a1088505fe8d5914102f713b4153817080b7028c003802d0e0206941bd8eb506ee207c37186e106be0d7402d863311ee0ca426e804502f605fc087857e808b00b42a78044834b001c01687c10bd206941b9825504ba0b6416a41a58f82028c0168375225e14d421140a38962001c08e87c101460b645af81a506e6290c11041a581460b641ba925312d5052e1d08b090885001e0a58007034a089c8498018844f13b415c837304b609342148939056e0cc425c83eb001a39840a441a5800e223c0a584ed005a0a640d28377212610a40068a6f087a28da0d2c88f005a0ae41b9825b049a0a245c3811502df15dc09a4007800e0dec0b791a905460cd40b8cca51a9505be003837719da00b202dc02d0aee259c09a843d1a4e22dc01540078f82028c45b814b00b6089c14e91a905461f04051808f06e604540a884ed005a2d7c0038335069205bc0b8855916b20fac6a183b508b23ebc12f8294800f052c02d8227053a0dcc08a91a905461f045af802d12ae028c04784ed066a0d242ac830319660e8c372815109da00b41a4817116b215241f583df0b2606943208006860713b451b9140853b229c3e0422789da15dc961829d02920a04151833480b7052c276802d09c60454181837300b601cc05090a118da04b202dc70117122e1c16a8957044e0a8c31b805b0a86) (q (ReplayFast.packedGroup 6 0x17e411c438388420e0a2adcea92625097612e8aa281a717dc06940538a16014a2acc6f90d69155e34591ae837316ac0dc45438dd6230229dc0071f4114c6375883a89970f2426541438bd2050a28ec86310cd0ede1db887a816b008405a41df83be2122288c0bb10611436088878689c71be42c344dd81521eda25cc071144d120602e882d090112d68e785cc8963117c35141938a12064c0cc80ca895f1a5497444a5a16e427c3a8857488f3141c2b6853088b7178c68d445985aa00ac371843d0ad511369ad90b683df05cc0f7444b8dce1bc44924445897a0d14657821707523aaa221c30507ca2cea220ca71005614ac455443f881244ba051cbcd240e028c2338b2d05920c1221dca85079e27a2216c34503b9109e26f907e884744949ba913f07d5069e23b903700ba10d426f80b9034d09ae167826a88031c045ad43e388ee40dc21a81f509a61e9a1dac45f07690f0e2d79298876b1a5483f43a5a0ae0d1a1d0cbe700fa2b0a1bdca1b172e0c8c5b64377859a09aa1bac9c308c626c21b9c56d21290d7e2f893da86bb2ffc61a8463188d0d2623880bc866b192c5344333874a1752196d28726610ca69b293ae863f0aec18ec45f1f150c6618c8a210b42284218cc5af0b462fca188c8d513ad0c3636f86768607426c41e4301959201f45f6428190ee0a02173cfeb068d0b96346868b15710b6e346868b14650b6651685a918850b0e34091d8857f28a42d48c3c8207067408142b9945616bc60041a5834a0b9a159c6e91ce509361268c46840b195c102802a855f137c21a403d88e600f2155c5a517350a9e2d8905e854311dc9308466853f0aec0c0831c853b4b949d242998a1e4f4214ac9710b52271a13acd1508ee10d2133d0b31f3e19da130c72b17b9097e34c89cc84b71a343448ad8822b17e408a4257a1f20c348be42518be21dcc18f424d973e0af456c4249a4e212ca08ac657022a01cc478422d90c60a942ca42278332145423f8598844b37e46fe8453199104a611285a50d3204a2112c6991835088641482c122621fd428e42058492034a0fac0a701521ac208ac6a90cae19c4056811483df49640ba81d283d7113470384511c0906ae9f28304834b06940d58c1883bb460440c41d79a8a30342d18a188393440442741b18cfa191c33b41ab881a10445ff41a5881e10445f340e79c3e039a0bfc68b0d122ffa0bdcc410b6e30a20b8c6511aa105be6fd8cc708a637da0b1c033080d052e87c8f9b077904d662185b7185504ce56e83cf145904a634d8c3e823f2a7431a411995922b5454d86ff0b0d04562fb88f11cea1ac2069c4750cf9032e42d8594816701fc1f540a388fa4082016c191005902065e681eb0e5d018e1f481ce805b0f7c8cf4007800e02cc01680631ea2085c08f81d2805b001c016888f13aa02045638a5d0556028a040c88f13aa009c003802d1f261cec02f80a7014a0d2c1f581ef07c2073c12b8015053206640408657002502ce003802d0166032c031829d0f0a018412a80a1126e2c641ad80271166450432a81708197001c016888f1d8a096c84989570dba1b841ae87bf019605cc0b2829f0acd032e605841f0c1d02ce05987c1000e00b44478257256a0d1495387db0dba1b841ae8e7d0f7e0fac159928506164f846a183c318223e4c500843d02e627c2059c7c1000e02cc15588b7005a032c1bb80a314dd032e01680cb0e020062065c007016622dc016824d05120dcc06581731632059480685668197001c059802d1cba39f41f5805f014e02941f08299003102ce0038e7706f639f46ba88b706ea001c1bd8a6f06ba1b743718e7d1cee00b405982b307d60f0c1988d8707c210f45c740b3916e0dd40038a6f005a4d84051c737003102262bb86c0800f001c01680890146340c12e80d31bc623644ab8ac706ea2cdc1fa86dd19f1028e04482af0f81022604488b7000e29d40138d0301463adc1ad8ec50195028e45b8007011229d40138029005a255c68180b30422085c22d857701460fa4065825b1d8a424c15887230dba4cfc5a681c30de6136c93c8f46819715dc09985f31a3a0d22059c8b7000e022453a8027005a255c05983eb04ea032c0e98ba7039a0f8486d80a71a1a0232065c0291a06047c7cd8577014603ac1e182a112a20c62059c8b7000e022453a8027005a255c68e80b3023e2b1c18081d28167009c2f980071a0600b42bb80a3069204cc1a1825b0295028e013870119f5022604488b7000e028c8608377024a02cc2bb80cb03862632065c02d000e0ddc08c837521820fac7cd83dd01d6032c5c386ab127206c2065c51113d61f02059c00701460ddc09290c1011200b42bb800d016609d49188f95099e1292059c44b0291028e04488b7000e00b41ad80a3042e047c0ee817707d6074c0a2854b039a0f845378b35014e407c239808c81470d741ad835f0dba1b8c45b8007005a02cc2bb8cf9001a04d4161843b099e028c27a9231087a036c50340b386ba0d6c1af86e10dba022445b8007005a049482a904719fa0afc0fa82c325c643e45ef81f70356408415b80b326220062059ce39063e0ccc33f4089916e032c0598007005a022486081151a52069421d8132822b001c1bb8119005a2754459801881c73e7c742408981960dcc45b80b30112099a070c3c7181d02261b9835b06be) (ReplayFast.packedGroup 6 0x8ec00a8740807b336c48e921d007a16d43268bca85df085c1f58bd107a2169417741f1800e14a430081f1155e222e96084bd04b2389493641f18dce2ee450585ad0a5204441e68b5106a21bb42628e9f06e208ec89e8bdb03e2415c5ee41f186a20f3408886ed0b5a131474f83710d1a20a44058977017e474c27c84fd05da117c5e581f10e411b9e2948c210ab724345a8838b135914a60038b0315fe001c57d800716062b7c1c88a390c064b0454085e90726263c37383471fd610242949265138227544f245299fd6102400392c115021a342f486e7117a2bd42d2888b13ca14a4898923509f213ec57c89990e0227548e088830ab52756579932b1275222e0038af51fd6102496085e9227a22f410b89d3211e252483f8251125e1a5457c888b2151274e7f592c12382335c089867103a6129c12849c1a58217a493288f8936f14fc1c08f26935307f450049a78a0616f47fe426b8bd60074167816b04d601549f349a58d362f6a4cec3d30505266e04d83d323c126660038af7168a0e345e1499395be091454646018c022d4453283891605263652689931481261e585838916b92606129802a864f0c9c54d421384262c1a223c22b088d25fe1e989a292fb1b9473780ff151125ee1e984e285bb005416e49758836101c21e9312925708a4003826491df2d9c2d28b7c89ef28fc1de41e79256079c2108b67081211dc43d86951f1617ac0038aeb12f627e41f18975079a04445be82c10f4e13dc4778b6d2112228c07f91ee92f7001c5b38b7d0c5e16943d384f716da42243a38701032e1b94892836489ef14242878b6716da16dc3a587a7109610243fe906309ed0f8e0d383e292eb16a45be48ef91de1a2c346868916ba2a6c5c08957859e17ac28645c7a1061b8402e450d81a6289c2e343b1879a0d4c0c389570a1a117c1d882bb1f150c3e375830e92df3e2c288910892db1bb41e6882892bb16845fc49578222061c1ed92092081147e43d8b8482a716dc2d284fb0e96147c422884b0fa61ff40a990ca92a31bac95b49418a0e107c441448f810e123c1bc93e3135524fe122800715d5177e12285de90f30f2c376870b0f220dc41a783bb07d60aec43c49378b6a3c0a495cb510c922e02490c4e9155124564c582bd134524260038b2a92070e245be41e788ee01443178d3f03cd23f622e8451198520de21086108b074efc4c5435d86ba20da04cc2172382026446a41b5836a36240da85831a81236673883da91ab488c01548c78bde094c30740d781ae31b2460c5b51d66450a3abce6f0ead22fe8528eb1228522ee15d80be91731a043ff48b7a4423e4c65648b388ee2da206fc0df00c1116e2489237187230dc567845b17311f5e5ed8c29183a1f5c60048b18d1a2a2a455c68d14691e163508687151d00f6557868d178643343c2859d0b4a2ec45e5803d1771229e2f58012914711dc9f848638bc632523c3c8630f25156e2f58786894b1a4c8fc403d8a1222342108575148e156c01e84a4895313f4254489f864240ea408c5eb24c9064e8c88193102122563178050911f14242109312911b014c674939a90f717ac81b48738b6e21be2ea90c72439219e22f88948e832f743a08b8c90cb192c4ec45bb8dd216ea431c3530df216a40c3850305e6251c34a87e90fde20343d285dd25e9216e5168111183d215e60e81111455215634492c8909329dc2d489d8907b307c2d28c429077464498a4831822229aa415cac302222782174c5a509f61be42db82e8904340bc580840908be283a400c3211ad50ba6400815d02b20ba48e8480189f6175c75d87fb02aa200240dd27b02ba010a40cd1d11d624b82124c24909d9204698a89ec8fb7061c46f418f831e2d523e8c1c5060d1eee3de87bb0ea51efe62085a718011ef613a87bba112065c08a47b789d63c0a3d6cb2b0b4a2c523d5c82115e20f344fe47a98f522a2c1e38af08f530f2c1e28aa48edf13b4214856f0edd1e9e5d2874a8f2f1ba4963467f8d121ba486641e792a619fc0f384f68cbf39b432f84b28f0f11dc44347858d3621023b7c1a501ce381a3abd12503551d4e83e903700aa422419d81f70fa11d1e83e84770d811cde10d89fe8e5f18bc00a472d8d322ad2395c2cb255d119e233808116251c8e7a684aa8dff0bfc25946f5832e044c97144758c1a106c23a84aa8dbf195c81b46d7810e482c86846d1953a003a362c19115391b0615786768d7311d4015462fa1161b7c31746b58ce218da357cb1d161a2c3a355ca870a39191e0388063282118e604381cf068a18e432343498be20d2233fc0bb08e2198c5e34671832a044c0e6466388e2134c255464d979a34545e74647868a0faa31cd03f11c918de8b4867905ae00aa1a4ca9d069118ce37091e50bf217dc58243498cf219dc77f83488c5f11dc81b91c903322cbc446462d937e28fa314c3c50ffd18363068b048c4f19342fe8602870f080403b81bc80b3061c33740578a120e1c83e908900ae068472f80db00b1183616b8b3a80af142402b84f68beb1a5481545f388ee017444886df076d10ee21d83cd08760f2c4ee45c7859e414c41690e5147d161e7da82648aff117c47a423986c208e22b9c4130a4915ae34a93ae8acf01f435e4561800e179a2afca9d0cf10e6e52492ca833747b40cd839b23e1020601180808473))) (q (ReplayFast.packedGroup 6 0xbc01c826503c6034476a876101de320444f8c7a81df1d943a2813d01de0e0464641e3998a320c64981e321d232ec1d1823684cb0a1c78b80c90006082c3b287610e8a209c22e8d6f113e35fa01cc22500723c5c064800304161d94132874508a640746be42659b0603bc6da403999c6322401c8c96805f085c1a1834b11a607ec0be820f00f615bc2a085490a6e03f4008834503ee018c04684ab039a044c055809503aa05440d68287219e4a6c7ee86131712221c89283a3160a0fb420e853b005e099422a8c8321d2324a017c2dd1e2e11740178dca85bb32448748c7e84cb12ec76a8ef1086d07f626d821711a6083c05581f700c607340468113143a1c8a0c6c9df00de0c5204ac011042e0d141a584db179e07dc0fd817d00c63ee4804404b8a9600f67ec80948023085c03a84d7179e07ec008804b02fa07dc0e6811300c642b41a2834b00160234107834305de00f40fe818d275228da0fec0751c720b7433a86730d69063603a84d7179e07dc0fe83bf068a085c1a580630016073408982ef001900f60258007031a0ad2008c21700ea135c5e781f703fa0734089810500c642b41a2834b00160234003820f1fda07ec0ea845f02a206b4143801104ca39740b98611007a37ec6ee8d811b66244c6e6403d807a09a448084eb13262d2a01ecdc908ae00f2132c21700ea135c5e781fb02fa0d140d6845f03aa07f40fb820f000e3fb41a58063011a002c85681cd020a044c00882b504ca0bbe5af860884cb001c0c6c26516f215ba008c48b02a2001c40f82ad143a00446548c791916326401cc0ef1da900462d88011198a320c66783810c0a2ba44808a9715a20dac3468f02802316c40088ed51936327463b83810c0a2ba44808ad106d61afc42840118eca1ed43a28039191a31d4647901d002245b201cc7630e9e1d943da85b101de31f401c845722da181400882ee81df1d8c3a787650e8a03bc30d818d0a6e0be62bc85c485df10643a4818c856305940e642a7a43a3002130c82b1515090610c80bc83bb1b042c941c9a71a072412088c51515072653d824115b1035e41d919113d90276011853505a901ee00385290dda156c300803d00f6180c1c683a5168208ec12c868b151a0f2c06b833708ca27bc47c8b430b56254471a872505762d2434584e90d8602741a340d7874a096454683cb16821a2c127823b0dda035c1e881c913de23e45d98b490ffe155c42285b10de2130c85d8b470d562d3a0e4c3cb0d161bb42d7807d018e20a43e68417057641a422f8f8b068d035e1f581d3169101ee01e80070a5218042ad807b01ae072455792c1097a48841a282591c4a0fac15882172301072606b803d176214a437683cb17a207241f581d38402243a0e4c52907961bb401e8bb10d162f442d388290e4a039c19b86c30d2a01ec4d286990bd22f7483f9057103e26ba06bc07b007a2ec4345852916a2001c300855b0dda0f445e885a701ae069455788f90796282c0b4807d0f9e1a8c22f86fb09863c2c1538bca834b4b0425e9221068a096422281dc81af00f403d80070a52180406b8aaf04b2492206bc03d17622f442d383d100f61a2c2948b510dda0f2c3ff88450df6249485d8695134a2f7483f85e9129101ee01e8bb10a522d441a880070c02156c376800d17ae1bec0e980d7155e01ec1e88bd1048a1a2c37684e90b4e130c4118f0b17963a7c2d885b706e22664082864522062ee42a18a0a80f72f5c29486ed0ab6001c300803d001a2d4437d81d301ae2abc1228bb10d160d442768bd101ce169c41485bb104618f43fa88451d3e2f6c1b8810504c201ec5ee81c91dea10240d28373133109866e384c31e4e161c5e589991bea1c0450281a480f709145a8863d17b60f5c37d868b06a2247448d89170ab6054437684e90b4e20a42dd88230efe1c944228e9f26aa0dc4082826105760bbc19b84650d860be4386807b1ad63aba177c5f107d6174c10d855e84c3159c35e8a0b00ee4b6206bcbb10d160d145e885a7105216ec405884504c20f441f5821701ae0aec16782ee84c347dc49290bb17b61a5497c8bdc83a72d4437d8bb1123a001c300855b079a0f2c5058aaf042e0d145e883eb0ce218f41e883dd07be2f6c0e98305137e092c0608a3f171220b45ee901b179614540cc84670195074e15d82cf04c100f600385290c02156c01e860303a60f341e58a0b155e07c610b863883a714a401e860316a20d445eb8689001a001c300855b0dda074c5dc8bd103e220a441188390ffe202c74f87ed108a0dbc1b8810501ca266477a874b17ba1a5402b8bcb134a2184815436f847609145578345060a459c15d82ef852e2f720f8c5a90b3a282c5e58217024238020e9cb5106a21bec34486ed093220a441187f51d3e1f548c281d306e2181492541d38ab6126448e810506de04443cb8a0b0bba17845ee821703a6073435a80830d8900f63738529007a0e345a181f113de16b408883cd05de14a401e838d000e18043468a8d25821232177c6ed10463a7c3ea83a5047648ca0f8c5290ab6085c01e838d11ae001c3008347074a274c246403d8dce001c29486010ab61bb45a8891d177207c410b8cdb155e1a341e5849910521ffc37d877f108a00f41f582ef07a22f6c85d913d13a62f7201ecbd119b62abc10b891d066e00f45ed913d13a6) (q (ReplayFast.packedGroup 6 0x30042f581a7023a30da064c6ed019104f606483c50dda02540898b8312c61bec1e981d9183a31045ed84eb03c607bc61b848f071e04f43df883283df167427741e3988213ac4b18c2902f6155c2718c01091e167461b41d9878a1bb45c18c410b4a078c0ec8c4883c7044c04a81e3186e31042d28b8307a61bec1e286ed12c607bc600868b061e24942d8817b0d2a2a1c0518ead130107be23b8b0110f6144480041e397060f4c37d83c50dda044c1ac84fd1882062c94f85b5108a44dc3ce87e72726485415d865d08be3e2c62441d98d0205ba089c00716660f146228689022630dc3748b830316310208ec3231881044e62286e91706044c60e8c410d12076451583c9023907666228113183a1a240ec85090dd22e0c0038b33078a0e3c41987bb0f7d044e06481e3188a1a241e2836703b21ba45c186fb07a607bc3d281131e46041479593b283df213438587110e2616ac34a85b1123e3002089c3c5188a2e0c1ac81130129078e6228689078a146c3748b8306b2025451588570b5a1c2c089c7910f4a0dc4089939283b3311462486830bc21ba45c1835909221bec1e98711108a1e744078825108e13e422f81d9186e16640c088df019107662be86290191062e37d83d3098504762d4832310660e3c61b409597060254620818b15b61a3408e8c0109d2001c59986ed15b628ac600807d0b520f3c49884090716272c5ed84a50a0a30a208ec11d230a311208ec18b08422b6c3468095145631042d483cf023a014461b85b5000e2ccc5ed86ed0f6d04765c186fb15b61a340c58095145631042d483cf12c61244181811d000e223459986ed151e0e2c0bd856d139504760c5842118ca20dc08e8c228317062c06441d5834234720c6c8390216081c4d9418b983a02546208857031630a48e887d50dd602545158c410b52131456d418b812a215c5c18351183a1bac5158c410b522b6c1e7818d188a062c624868710463a7c1b8823b05821024308418b831a311404a8857183a28ac6208adb079e062c600869303722f6a0c5cadb0d1a17ac5c186eb012a28ac62085a915b60f3c411818b04ea30da0c6c09510ae2e0c1a88367183a1bac5158c410b522b6c1e7869111c63fca0c5c4fd06a23a7c3ea871d06e2062c9144179871229f20b7c6fb07a61244492409595b62e0c6208095183a05bc6248015110a2e820b7c095183a2b6c0038b3307961bb40b78c010d261efc6208b8302f231142f581690fb21fb437d817d186e2f6c3eb84690a1e117c0ee417d8b6a48542578a8e82f3025460e8adb000e2ccc1e586ed02de300434987bf11c6461c1104095800e2ccc0b78b8311f202520b7c00715b605bc0bc868d16660f2c3768c411706258c37d817d10662e84715862f186e4a7c2da83d1151e1a548b4860c82fb1bec2a983d309863c2c6148299186d05e60b78adb189200545d080c90dda225c5c1416f988216742d28c37183a05bc28487ba82df2b6c5c18c49002a2e8424881438df6266a09ec5070d161a0460087bd189104ee2d9859d107221443f682010ddd044e15d823b04860c141a28a7c81fb16a462040ef879a4f72071c2010dda060403b81c514560f342d491b88193001c59940958716272a031c6ed0c51012e1c58b66807b238454e403b81c6052201cc9f902222d9a017c5b724c61d2a008c39715c900261c483911635000e536838d1475000610b807b01fa000445280030012004422a8451194100466de845d193d002610b807b01fa000445280031b7e00441a28e5d04e20022008c343069603f4008834509be433ca068fdd11c2234c01785c50e0200e47e680038006025201cc345002201ec86782170696063426f83431fba234c01780fd03ee018c04684ab08120734082940d041e00042d88007055238e482b86511fda096c01f8039007a175c3fc87d30a4e2c5401d8ac2807b2cac56a803b86d621e201cc8510582304a017cac5165e38e438d40018686004400082ad0006229401784df219e3f345e787010db62b142e2402f80f603f400080031cba0d1401d81eb005e49644c29249085100be01d800100f603f40018271005e00e44528e5d0032182c50e81970286171201dc3450002000c13888a51cba00260f7800906860d14008807b000609c4017800701fa00e40f78197032a12ac5e384090b8a3aa47f68347246e00fc3d4845b0c8248d460e4039914a397410b82b1007205cc0e64039842e05e40f5811302420a6c73a83fb0012182c214402f8696085c4528e5d068a2f3c0fb8063039a02340898009943a0062001ce5d06860d2c07e8011068a07f2000c3e500f603f40a881ad050e00bc25b84df001200ec064803d03b6082c78b87650ec2000400187450f620c8401c901d08ba360a01ec009007600bc26f84db0172085c03d80fd002205440d6822502de012c0bb81210ade14dc13281d91ade114c6b64009805e136c1a18345042e004403d80fd096e137c004803989b602e403d80fd007a152c742400982a206b40bb817d272a04842b785370012338c66e8cc503c601b419081c718d635aa004d39501a200e40ec8ed50eca1d843a2813b027a00243d880ef07020892077c32111f900e66408c8918f601b4400402f842e0d0c1a5807b01fa00440a881ad068a0a1c10788d3015607540fb81fb012a05f49ca856f0a6e) (ReplayFast.packedGroup 6 0xe6407685b10b6a2a1c5ba40ed853e0e6407682ad0baa13ac14d42ad821a1fe43fb87d31c563b9429184090d9a3fac304870f0bd21242155c2e9103503b614f85a70b5200fc07682ab0b52169c13c8d0310ba0a62155c03f0b4e16a40768b810543001c324829a81db0a7c1cc82790c4e1584681885d15c1034637c85b709f61bac93d8043155220e45478f0b03b603443f184bf064203b429f429f95ae26820ecc2bd03b2248a14dc55b1605012e0258b1485334bc458540058ee200120cdc19b21f6066c4c64287847610fa141c6490ab509e613c838b0726001c4f6427993f20e6400389e28213042c0848ae284e3066c4ca8697134109a62f5805d04a64fac23f802a84cb0b1c1ee83be81e703cc0e38126840b047423b8b010542195c10282d300a9097622f805c846f13f413c403784f600da112cb61000e2c3c1c68c1284431a1c15e83591339082e595890314ed07f66ef86191c1d078e52f85c4834f15e4244417b819e082a0bcc0f102ca001c095416d90ee20d2096c6e90d1220ca094c23b20ad026623b870907a6026434a891f0cf616c415d8eb9018b3ccc9c94091809e415a01fc03f034d013e23b896e807f00fc094804f01220b8c397812d08ee04741288c4b007e04a409686d50d2a0314313816d15a104a6027803f01220b8c3978129025a11dc08e896f189504b61a380c4825303143138ad1009e00fc04882e30e5e04b40b6804f025200fa0b6c04f007e0244171872f03c60f4c0628653013221140b6879d013504a634a8129023a1b7a07ec6270735031606280070f59031601f80c501220b8c02791df0e5e05e2062c03f018a477c07e883d03a6079a07ec091057a0d4c07e81d8818b03140bd41d98d321c1438483ab05061e9436581fc82db30ec2d28c16818b00fc027809105c6477c39780c502f2024441e82bd0e1205b440b87a5272623ba0b6c83d02f2199404840fd87a623ba062c017009e00fc8ef809105c604743978657206e1a540bc809903cd00fe00386af007e0e343c64091834e03f4027816d018a11dc580862f27fe0764269808712a604741078055086a0b340488b6f000e0d92107c6e10db217e45b741d9810e254c08e90370fe21b8436c8b6e82db013c0d380fd007a00fc313831a818b1c24062862711de1bec41e81d902f20f4c0b681811e461e940fec84d21750766027819902db23bc9ff804f034e03f40438709012e242c0e882170422041477081d902da02ec1a08f4711ca0b14858847305760b1c11d804902f21eb446c939282db05b44fd8b00818b013c0d380fd007a031456841e385562e4a0ecc04f042208640d380fd0b2e42fc237857107d20f9c05e82690656239209ec8e507d2025a062c04f034e03f401e817b000e031207ec1a7009e285409e872f01fa28943138abf068e074e43d86950131069e65191de82f730642d28c3c82f32e542d28b9c82df0a94593802a827b2b0c2d28ad4823b065c28b908881fb2a7c2d28aa081331bec38483d30e2221143ce9393053e3c8a027c099009d034e94085eb00aa0b5c28e409991ba001c1c6876c8113470466b403d81a600f4043825d2446470404c80891a024a8458283e70dad034e03a80a1015e038a044d1c111aa022486880f3012d022604483e911c9022604c8cdb220a08648e088d52446097401e82bb05f6034c05d832b065e0a8c0718489091e2a1c2d88089094618242ee819b14fe0bac52640e389ea2c02069d21b07ce2c1201ec0870bd64fa46049265013200f490783e90432084447282c9017a11c4496900120fd00f69f485eb010e47049328099241e0fa410c821111ca00f43688733232503268bb8c6c812b03242768095023a02e40b780c909c2001c5998a2b079a1bb45c1838914fa0d141f58c41040203f487740c981922e8404a80e3058e05e44b1811d017204f40698a2b1706001c59986ed188216a41e6816f0716272c4198e2b07d6174c10d80bd09221bec387817b0b6a345461b40e382f2001c5998c41027a05bc04a811d01922e841df830701c60faa0bcc0951706001c599834502f1034e82982cf01a612e41df416f823a03245d0809512c61a046249053059e034c513413d827a02e415c8c010d16001c59986ed14560f344198e2b10521c9462084e9012a03245d0811d02de31241718b8312be244424886a90df642ec9aa86c31b860f5c1ec820907121e0a0b7c2cf25ba224426c81f50ad231b209ec0b9000e2ccc51583cd18021bb40e98c40817304740648ba1012a02e41638341077e1f4408e809501720d041f540b9823a03245d0809517b604f405c8191077e31047ba82cf09d61ab404a80c9174204740c883bf059e389462083bd0dc62e0c2488ddf1bfa0e146c181fb20ee38742da8c36827b04740648ba1012a04f46249053059e1b84009413d97b604f408e80c9174202544b18c4118a230dc60381990dc6242c06590770b8202f209ec11d01922e8404a845f112222246248c3708c6300404a918d0caa336c53e411d81922e8404a8b8307a20f7437d9185188a047462490bb108a203c09e82bb0e8617745ed8655273e29f209ec095097a29f432a8bda823b0b3c4534113840e22fa064c113019204f451580fd07922e0c37d83d3023a05bc492870b0d2a1e9468392fc823b04f4515809502262e0c340868b1892))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c18281c50751065e320832081c73aa41cc404da1a20fa486885070a5e398c043804d00e20e5c015819701fe001c858803d010e0e5c13188e504320a4c17092570176038a149c2c9051a24e2026c071032a0a4c04390d1009a0fa41cb4293852600741cd4293832a01c4283838100562604165829307ca0c121cdc50707010dde73785f906ed0e661a2815a872f3cfc18542b38bf20b341594391970230f461a818b173d0e160158a2727450e06212853286f314ac7424375a01a08cc2c785fa867301d435c42b38cf21df433e417182e20c82149c72b0029082616192a3007a48da00fc01f26d1080e19c839c83bf142484f85cf0b3106f61e382b28273359430e8d7880830f242db836b0aae0f241b5848b0d1613a41bc869f0d3a14dc37c85b70b520dd41c085c509e615e409c82070412080c020807f0b9a315c0fb81fb07a6314c0ef8c4e8083135c26d8c5b18b201b402083f3052504e629b83810b8a15e41b5848b09e61b241e4868b09d20de434f869d0df216dc2d48375035a176462a87f90ff61fdc8ea81390eb61f2c3f08e2b09ae136c0a890450e2610ac62d8c5907aa01041f9846b0f8a1f1c3a2873f037a3bbc29f438186d6122c27485b70b350de62d4802e86eb196434c8a8f06ea13cc1d38c5e86eb31845e98c5c86d70dac1e485590b5216dc37c83750dd21a2454785530d322e121bac36b06ea16a416984eb0532138c1e98b7e86d70dac1bc8375079215642d48537012a17c41c084770daa1d4c34a86db0dc6142450484e1005d0e061e485590b5216dc1c087f9108a10ac5c086e90d1232fc5ec8bca87030f242ac85a90fce21544a38c3486f30dd41e485a90cfe1904169437586d60f242ac85a90b6e0dd41e9807b09d60a6401785d50d2a1fe43f389470a3e2dd21bac5a909c60dce275807a86df13ac554436b879215642d480e709c60f4c5ae40c98bd619e445381f50191007e012801f15563e0a1a3c53d0a5d00460088b6c8657268c18d899682af0f2c0ab41bd80f208240de431b871a0c6a190c55b0637001c12b431587a62c5a134d3e904d105ee0ed817a8227042c089430f8d22177a180c5ab0ae501be037864685bf168416f42fb8d260f0a177c59f1ff10bae2cf922885d322741bc400f8d4a003a173c859007d0b7e3428bb682d3169c0b441158be2045216ec5e92446027420042d3800e2bf45a5838d17ad08de3e987e7046d0b1e1e981d8858b142484f895305be071c84442bd8dda0f2c159c68d10710ac61e99178855708045f24273916e029a134c26904d50756459847704a209cc0ea85988543470446a429f9672001c577838d17390a6e1808a1a85331a6401740dd81ba2a6a141c5e1056509e634a802e84e30dc41a889a084af2654328898e81e7254c284909f01e642220c9ca7f03262ad210ec3a100fa4f120f6c509211d07ae0038ab483cf0e2459241b586ea27320cdc98714d1064e1c48b8482c300e4575415f8bda183a0aec6ed12b9056e00380a7814e09c20abc693104505564d8936f12e104264fc838913b1037649f8b80816b0c14165802a8123425c04a404b82a2012c04840a782a20246003819a8097001c0a888cf02b62cc405a809102aa22c4053810901124bac04a83630bd22bb416a803f1fda012c1558b1a8123001c5758af107a60d6405a81510536056c59881550f721bec053810909d602540f78aed164a00fc7f6809111022ad205ac151000e0a6c14c8aeb0df6056c59880dd15e20f4c27388cf014e042427685a709c602540f78b1b0bd21c04592850f0dca001c9fb85e902a244f43048cd7088e03d405a815681bb001c14c815105362cac272815d02b62cc446784ed02be05840258577138a3a4406e812b1a9d058638085e9128218220afc007263905760038b1b053205440aa87b915d62cac2d384e50b6e1f74364850309f6129459281930095056e0a882a082b340fc183415582a222dc0a4c00700660e4c1c588af16610426019838b0726001c3208b02814f00cc053838b07262422053c9c70b1a001c4c84033853e00cc5be8399000e2b9a019c033014e001c02340a7800e029a07dc1e716e903b654e92f8814f00cc5c0828315d5011e31385e68067001c14f80ed02b613b403d84eb008e00cc05380dd1a9e04247bf8161014a017c66f40dd82be057466f873b1b81029e87c819b0aea15dc1f881a501ba029c97190f904f206d40f6821c814f43e405380a506962ef40a3827901f606d49ce8d05127103760478bbd011900ce7f5803301ba3e4c0a48a370a9e15d206ec0dd1c0e34c424a8e1281bb15d42a78a3722aa159402f4033a4f207ac2ba85770a8a154412b8032808f13b414f8047016a01ec30485e9057902d602f80dd016a0fc40ac8d5f02aa351a0acc15902ba34e205acd8102b23702023c4ed053e056c0cd8cad02ae041402383f1190a0422023c07b09da0a7c7f58149146e15d42bb85470a9a49e4023806f011e046c4e880b508b20af20adcae107322d72084cdc11a9e3b8473e8d8102b6337a076c29f033603b414f807b04f2081c158810908420af617382b98c820252084c29f04f204bc08485771a922ab41f4873b12710ac6576812f021215dc6a48e810e7648c4639845d1a9d03b607682ad95d6194456f40ed853e066c42e83990096217438a8089053e) (q (ReplayFast.packedGroup 6 0xec48e88823098a270c4dd868b1316143c4d882532112228c13a80ff01090146027823b008a25c40038257023a0cac07189c90dda01444d8811504e6262c0aa89c7037a031c3e782bb063a1a8a028c04512e2047419580e31392001c12b842100a2270c0c381250f121f943cd904d05763e2c22f9073138d04960038045031e038c4e48421009e08ec12b811d06560f144358271020a029c67485328237001c139404f81c6415c4e4404581c6272482b800704ae047419583c501c6272409289b1007a262c3468045138e013c079811a824b001c12b86ed01c6272408e832b078a045482b868b10463a7c0538259134220cc3cd848b0ed2049208ec11d13620454345800704ae271c096897112da1dfc3e680a7000e095c4b883cd01c6272408e89b10d1601b482b898b02aa08ec24e831f05ed04b608e93d3138e038c4e489b1022a1a2c00382570dda00744c583cb02ae3a7c82b823b04e204142278a5b1e050496003825713160f2c11d92e3020a09c208ec11d008a0a5208ec9a10df6038c4e489c710d6255c4c5868d000e095c1e5811b112a1024210862f136a1dc4160411b800e095c37688390fda1ffc42280e3139217ac4e18a5b02fa48744da8aed012903ce37d89a0808b001c435803f138e16744e1847701e60474284841b008a1d1c3a98ba902de08d402a41158b4e271a071c5fd02e1028e3758fd2810308dc41087f920c501be58589ed00fa2a2a036c25904d501ae23886630ced019603d865100c901a616789570191019e08a805c80cb0204036806900ca253c4a18067126a41043f6884b00d601bc47f88ed0df61c3c34a929f07a2028c96e87eb12d1028e45a806907961a34018406f80da01a4032894300ce24d482087ef0f4a470c040406b80ca253c2da894280cf01944a7802310d2196c46689430b3a01a403690730b6a1fbc3f687a51096470c47f806712d223b437d929f0e1e0f4434a92dd057a22d2033c06d0fd50196036806b000e2334032896900ce23fc8e187a110164202033c06512d201bc43e894f002a23b437d819900d201b4033806b0d32028c8fe892707a2021c44483bf0e6a3462032c007119a01bc43e894f00ca038c11381990c5e249c2d390450f9e0af445a8a272105038e0718959000e2334037887d00ce01ac47f91c3078a1e843cd877f0f9a1af445a894f00ca04b4822803f124e142400682c5023a083c3a940e3800e2334037887d129e01a403580e3007a007449388ff0b4e26f2071c06f10fa001c46686ed129e01b403388b507961a3447680e311fe1cbc49386a30f9e05a2071c06900d626e42d381d3124d028e036806700d61a8c83d908080df01bc040c007119901be4a785a900d2019c37683cd010222d4051870b10721c843af87810f9e24d40df806f18d1028e34688b481030f34376894f0b52038c49a80810f921f343cd80a31051038e03480670d661c843ac879b0147470c47f80a3124e1a14347896904d22562051c5f30d0225a2040c6ed129e01b4033806b0d46249c040906512d10206034806b0be60b1447f842113721a244ac406f881201b4033806b0d7a256417d8421124d013619c84aa8047008c1c583930095008e0a88032803701cc03a80ad015e217a006c04d001a07440438ea90036013400681cd0422008c38081d1010e3aa4283853307024da40ef8669028e2f7c78f81e08047013400681d1010e3aa400d80071d52011c04a8149032d006e0d2815a801b00340378023024a141c2968081023604540fb870101c64d9c00d80a2801b0204754804d0a0e070c037852d0046046c08a826712ce1b740a5800d1d0a056c1cc84ed052623920a5c06f0046141c296808103ee2b2c129905681c7141c380828d06ee0d92040c0230a0e01bc2968ea9009a070c0408053083e0fd40fc40b9897a056a040c507009a046c037802303ee00ac29680b91dc2020205cc507009a046c037802303ee00ac29680b90422020604b80808173013408d802303ee00ac05c8d111a2a021c59683968173141c08d806f004607dc015852d01c6395426a80b881c7141c026811b00de008c0fb802b121614b47358e5f01732c04040d2231f69008e283806f0a5a046c0268ea912162c8c0118a1f070a3e6c1ef8b6523c9008e283852d1d52070c08d8023083e0fd44b386dd0e02052c27b856309a202e2037c06f0a56046c02680e30102025c76081c481c7045402e82cf105a01d431683be810301bc08d804d0102005c1c2408180de14ac754804d0a0e046c04080e318ca0062071c0230e022e2421e81628103242c132808080df14ac026890b038a13b40378ea90a0e070c092811b03ee071c37086d916be003451b842f06ea2e2c07141c783ee14ac30481c7001907de1ca8874838f14ac026890b038a13b475485070386049408d8a370a9a10bc0158b8b0466038e936815a80df0134485852b1d52070c092811b022a01bc0e284ed0c12003407181c7146e153c2a68547085e3424159802a838f141c380886d06ca08ac5f141c5810e092481741c39cfa017c06a81ce809b01340e181c71d520e640acc15907d502e674280b8809b141c299804d07f60fd420f8b55000e14bc00c8ea921f24c1c5ef81f710da2f140cc8f1f225102e616986030c7a02e2026c5070a663aa402680e3084a071412c815a838b) (ReplayFast.packedGroup 6 0x93c5928401079638f401f913083fb038c82b8c3483bf0b1c5ba41d78422490a0abc6950d36055a0d7c4e700f504a6555802500a634841658385120a0d1a092c3a520ae30e2044c07b03ce02243248c3481c7192403d4089800e079c00881e703be038c0f3812517e606bc567868d000e2c945ba8a21128a18c40ef807b2382308404481d7181a04440fe8b990d1a0d4441182c71d3e30e4094837083fb30344a28a27186213ac5418b290c82144c218809483c31a6c9d8412583ce06bc5678a21000e18c461884e912761024092807a835f06bc0f092c104b212f4216922083c3079c0f041af83ce4c24003863103be07f461c868110661fcc0d7801083fb001c0f38b75128a255c5cc81fd057612f400841fd87a62c947e087a5002221349608c2d012907e620986070601038e01180e283ef06e403d41e1825a29ca0efc0070876077c1e68b250c4e2c7c0f0863f1641078696081e083cf194403d41e1825a28f20efca2113e60e344f441db8bf2009416b8361034a015493a40d39482078406993e912ae00741348a690632076a069c1df11562904376807b14ee13ac06981e7109216743178a7283cf3c0c53b40d394ee16c42da80d314e5077e53481df03b7293437d807b09ce1a2c0e981db1fd610240038a410dda07843ff8829124a24c440e87cd07a601dc361849b14a60cdc22f87df16d107861e583c5079a28d4529801d13b1077e53485a714ed076e2f486950d3229fc97e844920fd074e320865101290746229807a8393104403d41c7892a2ff20e2c699174503f607e81c88387042c40c40818b6a02020dec6eb0b6a06f2034c01b003a01a20dec4fd226d06d699592ac835f4b0425e88bb012906961b088d0832f16cc0188043035e4d2a07dc0fb170904e609c8d8282fb2e7c1228af082e3025407384ed02e105ee011803282e307f430b86151bb105be05580af0b9905a629991f30881027e0ed831302f61d9c04f40d18a163e3a032c06501a1058e0328718813f019404f409383ea1aa480084d3012620ba0adc2851c4a08c48b940f5a14642dc9d280f51511055e9d7809482ab1ebc2e9414b945230f41918b9e82932fb45f3896117f5051e54e80ed266e4eba097c23f040504b632a807a824b18242f482b8823b49cc241411b87fa101431d41158e023692019c03306360012079c0fd149902e64188a40802329cc0f38b7480132cfc578838914a5000e0088009000500460088a44809f008c00240458d3228b2002c00704ae0114002804f0172142407183cb079a0f144c58971065600348d8892f0aea1132071c9c7009e26c42d38045139a1a1400382570dda20a4405825f01c6117c4798d0f0cce102483889c881c701144e689c7009e26c4342800704ae1bb42d3825f000a02e482f85b101e62a3a05cc9c7009e26c402289cd2036270a027c171008a273400382570dda013c01e898b002a0cac1a981d912fe2682027c045139a1a04002800704ae1bb44b8829506060f3438581050f220c8413886410476131c04a4005808a2734027898b0d0e001c12b800512e20f343b8803f0dda1c2c3c882710476160c89e82b90641013e0038257000a25c41e68771007e01144e686ed009e08ec13887910d021c2a027c00704ae00144b883cd0ee200fc02289cd0dda046c4e486830e161e44138824313060d1418282bb04be0832002c04f008a273400a89150656262c343800704ae0f2c002845f007e26d44e386ed037a26e43ec87ed030202e44e1858101c6080426440e3800e095c01f8045139a013c4c58687002a0cac48a89c713720014376845f0796060405c89c30b0206f43fe85d6817300fc2cc85970a2e16c438f8b52809f001422f8045000e013c3cc803d136206d439c825f01c60aec05c832b033215ec44440b9800a117c01f89c7000e095c37683c5137221040c08f3d1375013e02289cd0d061a144e4803d1361001600380a7008a2734340804f0576001401f800704ae02e440a880b0f9e25b44b8811524421e6208ac9c700ee1a8c9e440b9808a273482180bf13924b0404a404f800a001c12b804f047602e44e4824326b2260a05cc0b90009013e0028007009e038e25e80a6809f001401f89b5008a27340038257139217840ad8345009e0f344b888e51362104c18380770e4d013e02289cd0d0600fc4da800704ae1bb438587290f2226c413888e50ee1001601f8045139a001c12b86ed13160f2c343800501c62454176804e81c7001c12b898b079600fc02289cd01c6001c12b8115008a27344c58687079600fc37690910bc644f404a4115808a27344c58687000e095c1e5803f0dda08ec027823b000a01dc02289cd13161a1c0038257079600fc376832b0e1626e43c8818104e204140e8877081c747a44e44005931600fc02289cd000a08ec08a891501c5045611d8045139a262c343800704ae0f2c01f86ed009f00543b8804e81c701144e68687000e095c1e586ed25210016003825713160f2c01f8045139a1bb40028015122a097c3354051837a1f3c3514005800e001404780070ee2262c01f8051094e038c308858281c701144e68687000e095c1e586ed009d0146003812f0ee215dc6a6404f8f1609c2022c9c7000e095c08e832b009e08ec02280510ee20f6c3c787d91d3e25c44da85ad078a038c4e485eb0dda))) (q (ReplayFast.packedGroup 6 0x1e7c60c85a5107e2b6406f8b9f217e06040708b8080931e7c5ff8c190b4a20fc56c80ed145201240088093078e02045cf404995b220fc60c85a50f3e03b45148bff00922e7c1e3885281db0f3c6f3404997fe20fc024855681bf16c42db87b32206309a049c4fd0b4a0a42040c5b51832167c41f825b01262ffc04084a8812716d42cf84e9129a024c3fc87f716621f9c7158e17170206045ab8eb8813b2ffc274895b0332037c62388eb0532309c8818f3d0b6217044a5927910de00a404a87012622027206fc199059e0efc4df84dd147d01260cc895b15b200541e58227034a2cc4024844e8103020456c83cb010f001c598408192b60204043801103ae0664132890b012e02f41f3846f1111020601f8c1902260204514401f80f63aa43d98b810df6007c06f87f71c5603ba00fc56d17021bec7548a290a0e4c3c3d9895b15b20f3c076850512e616fc00f836124ba2e1c04a878503b6311a076c641012a1c041ae8ea9145215b42838c3d12b60ae42f8828d06c20d6c4b9925d17fe139407a843d03ca48fc0a28e830b9603b423d8ad90aaa480207ac95b12e62ffc7548a29090211e42aa8ad881bf1ecc00880df170221140a586fb01df3ae438783d10d2a4b742308c4681bf30f4008895b0a6e00345148b810296037c19e89c9144604a41b0897281bf0034514800724ba2cc40bf80ee819713ac2ce8298819324640b440b7970a0f4c5d140b3820201ea049c10d1181011e023804e80c30d2c5e78343147e067c3a6405f9652311c613930f1d7d015639780108077197c2678bae806f26140908ea9042e1cbc84f85cf20be000469e83ea8027004401b80550bd63fac82b81ed00be02cc014825517c24bac91c9223007616540308b3b002602dc0d188f9014d0186059923925fa415c12a922325d62da423e8fae807702cc91c92fd20ae4bac02a81ed1cde17ac7f5807b012607d4030803b16f21c0a059c05503da017c2f58feb1512077202fc05503da17ac02f859320ae3fac2ca897d004a3a4401393e901661c0a02fc0250de64fa482b80271fd6015474880c902ea032c01280df219e07d435882b700be02dc46585cc81bf0324065805503da17ac33c93e91fd63a440bd8027004a232c3a887030b9a47540a0842281930324065c47d084d032602a8feb1d2217ac9cf802504fe07b406f859104ce32940b887350d62032405b800d0195037e83f84331f1501562f5905727d211dc43d805504520a94157907c806f17ac9f48011006e488c96082a501be003c23b887b00aa0a8483e820d02da04540f140df806e034c9f485eb24460a949608feb20ae05dc0138e9101be03d42c9859508fa39fc4be40f59f8a3ee416a800d01e9037e01b92c127d217ac9118feb02ee05b4748863511ee045435284ed01be01ec2e6833b03f6040c030837881bf4fa42f5803724460a947f592c101a605dc748816d0c6a1a9c6d285930b2a4e44506819d01f23c9408f93070436037a0bbc2a500562a2428e9399013a078a069c5f304d100de82b85eb27d207541079255006e05b40ba896b02ee00ac5b48f3b185e0eec74789af07a2066434a812d05b6034c4e78311089505de9f4905703aa083c92a803702ea07b47f58251151205dc3808e6e82ef415c12885eb03aa083c92a803702da26bc353847d27d205d47f58e6d13ce08648708f25044214ac11580df87d64c1c06f8176845735649948985260d0886851901500f60fac27680df1d09086603d917d09e634f410c90a31d0a3c2472e83ea843320248ea8215869a0faa0bac02512f2308a01bc1d5041e49549f492eb006e02ce465817a806f415c0ea820f24aa4bac9f48cd7042a094473680b3033a05d401b83e082eb075410781ed27d2415c92a8cd7016606747f585eb25d60854128897d141a11f49838bcf07d605d410d82b704f602f2059d05703aa083c92a92eb27d2335c10a82511cda11f47f5822d0432369415491d50165086611684f300f634f42e691d503f60fac9338e5d06f108569f485eb144e100494093990969075682b93e9238211dc0ea825125d62dac15283b6841f17ac82b81ed1292144483f8f8b0b26166412886a506fa0ee438084b4841b19cc679862282db05b419441df839e0ebc183412586b20b1a008c1e70022038c61a4089881e01ea008c00700220224051d2c10395022656780891732028c61c8125000e077a092c0a318721a64567808917320f1c363822116e9028e567808917320f1c092826d17e630c498b80a31052415c3e6896f08be204c101c4091fd5028e003863081130224051801483fb190403d40a380f6074c0fe83d1159e001c59283cb024a09b45f98945011244f411d8feb0c1a107c91d8b75181a14447c5907f01460e2c15d86a50f02001417a8215259d07f65678007164a0f2c318812504da2fcc7f5840916ea1bec618931711e60ed449241df964a0d4c0ef412581c630d40928089007a00540928c390d3202240718c35007a2b3c5cc814316e904960718c35024a3faa0e5c2b900f5049603d81fd0112038c61a803d159e2e641e38421181a1bac20e86590d1a251432a81d3024a29cc11d8251000e335c2538b25186200fc5ba831701c2489c00281810402072a0fec0e3186a1084606841d081201ec2f58089007a2b3c346894503fa19540e98a73000e) (q (ReplayFast.packedGroup 6 0x12b4296410183ce48da07cc1eb03ce30ac00a813305b21bb407c879306de01ea07cc1e7002a30ac37680f9183e04cc16c8add246e433404a8aed1806129403d40f983ce30ac00a8a2d09f6001c55a923713b503d60f38c43002228b41918b8481df079c621836b185503b60f3869915b9037e37688230faa3a7c16082872465033e0f3801f03920b0204fc43908da480204ec41d02bd025e5438010812714240084091925627d2043c0cf013d0206192801080cf427c0084061859a08ba02fc5930021015e8be801080ab440c008404fa79627b2025c40d00f501261c78010803f021c1b38047187a021c376801f173e0124613804b0022013c02a8a290f0e32fa02acc3d02a20124613804b00224c3c02780551832007c5cf8087078a1bb4090825b0275015600f8b9f010e0f14376825b03160192027c04b261e004461e8049184e16dc00f8b9f010e0f143768b8107220ac429c814b0302212c10b8eab012e1ff460c833317fd012e61e8049184e007c5cf804b008228a2024c01f170201240a582bf0022143c027801f173e0f4c04383c500aa164c39e8598809f2e0402482bf003e052c008812d14f6013c60c8a29173e01ec61e8087078a2ffc0bf81b880ab117c00f8b9f07a6021c1e2847706d2311a027c53702a2007c5cf8087078a1bb41c7864514462efc85b8833022e0a7423b8a89094e1e4c125924e8093007c5cf8b8107a61bec61e808706a60f14376804b1d5200441c88c19037a4a7c27e85dd108a1e743f38fc111ea0aec32e845f0cfa311a00fc0871702017c56c801f00960afc51480490a1e256c1b380551a2a0af41c4875d14f6013c60c811100ae11dc84483b7145e06045e791eb17c9015e00f804b1452013c60c8111057e2e0402f8ad906ce01541c48a7b01da30f44ad808127be211415e875d0092345437d8c4700c2118485d85b107a242fc1f581810555013e00f804b057e28a44ad836700aa02044b6880b00be03b456c8c3d27be211402780490a1e25cc02b802506c2311c5c3809080bf2e0400f804b057e28a4024850f0df6001c92e8b3100aa024c1e68c47058620a43ff880b108a1a6438790bb0b620f4485f859308be11cc84084b921ad007e02780071662019c51483cd0022168c02f8c4700922e041a8925d0df6007c3d98c1909fa0b0c065406780be01245c080111d52085c60c859f09fa00543d98c4700220d742308097108a06048a7405f8022012402f8ea9183213f410b8b810df630f43d98671013a0b3c0ab870f00ce211422f9216813b1ecc598925d0df603bc56c405f80922e040088a29003e1ecc60c84fd187a2cc41a8925d0df6017c16781570e1e21143f3882511ea177412e405f98322cc412d89da8093017c613809d009213ec2818c190022015c06f8054813b027412d4049813a01240768ad914520f3c02f8b81184e1be407a8011187a0afc2db8823151e1a540038b3100aa24cc38b40f5809228a42d18c270b7a027456c83cf00be1be44198e3f151e3c2c3f2845f0d2a0f440c281810eaa0ef2024c05f1702027456c8c270df2012c0088d610a0601244e48eb724ba2cc4077c25b06a20f2c008930f1c7e2a3c4338e3a8093309c02580110a06358402f8b81013a256c09b8c3d261e01243ee8acd09c20f4423a84e917fd032e71f8f5d151d017e04e8ad9000e2cc41e580ed01961e4c02f40cb819603b641f925d01bf196c02740cb984e30f42db809d15b2012c51483cf057e1e4c75f8c46813b309c37c800724ba2cc404e8c470196012c51482bf187a0f342db82c31525032e04e8c47184e004461e80cb00f502760038b3124ba309c5c083510126004416786f9187a4c3c04c86950cf6117c82c85dd134d0266281874b05e621140c087e70afe171a049c5f300ab011c0258a2916620f345ff8c3d00aa306404081f680ab05440258a2916620f3492e8bff187a015451185b70aad01560258a2916620f3492e8bff057e30f485190b7020a045c204809301320cb4385875f079a04b402a8a7a81332cc41e6925d12b61f0c27488f31276117c02e8ad8812714242cc8a91034a2a2202ac181037e06ec03b807d04022b641a281588097001c5c0809300961cbc5cf8b3106a6497461e8ad904b60b1c02a8099188d012e049895b187a012c5cf8199002a089c0d28007008e1bd40154093813a001c049409d800e011c09681f114f5024e61e8b3124ba2ffc2d3817f008e024c06f809d173d037e10b8c3d0b4e0f148db88330f9a1e6c0968a7b068a0fac1e888df03be060403b84b10b31024e61e8bff09d205fc2d3850f184e024c5cf83c51551024e61e8bff0b4e0272040c25b058617cc0bf404b97fe169c56c879f00aa1bb441f925d0cb6012c4e4405597021bec1e983c7074603841c885531e1606048e28c2680932b640248a2904b630640858207079e169441f81c3022603b43858c27002216c43af92a9217d01260248093173d0126024808100a9024e12d80491832169441f8ad907460f1c4148833101638ac04980df00221ecc25440df9832169441f88331c56256c23b80df1e0648742708095040a1b54613869502a5037e2d885b7203e309a049c25b188e093434c8ef521023cd4613845f0b62407c3d940498f3e2ffc60c85a5107e2b640248a2900fa0f3c0c64049809216dc61387b30b62) (ReplayFast.packedGroup 6 0x1b748f286db001a488c06980c90a564c4a17ac03d003a0bd417d422f8dda06340d181b906a213f42da8825108a08ba17ac6d90c12039c002840905ea1c0413942f585a20bd217dc03d03fa02549608abd200a3edc47b42f585ea063414c819285eb07c423182df0f921f940f6858485e706641588097002201d4201838485cb4b0408981df045a0be2158c1990561037e27d8524819f037c067409b8392043404d81c285c3117c83442dd8286040a05cc0b903090b6e148805e85b32dec9be4243803e090c13180fc85a724ec0a542d18b3a16840c641b1855206c4157805f004a4daa165c0891275050e3968142858b024c02f42c38d2a1cb434d8095055240aa03dc45700f50b062bc8518857f15e42e542b98af21212159c579090d00462ca80108563165c00842af8b320042155c46f00210aa623b8010854f11f4008419f833e0042152c47f00210a862398010853b1704008429b8b8600420d0c1a1002106660cc8010852b145400842938a2e0042148c50f002107e634781f882b70cc40ad428da5820b7208ec4cd02390a0628d803e82db05b414040d1883e03420eac12d03a90a1e2858974843b0b8c10e40658b4a0192142c59f118109fe2d287a684f7500431b4275a7d2255a131c25b04c609ce0fe809484c74b04077422d8c860b7404a4069807a007a030c68b0ef20674956822d11261a2400f895702ea00f407a85eb00d2010400881bb08ee01841f182a51e7a1dac13142719022096a137c70106f909b603d864924ca007a0a1c00502ea050c15641b7a27a02520d9c5a702bd026602e88910be20f448fb809480d30ab404c80050b3a1bec034801d007a05d40ce83d309d213ba069cacb0a5901a607a8069064605d204cc5b50d02406c04c819d1fda05c427e825b007a03d403484cb02e901a607a81d300d2001404c81b70e5a0ab404c81710b6a1bec23088450fce19bc0d9826e8133406c0ce807b0c924c74576801e80d316d444982cf01a6055c15680990df606ec387884510aa007c034806d05b906de7f685b50d021a6454786fb0559034e07782cf02ae0ab437d80d3002209ac2f8805d08be06dc422870f0b6a4ab2135c2cf097a00620dbc7e701a60044384899f037606dc0068171242a4ab20dbc7e70f96224c0698011059e03d49569073030206dc84183bf04ca1a8c37083df033a20b487280bc80ab1d2c38781bb0b6216d402a426980f62174324801e80df1bb40378c4c81a7034c12d42678e86436485d42638a1e4b9a130c16b08120b0212fc12d03090976815809483d704d41b841d3807e07ac03d825b15da074a12dc0e3003d095e0b483d3026504d61a98351026903be09680ee84ab04b4089425181d204542a9810a83cf057c1c481408183169c2a940b581820cfc05a404f83ce013a126c1e72785092e0f38334803f079c00f415783ce055a0e2c1e7038909260f3837a81f7079c07d417d83ce05f2037c1e700dd00260f38008847f079c637414983ce05220cdc1e7033504260f3810882c3079c0b0404583ce011205cc1e7017108260f3820881bb079c06e423783ce0a6a10ec1e70439082e0f3820a846b079c130403983ce00e2119c1e7064d02560f38094845f079c153422d83ce22c2115c1e70f51089e0f388648443079c3b7421b83ce20aa06bc1e701ad08660f387aa841f079c9e740e783ce039a106c1e705c904660f38118840f079c12d420583ce22820fdc1e7092106260f3818883ef079c77341f583ce1cc20f8c1e705a107b60f3930a83d7079c5fa41e583ce0b0a0efc1e7125107760f388e883b7079c43f41d583ce0e7a0e5c1e7180907260f38b6c8387079c5cb41bd83ce30920ddc1e7163506e60f38be68347079c5ae419d83ce2c2a0c9c1e717d906360f38bfa830b079c4ec417f83ce28420bbc1e713c105d60f38af082e3079c58a416983ce2d9a0afc1e714ed05660f3889882a7079c561414b83ce2b520a0c1e716f904ee0f38b90826f079c552413583ce2cfa099c1e7172904a60f388fa8243079c54d411f83ce27f208ac1e714a5044e0f38a68821b079c564410b83ce29b2081c1e7151503e60f38a3481eb079c4f640ef83ce2902074c1e7149903960f38a1a816f079c4fc40a383ce29aa028c1e7143101260f392a2800b213c0f38005000e028c0c94037800e00f49f78046800b079c028800701d22e8c56e83c7156a1e4c00f8245000a079c51683530dda310c16c870b10661e441b88b8510b60c8c024400583ce001c0c981e7170a079c6218007156a2b7402887930dda03a45d183c70316004402380051856154c01f803711f101460f38051000e2ad43768add01d22e8c1e380e5185604d437c80ef246e02dc78540ef83ce310c01f859d0b4e00444478c0281cb0144002c1e7170a1bec07480b7000e2ad43768add17460f1c01180051d5248dc01f8f0b01c216c4941920c80a3079c0038ab501f2079c0bd8103145a001c55a86ed01d22e8c56e80ef180601f4621804100a230ac22f80e5177e03d2077c1e7145a122c60a80ee8207079c16c40e983ce310c0f581e701d2005407cc2d90266216c0f38b8506a21bb456e923710463a7c1b8823b048a007c89e81ca81d3079c5c283510dda03e400a8133145a0b6456e8507004600142b681010e161e44072810506e2091400f80e91806)))) (q (q (ReplayFast.packedGroup 6 0x1722006c6dd1dc2141c05281f3028a0b64006895480eb14140bd4025804a0d847478229120a4dda02ac371025a0d44074404b812a01d40024047a7260c5415d8156805b20a482b87cd0476127418f80c6804f0b4c0c64019823e0444099401585de16240c3805080171a2c09d40018096002c013800701de020c34680830796000402580150032015400e80ab005a011a018c59f0dd624da016c1810bd61bac016400b803a083402380150bd6006402580550dd602ac0418001001606041e5802d815a00c422f81ed005a3e2a00ac01d002901d60fd88628097011c42e801d013d011e041801f0d22011c02583cb00ea006400081ed030200c41348054813f008c0694075816601d400f808300960f2c02386910dd2027c0d189210391027e0258047003a027a059c01d0282012c023809f8716034c1104075813e00fa025c0b300964914956404b808e012c00381ba8097012c0598075003a034c04f85030b66001c156932b0fb90246850889280eb007400a80750122224a069c8f9006502ce0258047003e00fc00381bb041e05c40ce8e930fa61fe495684e92659012e00e801504e2009c00380ee808f001c0258046813f007400a82d105ce01d2025c7c11d52009c00e8015114a02cc01f8083003e1a44374809f0bee0154000800b03020f2c3858823015a1e04402845f0cfa0aec1dc8ed70095027e3e08ea9004e007400a88a501662b4c01285f9013d02ce0cc80c9034a2b4a048d0a106b6066406481a501220f02057c69b012902b62cf923c813f00ac16b88f10cfa13644c4408d8d421bdc4318bf71249020e041801d010b0dcc0a54083803a052c00c85b5010600fc0a989650001020e00e8015029623241348aa70312169c03a80e3003e17ac0008181264a16d4990810d10de117c28380950ee609bc7c54075833203240d289ab25c501ae09680f880ab0154035809480ab1bdc02a406b803a00542f8806b000e05c2035c019044a16d401f801d002a054c34686ed079620cc715806b08be19dc34a870f0df605a2035c01d02a600fc00c82bd0fda089483981810001015611280190b6a00740a9803f0d1a1a6c003800b1fda0f2c547404d88be17d2013c0010302002c0038fed007e007400a80190156009c0a58141044a0af41e5868d0df60d4427e87ed104600c4406858b03da177422f867d005b0b5c1dc82d504e5009e00c85b5003a00540c0800b000e3fb401f802702d2054c37d82bd07961a343f68a8f20e61a5434d845f04b9009e00c85b5003a00540c88181015619bc3f487ed0faa212c15e85e5243a048401980951582085c1a483d113fd002e003801d002a00640b892ad001616d400082ad0302065437d866f0fda212c90e8055012a1a542f8827a8033066403a400b800e05c427e92ad0b6a0674274803f003a005415686fb10de253408380950fee117c2f88e2b0cee1a5402a4001803a00540d280ab000202a40058955001e009c016817b0ce22b4c32b8019013d00b600e8015001e02ac381816f0cae00ac3bd83f900d5009e007801d01561b84513806b0033107400c400b842e05ea000c01d002a046c0d28075015606b406981cf039a0414000845f215a002c052808301b2035415f82d1041a262401385f707fa0fdc059802d077a0f04339804d03da053c3a4813f006623e475b8fed03e2054c0b883cb1c7d01361d18537010a2d6404a815b0046039c09c90e90262324c6cd8ed11b2100b600e80ab002a046c06981cf000242b400580d500ea020c4c483fd0806029415f80d908be073408286dd07d600b48a6805b1efd00b61e882d103da19843a4813f006623e40a48225039613a4271400b834a002c04684f706c60132000c01d0156005408d80d3039a073c03a80ad057e029401683df239e0234319860d06c610d4143812b02aa00041f540ad803a005408d80ab01a607340e781a500ea02b404180db01b2035405780eb12320a2407b82c107f20ffc2b780b281d7007400a811b10be0ecc1e8820d039e01dc0d28075015603ac0b7c67102f503ae168802b0ef6195c21a86770e02188c31581ed080e0a8c15b840901d2057c0898eb909d246b425040af803a02ac00a811b01a6073c0e680ad01b20faa056c01d0156005408d80d300ea02f404684f7147e00b43708363144e07fc21a828709ea04ac0bc84ab0426059c20e8f4d03da384470c81d119c902ae00d801480eb03ac03a80a1015602b405788d3056103ae00e8015023603ac15382b1055e137c186411b9dfe0f041df86e127a903ae00e80150192069406981cf039a2c14513802b0782025c14980f10ce226a419d82af0066035433a8ab70a9203aa069c2110481032614a82a5055d012e00f80950d7a071c187401d803a096a014c2910052004200ec01d03320bcc132890b005205bc02584d7055e0a54149838480970bcc0cc8265121600a40b780bd09ee28fc0eb86e30dc20d8c1b083bf05fe0abc544860e80530a6c14e88d2803b00f4073802905f2003401e801d000a4214131804b08c6068c37d82e5012a178c117404b80520be4006801d007a16c4104800500964b7c04a404ba5820954025901b0449012e02582ef20a20b7a014c01d000a00f417a800d019209cc96084ed01ce07b412a84631c2a0ae415980d3017600a413e811a81a7136415c40c985ea) (q (ReplayFast.packedGroup 6 0x27421540c98c1e007a05ec005057615ac04a40af8df602f40578924818b08ec171828b036e037205ec6fb106624943cd86950d324e4c3bb8004813b06042d8801080ff154c032402b828217fc99a40218222037a00ac0c50d161c1400a81b9004216d4015840901ce2a62010c689003e1a040028feb0d16005403f8193019a0084344801f05b60954855922080ff1a2c00a81b9018a1c1427d85b700561024290827f0fa61adc83c402b8d0200143448feb003d00863458015019a0314344801f0d0200143828021032600ac83f869500c100ae34581930d02001438282a7029a01fc8ea802b02ae0186073802e80571a2c3408005059e002c020817f05fa073a010c015019a1a2400f8681000a07dc345829d0536008416782c9017a034c1b3802303360f8439b8032804312f412a4015819a1a2400f8681000a17ac0fb8021002a0aa483f867d01920274015829301fe017c37284df03c61c0421a401583ee1a2400f8681000a03346048061007a09d406280d5002a04cc00c8284802b1a2400f80cd007a031438280d901b61e8c3f685b50029036e0fb8689003e1a0400280cd1812018401e827501b6014412b87da81b7031406a80d909fa041a06cc0d503ee1a2400f8681000a03346048061007a03142f5870508be19f415d80d90f4641340c3858100a2080c54c40d981aa031438287fd1d9103561b980c480ab04b405c8054819b0334069c00700c103363468153018a1a040028689003e02140908351019a025489e8abd0476102437d83ef02ee000411981ef0025033634680c5041a1a0400280850e0a21cc437810d010316c42da808081971a2400f803d01750316003806101960d9c34080050d12007c38380bb04ea0a7c1058141258212f404a82bb018a30b2065c68d029500862f588c704a60b34010409d883a1bfc04e40c981920abc149802a818f17ac154816b036212cc17f8f8a808700fc0dc80ad0085030e0d482ae817f063407382ca81771a2c0c6403b9cda12ac01d84ec808b007402280a1014a096c00e81db04b208b40c240ab852e02fc00f828d012902a6376870b0f220152052c273227a096a050c1d3266a03941b9802e81170b3c1dd836106c6224400d80a10672022a050c2cf07760d8c1df8891014a4ddc1528a26806b000401a408d8d0e032a03ac00510721d7404a804b011a0bb45da40738dda208c74f83710476098201ac0a100e60d9c06b86ed03a6003401a868d057a20cc41187d91c563a7c0558075000a02ec02a83710d9e0d440548a8f0b6a050205dc23b048a007c0b5840905d644f404a921d0b6a089203ac0a100ea00d2055c035014201cc0558075000902ae1b380d703a61a3415e87d9001a196405580b38dda208c74f837100460d441aa835703ba05a407d81d503464a243ca84150816058a055c23b048a415c00f40358142003401a80b3015500d607680348167054c0a5808505090286039836701ae003410d8161014200140598389017102ce006824d0d1a0d9c0b086ed03a61bec0548a8f0b6a02aa056c1b9022205fa055c01304b502a634a869b012a096c6c585f120fe48ec9758400814301cc006824d06ce058410d80d703a61a6437688b90df620743fc868d124a0f441b986c3066e0fac10085da80eb01cc376836701ae074c45c88450d0220cc3f9809103fa01d404a40918da60d3c367826680eb074c03986ed06ce035c4118e9f06e2091400f823b227900d6002868100e60d9c06b86ed03a600340bb8153043601d404a85e302420d4437e896d1072208c43188c3011a2a3c492880710161d7474f8501030207a41eb837f23a60dc435984930c42088c0618035051d01d600680730436054c002868106ce035c0e980ce80e7001c039800d01ea035c03081031fda074c41c87fd255a0ab437d807500b6175203ac0611fda20a439288331c5608042e885b501220b0c03a893b033902460308ccd0e2101d60308fed0e5a0b0c107819d005a007a039c0d703a64ab4030800d1fda20e43fe817106e6471a038c28300090036006825a80b70dcc95640218612129c33e400d801a15b40bd400da11a05ec00681170a0a107c01080171301008600685050246141c7548c15022e107c0108c2f00b50086127825919ae2a2473a808f119201c405093e903be076c27882af000a01f40d784631a5900360068023006615b43ba860a801b0034000800d01e2141c0548505083e00849f4802b144e08e416b843102da09dc4534021801a02a403a80f1000a00842f78b5f00e201ca010c00d0152141420f81450ada01d40788507004201c451388830862157430f8483023a13640fd80e71c350086002800d0152141420f81230ada074c03a80f10a0e01cc010836117d20e14218855d01ae023c559809500ae0acc04880ad0156057407a40ad833a1bb404640ab88c601f469740918206057455340738a0a107c28388cb151201cc0ef81db055e118c04881ab1191024604886ed019902a607890f91f36467c093407581e222745af9086801b141c006805b886209ca006c50700ea108408780f1083e00ac36e8b5f001a3dfc754875700ea1084087841f01e22d7c0068f7f02ca00ac1188ee100b602ec0548d43056a085202dd05700ea1084087841f01e22d7c0068f7f194e1b742838907055e0afc283805b227a) (ReplayFast.packedGroup 6 0x92c32582270216057c07c88410d761192018c12d0366044a011c12d00060034128815e8043000c0068193031a068c2a9813a803b000c00681bb255a05d406082ac8033000c00681931552063200ac3cd0089004e00680930552078c15482c4802330840bd4009829616dc0864003800e002400880cd0022001c009800303761be40b88fed002a00fc95680010ffe16dc55480f5108a1c3c0da81970585004e004803500230024003822b000605d4081814302e23fb400a82ad05021bec1e98833124a1e6c68381568013000c0038262800700240108011002604dc1a28003023e00641b3821903a61bb400a80330ffe1c2c11d88450ebe493c03b81c104020fac1e891f7012a4b0412d400980220024009c01d06da004c00183cd00460d1412f40238026011400182cf02ae02dc37d81db00a20c1c8b3808b04760f441ef8711108a200c3e98389030a01b4135801f028e07e4872817e803b000c0e986ed002a1c2c3c88023003a01040a040238006074c37680150ffe2074009803100860b3c011803902ae1bec547892501020f44056808b09d244d43ef40238006074c37680150e161e44011804186a20102011c12d0086196400181d30dda005441187d510661f943ff8845002605a40748099068a117c8b392150045010e018800303a61bb400a870b0f221d7c414880b0ffe211400980050122011400181d3002e029411d8371022200e409680ab0df6028c15d90bb068a0f440fa8307070e0faa018c031000a000c0e986ed002a1c2c3c8882910161ffc4228013008a024477a81cb022201061b8823b014900c600181d30dda005441187d50ffe21140098659059e127c0ab874b151e072c07285b502220294011c23b0165004e010800303a61bb41b3801501ae052c01a90a7002500860118245003e08ec01882e3006a0f2c00181d30dda005415e87ff0fb221140208043000a011c0108ef52669008602382e3006200d4011823b048a007c00181d3057a1f641e586ed002a01040218111004210248978074808f0b8c0188035004608ec122801f0006074c15e87d907961bb400a804100860394088913d00e9010e00181d302d6102424b8e9301c9010600181d30dda005411281cb219a06da011c03105c600d41e5800303a61bb400a8023044a01440e582bd098a1ffc3f68e9f108a433477a874b012a001434a85f102d20d441b880412056117c71182a88083000c0e9801512da1f343bf83cb06ce087402186a31a260bda011c00305c600c401a804101ca13ec99a83cb03a61bb400a82bd0ffe008c3f188450df216dc4db806480830f2c00181d30dda044415e84c50fb23a7c9194031879600c4019c011000600640e986ed002a208c74f81ea806300441b3817d047600a689e827280130d9c0044011878a000c0e986ed002a0044419879b0ffe211499a81410df600a200ec003049900460bd80110dda000c0e98015078a20cc3cd87ff108a0d4c1d1801d02a6095c0ec80470009007600181d3003a0f143768015016e0f4c057401d8022000c0e986ed002a0f1438587911052202c1a9811106e20074002869927620314090401d86a60054088800303a60f14039825a802305443768015078a000c0e988330f361ffc4228011003a01fc072849f039200a61e981e1062a4e4c85d80bc803b014402081ca8023007400181d30dda00541e2870b0f2220e43ec88330f361ffc422836700aa08ec008803109d200a400f8243009e08f412380b901460564298830101e601e436684ff1e460c549aa869f030500a600181ab0dda000c0e98015078a0aec414880b20ae00cc002802911360a42019c2bb078a0e8c00181d30dda005482b804b00521c04197821e80630d9c0cd402985760f141d1800303a61bb400a91e700961c0489785e91f6e18ea008c3c506ce000c0e986ed002a1c2c3c88055047620cc3cd88291016236c01482bb13720604018887105220044157829b053a117c1548b2d000a0c2c33691e9094e177406440298006097c1e283670006074c37680150e161e4402a823b061201dc182834121ca04b43768015078a000c0e988390eba20cc3f283670172028c02c81bf030200a2018d393016d004e001836702a608d48e8810c8007004c001801d9116096a001c013003a00fc3768367002a04b4051815f022a008c1e2806300fe20cc42280030f3603a40c5809c8027000400986ed06ce00c4002812d001204d407482c701f100c6018803f020a004c3768367002a04b400480a701f203a410b903901c100c6009803106ce005401f80a90476415c07e403186ce08ac1e5808280271bb402f8013000a00cc0188153024a05a2019c013000a017c1a986ed06e6021416381408063017c00980050dda00c40a58125028100c612d86ed007e00041b3822b002609cc2f48015004600cc00288330f3620e43fe87d90baa16c40678105227a22b412786090812458c74980970136335c1b28ed68027017c01f86ed002a0d9c000822b10661e6c3ff884500620dcc0098047808e05a2018c0470281004e1b380010456096c00a80310025017e01f86ed002a0d9c000822b10721ff412d81ad02660a7c094837321de175401885b10b7208fc148805f08be021c00285eb05522522043c6ed0ffe207434c83690d86008c04340cd8002035a04ec2911e46))) (q (ReplayFast.packedGroup 5 0x2c3458003001a064c4bd81a2801f000400382630dda09cc071801f2582008a004c00f0025000613980070006003400081d30012098c00888a9002e005400c8025014a0b1411d833b1cbe3a54255801f03ca1024038402580061bb401284c704b50096001800d03da00040e9823b004a006c00f81e500e2081403d8f028037000c454800d08420c0c1c1803b0aea03443a84019800609cc0008009002222a400b8015000e098c17181d30746003422f8e6d00320fb42858053031e2d54150817302ce07b49ca8aed000a1bb400f81e5003620cc71f82470fe60bc200cc45f000609cc0008009002222a400b8015000a001c13181d3001a006415581ed005a131c00f91e90576110a016c0030002074c006823b004a39d448c801b2736426408b8574803700143768003003e07942f0882325f638fa00cc0031152289c00681a7096a029402b819f034202d44c087c0802f17c4167850c8023001c00482630002000c006827300224be434a8017079a028200bc011001209cc2f8805d25f21a5400d80030002001c13186ed03a6003424f80170002074c001800d151e24940f683d1054a289c82940178006003405d868b00c2064a008c0070012098c0028049002200560038009002a098a008c6ed0002074c41987f30ffe211438587910006003424f86990122005c54785b103da0b1402b81a1014a117c11d884706e2007c08291f31301002601a802d0002074c008820d000e035c01988390f9e0014001800d093e08340e98003001a006434c80a1151e16c40f68009058a01f417040358022039a019c01101ce00b4008820d000e000406b81d3006600647f58409004f009c0e98003001a2aa411b8930806700440008028804f009c99a402d8022000400380328023004436c826d00050046008825a8053074c003925d01ae09cc01680350052006201ac00724ba007c0a580bf266900a60e9800724ba035c139802d0006003401a80291552039201ac1d300060034554810c8053001c92e801f01120eb2008c273002200b4003800101ae074c001800d0bd22bb4014824f011e182492a84ed01ce10244f3806f003200040e98003001a1ffc41c8931108a1f3c11b849b08be00d400293e920fe24645138624806b000c00686991dea009c050402d800608345768206802300040e982730022000c006820702021a340b68085021a052c13c835e80231f040018011000e000401680338dda06d404784ed00dd00b60cd803301ae01ac0e98003001a00d40dd92ad01ea2104016872c806b074c3ff88450e161e04001800d03ce0424097802d02163bd4002403381ae007c07e8003001a) (q (ReplayFast.packedGroup 4 0x140dd81bd0392092437683c50b3a062c005868d0d1201a40864005801e000c006800903da127c1398007002a1bb41e28011000a05041e9842b1086211499a879d01963c8c9c987ff03020aec09e82d0800b16741b982990026001200ad2ad055a016c2ce88e680230004003822b001e000c00482730dda00440a0814b0d1a0f4c0158ab104d20632008c1350dda140c001800d03da127c2ce8011011a00141b980138b3a00bc026893c8023000c0068233010a0462007c003001a00240008273053e070c1b9859d005e24f434a8bc1038900260008273000e000c007822b0022005400482dd026a004c0e9800300120404376870b0f220014049800d00ce14b4082857506e2045c11d80c3098e117c00f8d0f048a03b200ac01103a60004003800f0456000c139820d09da039c047806f0e1600843c8801d026a009c2048067005202c489740118006024c00693130022004e210825a8023000c04f800f8006024c0008273000e00341318015001e08641e2931300220a7c0e1864f027608fc204802f0baa07143fc80130f96130200ac27303a6004412d92c10061004e049800d058a4e640f14011806e000a007c00104e6000c00781f70016004400481e48023000c049800d007a108417493e32736031c00d857505421d42005c0e70176) (ReplayFast.packedGroup 0 0x7000600340008009001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39473 : (runProg 6 (evenMask 217) (s39473,get4 s39473 0) p39473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h52 h56 h63 h64 h66 h91 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39473 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3775,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z758,(R Z4992 u100 100),Z758,Z758⟩,⟨(R u65 Z1701 65),(R Z5745 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2563 52),Z7795,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨Z287,Z4124,Z287,Z287⟩,⟨(R Z967 u91 91),(R Z5196 u100 100),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1919,Z6758,Z1919,Z1919⟩,(R u62 (R u56 Z2774 56) 62)⟩,⟨⟨(R u65 Z431 65),(R Z4416 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1114,(R Z5359 u100 100),Z1114,Z1114⟩,⟨(R u57 Z2093 57),(R Z6897 u44 44),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z3058 121)⟩,⟨⟨Z599,Z4763,Z599,Z599⟩,⟨(R u28 Z1347 28),(R (R Z5497 u91 91) u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2310,(R Z7283 u44 44),Z2310,Z2310⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z5034 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,Z5790,Z1755,Z1755⟩,Z2639⟩,⟨⟨(R u71 Z318 71),(R Z4196 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z987 28),(R Z5228 u112 112),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1950,Z6788,Z1950,Z1950⟩,(R u63 Z2836 63)⟩,⟨⟨Z479,(R Z4528 u112 112),Z479,Z479⟩,⟨(R u7 Z1149 7),Z5392,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2157 u44 44),Z6976,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3326⟩,⟨⟨Z644,(R (R Z4811 u91 91) u124 124),Z644,Z644⟩,⟨(R (R u28 Z1420 28) u32 32),(R Z5579 u124 124),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨(R u62 Z2356 62),Z7363,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3880,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z877,(R Z5086 u124 124),Z877,Z877⟩,⟨(R Z1813 u100 100),(R (R Z5845 u112 112) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u56 (R u52 Z2672 52) 56)⟩,⟨⟨(R u7 Z335 7),(R Z4286 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1046,Z5273,Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z6835 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u56 (R u52 Z2897 52) 56)⟩,⟨⟨Z520,(R Z4642 u124 124),Z520,Z520⟩,⟨(R u96 Z1210 96),(R (R Z5443 u91 91) u100 100),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2216,Z7063,Z2216,Z2216⟩,Z3422⟩,⟨⟨Z678,Z4878,Z678,Z678⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5676 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2438,(R Z7479 u44 44),Z2438,Z2438⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4024 u112 112),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R Z913 u66 66),(R Z5133 u100 100),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1874,Z6705,Z1874,Z1874⟩,Z2731⟩,⟨⟨(R u71 Z367 71),(R (R Z4344 u91 91) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1075,(R Z5316 u91 91),Z1075,Z1075⟩,⟨Z2030,Z6875,Z2030,Z2030⟩,(R u121 Z2962 121)⟩,⟨⟨(R u28 Z563 28),(R Z4703 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 Z1279 121),(R (R Z5466 u91 91) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2236,(R Z7198 u44 44),Z2236,Z2236⟩,Z3469⟩,⟨⟨(R u7 Z719 7),(R Z4935 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5710 u112 112),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u57 Z2512 57),(R Z7627 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3782,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z773,(R Z4998 u100 100),Z773,Z773⟩,⟨Z1712,Z5762,Z1712,Z1712⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7809,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R Z294 u66 66),(R Z4142 u100 100),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u28 Z972 28),Z5204,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1923,Z6763,Z1923,Z1923⟩,(R u62 (R u56 Z2783 56) 62)⟩,⟨⟨Z452,(R Z4484 u100 100),Z452,Z452⟩,⟨(R (R Z1127 u94 94) u118 118),Z5369,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),Z6905,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 Z3193 62)⟩,⟨⟨Z615,Z4776,Z615,Z615⟩,⟨(R u28 Z1396 28),(R (R Z5525 u100 100) u112 112),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2319 u61 61),Z7302,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z5045 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z5809 u124 124),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,Z2656⟩,⟨⟨(R u71 Z322 71),Z4224,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z997,(R Z5250 u100 100),Z997,Z997⟩,⟨Z1963,Z6801,Z1963,Z1963⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R Z488 u66 66),(R Z4548 u124 124),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u71 Z1165 71),(R Z5399 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z7011,Z2171,Z2171⟩,Z3352⟩,⟨⟨Z650,(R (R Z4842 u100 100) u112 112),Z650,Z650⟩,⟨Z1464,(R Z5655 u100 100),Z1464,Z1464⟩,⟨(R u62 Z2364 62),Z7369,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3884,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z887,(R Z5096 u91 91),Z887,Z887⟩,⟨Z1817,(R Z5864 u124 124),Z1817,Z1817⟩,(R u56 (R u52 Z2678 52) 56)⟩,⟨⟨(R u7 Z339 7),Z4300,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1053,(R Z5283 u124 124),Z1053,Z1053⟩,⟨(R u7 Z1996 7),Z6855,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2936 57)⟩,⟨⟨Z541,(R Z4660 u112 112),Z541,Z541⟩,⟨(R u96 Z1222 96),(R (R (R Z5447 u91 91) u100 100) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2221,(R Z7078 u44 44),Z2221,Z2221⟩,Z3428⟩,⟨⟨Z689,(R Z4892 u124 124),Z689,Z689⟩,⟨(R u62 Z1510 62),(R Z5683 u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7542 u44 44),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4043 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z924,(R Z5146 u124 124),Z924,Z924⟩,⟨Z1895,Z6725,Z1895,Z1895⟩,(R Z2741 u61 61)⟩,⟨⟨Z386,(R (R Z4361 u91 91) u124 124),Z386,Z386⟩,⟨Z1079,(R Z5321 u91 91),Z1079,Z1079⟩,⟨(R u56 Z2044 56),Z6884,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z577,(R Z4715 u124 124),Z577,Z577⟩,⟨(R u28 Z1291 28),(R Z5475 u91 91),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2240,Z7233,Z2240,Z2240⟩,Z3489⟩,⟨⟨(R u7 Z725 7),Z4944,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5717,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u121 Z2535 121),Z7686,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z787 96),(R Z5010 u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1726,(R Z5770 u112 112),Z1726,Z1726⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7827 u44 44),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z4166,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u52 Z977 52),(R Z5212 u91 91),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1928,Z6772,Z1928,Z1928⟩,(R u62 Z2790 62)⟩,⟨⟨Z459,(R Z4495 u100 100),Z459,Z459⟩,⟨(R u7 Z1135 7),Z5376,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z6920,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z628,(R Z4792 u112 112),Z628,Z628⟩,⟨(R u28 Z1403 28),(R Z5540 u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2336,Z7327,Z2336,Z2336⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R Z5061 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R (R Z5821 u112 112) u124 124),Z1788,Z1788⟩,(R Z2660 u116 116)⟩,⟨⟨(R u71 Z327 71),Z4240,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1017 u92 92),Z5258,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6811,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z493,Z4576,Z493,Z493⟩,⟨(R u71 Z1172 71),(R Z5406 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2186 u122 122),(R Z7027 u44 44),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3359⟩,⟨⟨Z654,(R Z4857 u124 124),Z654,Z654⟩,⟨(R Z1472 u61 61),(R (R Z5661 u100 100) u124 124),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2401,Z7385,Z2401,Z2401⟩,Z3620⟩⟩,⟨⟨⟨Z162,Z3976,Z162,Z162⟩,⟨Z895,Z5109,Z895,Z895⟩,⟨(R u52 Z1824 52),Z6245,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u56 (R u52 Z2683 52) 56)⟩,⟨⟨(R u7 Z343 7),(R Z4314 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1060,(R Z5292 u112 112),Z1060,Z1060⟩,⟨(R u71 Z2012 71),(R Z6859 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z546,(R (R Z4668 u112 112) u124 124),Z546,Z546⟩,⟨(R u57 Z1239 57),(R (R (R Z5452 u91 91) u100 100) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,(R Z7167 u44 44),Z2225,Z2225⟩,Z3445⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4905,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1553,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1553,Z1553⟩,⟨Z2463,(R Z7584 u44 44),Z2463,Z2463⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4064 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z941,Z5168,Z941,Z941⟩,⟨Z1900,Z6743,Z1900,Z1900⟩,Z2758⟩,⟨⟨(R u65 Z415 65),(R Z4376 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1088,(R Z5338 u124 124),Z1088,Z1088⟩,⟨(R (R Z2079 u100 100) u120 120),Z6888,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z585,(R Z4749 u124 124),Z585,Z585⟩,⟨Z1313,(R Z5482 u91 91),Z1313,Z1313⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z7261 u44 44),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3503⟩,⟨⟨(R u71 Z740 71),(R Z4956 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),Z5728,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),(R Z7727 u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z798 96),(R Z5019 u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1738,(R Z5777 u124 124),Z1738,Z1738⟩,⟨(R u52 Z2623 52),(R Z7843 u44 44),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4181 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z982,(R Z5218 u91 91),Z982,Z982⟩,⟨Z1937,Z6779,Z1937,Z1937⟩,(R u63 (R u56 Z2827 56) 63)⟩,⟨⟨Z472,(R (R Z4506 u100 100) u124 124),Z472,Z472⟩,⟨(R u7 Z1143 7),Z5384,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2131,Z6931,Z2131,Z2131⟩,Z3319⟩,⟨⟨Z635,(R (R Z4801 u91 91) u100 100),Z635,Z635⟩,⟨(R u28 Z1410 28),(R Z5564 u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7340,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z859,(R Z5076 u100 100),Z859,Z859⟩,⟨Z1802,(R Z5833 u124 124),Z1802,Z1802⟩,(R Z2664 u116 116)⟩,⟨⟨(R u71 Z331 71),(R Z4256 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5266 u124 124),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1981 7),Z6817,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u56 (R u52 Z2884 52) 56)⟩,⟨⟨Z514,(R Z4624 u112 112),Z514,Z514⟩,⟨(R u56 Z1195 56),(R (R Z5424 u91 91) u112 112),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2200,Z7048,Z2200,Z2200⟩,Z3385⟩,⟨⟨Z663,(R Z4869 u112 112),Z663,Z663⟩,⟨Z1490,(R (R Z5670 u100 100) u124 124),Z1490,Z1490⟩,⟨(R u63 Z2409 63),Z7396,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3644⟩⟩,⟨⟨⟨Z166,(R Z3992 u91 91),Z166,Z166⟩,⟨Z903,(R Z5129 u100 100),Z903,Z903⟩,⟨Z1831,Z6633,Z1831,Z1831⟩,Z2719⟩,⟨⟨(R u71 Z363 71),(R Z4332 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1070,(R Z5301 u124 124),Z1070,Z1070⟩,⟨(R u71 Z2019 71),Z6866,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u28 Z552 28),(R Z4687 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u57 Z1248 57),(R Z5458 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2232,Z7175,Z2232,Z2232⟩,Z3451⟩,⟨⟨(R u7 Z710 7),(R Z4919 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1572 63),(R Z5698 u100 100),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2478 u64 64),Z7613,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3713⟩⟩,⟨⟨⟨Z262,Z4108,Z262,Z262⟩,⟨Z947,Z5178,Z947,Z947⟩,⟨Z1908,Z6750,Z1908,Z1908⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u65 Z424 65),Z4408,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1102,(R Z5355 u100 100),Z1102,Z1102⟩,⟨Z2083,Z6893,Z2083,Z2083⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R Z595 u92 92),(R Z4756 u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5489 u91 91) u112 112),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2295,Z7273,Z2295,Z2295⟩,Z3519⟩,⟨⟨(R u71 Z748 71),(R (R Z4964 u91 91) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),(R Z5734 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z7781,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z762,(R Z4994 u100 100),Z762,Z762⟩,⟨(R u65 Z1703 65),(R Z5748 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2572 52),Z7798,(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨Z288,Z4128,Z288,Z288⟩,⟨(R Z968 u91 91),Z5197,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1920,Z6759,Z1920,Z1920⟩,(R u62 Z2777 62)⟩,⟨⟨Z436,(R Z4472 u100 100),Z436,Z436⟩,⟨(R Z1123 u94 94),(R (R Z5361 u100 100) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),Z6898,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R Z3069 u91 91) u124 124) u127 127)⟩,⟨⟨Z602,(R Z4766 u124 124),Z602,Z602⟩,⟨(R u28 Z1349 28),(R (R Z5501 u91 91) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2313,Z7286,Z2313,Z2313⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z5036 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z5794 u124 124),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,Z2651⟩,⟨⟨(R u71 Z319 71),(R Z4208 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u52 (R u28 Z988 28) 52),Z5229,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1951,(R Z6789 u44 44),Z1951,Z1951⟩,(R u63 Z2839 63)⟩,⟨⟨Z482,Z4532,Z482,Z482⟩,⟨(R u71 Z1158 71),Z5393,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2159 u44 44),Z6977,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3328⟩,⟨⟨Z646,(R Z4824 u124 124),Z646,Z646⟩,⟨Z1447,(R Z5582 u124 124),Z1447,Z1447⟩,⟨(R u62 Z2358 62),Z7365,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z879,(R (R Z5090 u91 91) u100 100),Z879,Z879⟩,⟨(R Z1814 u100 100),(R (R Z5848 u112 112) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u56 (R u52 Z2673 52) 56)⟩,⟨⟨(R u7 Z336 7),(R Z4288 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1049,(R Z5275 u124 124),Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z6849,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u56 Z2902 56) u64 64)⟩,⟨⟨Z523,(R Z4643 u124 124),Z523,Z523⟩,⟨(R u96 Z1213 96),(R (R Z5444 u91 91) u100 100),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2217,(R Z7064 u44 44),Z2217,Z2217⟩,Z3424⟩,⟨⟨Z679,(R Z4881 u124 124),Z679,Z679⟩,⟨(R Z1499 u125 125),(R (R Z5678 u100 100) u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2440,Z7482,Z2440,Z2440⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4028,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R Z914 u66 66),(R Z5134 u100 100),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1879,Z6713,Z1879,Z1879⟩,Z2735⟩,⟨⟨(R u71 Z368 71),(R Z4346 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1076,(R Z5317 u91 91),Z1076,Z1076⟩,⟨Z2035,Z6877,Z2035,Z2035⟩,(R u121 Z2963 121)⟩,⟨⟨Z573,(R Z4704 u124 124),Z573,Z573⟩,⟨(R u121 Z1280 121),(R Z5467 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2237,Z7199,Z2237,Z2237⟩,Z3470⟩,⟨⟨(R u7 Z720 7),(R Z4937 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1640 96),Z5711,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 Z2518 57),Z7659,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u32 32),(R (R Z5000 u100 100) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1717,Z5764,Z1717,Z1717⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7812 u44 44),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R Z295 u66 66),(R Z4144 u100 100),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z973,(R Z5206 u124 124),Z973,Z973⟩,⟨Z1924,Z6765,Z1924,Z1924⟩,(R u62 (R u56 Z2786 56) 62)⟩,⟨⟨Z453,(R (R Z4488 u100 100) u112 112),Z453,Z453⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5371 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),Z6909,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z620,(R Z4782 u124 124),Z620,Z620⟩,⟨(R u28 Z1397 28),(R Z5526 u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2320 u61 61),(R Z7303 u44 44),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3566⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3854,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u65 Z845 65),(R Z5049 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5812 u124 124),Z1765,Z1765⟩,Z2657⟩,⟨⟨(R u71 Z324 71),(R Z4228 u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z999,(R Z5252 u100 100),Z999,Z999⟩,⟨(R (R Z1971 u110 110) u118 118),Z6806,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R Z490 u66 66),(R Z4564 u112 112),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u71 Z1167 71),(R (R Z5401 u112 112) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z7017,Z2177,Z2177⟩,Z3353⟩,⟨⟨Z651,(R Z4843 u100 100),Z651,Z651⟩,⟨(R Z1469 u61 61),(R (R Z5656 u100 100) u112 112),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2365 62),(R Z7373 u44 44),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3610⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z891,(R Z5098 u91 91),Z891,Z891⟩,⟨Z1819,Z6029,Z1819,Z1819⟩,(R u56 (R u52 Z2679 52) 56)⟩,⟨⟨(R u7 Z340 7),(R Z4306 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1054,(R Z5285 u112 112),Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z6856,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z543 u91 91),(R (R Z4665 u112 112) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1225 96),(R (R Z5448 u91 91) u100 100),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2222,(R Z7141 u44 44),Z2222,Z2222⟩,Z3430⟩,⟨⟨(R Z699 u94 94),(R Z4896 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1518 62),(R (R Z5685 u100 100) u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7547,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4044 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z935,(R Z5155 u124 124),Z935,Z935⟩,⟨Z1897,Z6726,Z1897,Z1897⟩,(R Z2743 u61 61)⟩,⟨⟨Z387,(R (R Z4362 u91 91) u124 124),Z387,Z387⟩,⟨Z1081,(R (R Z5325 u91 91) u124 124),Z1081,Z1081⟩,⟨(R u56 Z2047 56),Z6885,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z579,(R Z4716 u124 124),Z579,Z579⟩,⟨(R u28 Z1299 28),(R Z5477 u91 91),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2241,(R Z7234 u44 44),Z2241,Z2241⟩,Z3498⟩,⟨⟨(R u71 Z733 71),(R Z4945 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5718 u112 112),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u121 Z2538 121),(R Z7708 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z790 96),Z5013,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1729,(R (R Z5772 u112 112) u124 124),Z1729,Z1729⟩,⟨Z2613,(R Z7833 u44 44),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z305 7),Z4168,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z978 28),(R Z5214 u91 91),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1930,Z6774,Z1930,Z1930⟩,(R u62 Z2792 62)⟩,⟨⟨Z467,(R Z4496 u100 100),Z467,Z467⟩,⟨(R u7 Z1137 7),Z5378,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),Z6923,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z629,Z4793,Z629,Z629⟩,⟨(R u28 Z1404 28),Z5545,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7328 u44 44),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),Z5062,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1789,Z5824,Z1789,Z1789⟩,(R Z2661 u116 116)⟩,⟨⟨(R u71 Z328 71),(R Z4246 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5260,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6812,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R Z2877 u127 127)⟩,⟨⟨Z499,(R Z4582 u124 124),Z499,Z499⟩,⟨(R u71 Z1174 71),(R Z5410 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7031 u44 44),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3376⟩,⟨⟨Z655,Z4862,Z655,Z655⟩,⟨Z1484,(R (R Z5665 u100 100) u112 112),Z1484,Z1484⟩,⟨Z2402,(R Z7388 u44 44),Z2402,Z2402⟩,Z3632⟩⟩,⟨⟨⟨Z163,Z3984,Z163,Z163⟩,⟨Z897,(R Z5113 u124 124),Z897,Z897⟩,⟨Z1825,Z6273,Z1825,Z1825⟩,(R u56 (R u52 Z2684 52) 56)⟩,⟨⟨(R u7 Z344 7),(R Z4316 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1062,(R Z5294 u112 112),Z1062,Z1062⟩,⟨(R u71 Z2013 71),Z6863,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2946 57)⟩,⟨⟨Z547,Z4676,Z547,Z547⟩,⟨(R u57 Z1242 57),(R Z5454 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,Z7171,Z2226,Z2226⟩,Z3446⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4909 u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u63 Z1566 63),(R Z5693 u100 100),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2469,Z7600,Z2469,Z2469⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4076 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z942,(R Z5170 u124 124),Z942,Z942⟩,⟨Z1902,(R Z6744 u44 44),Z1902,Z1902⟩,Z2761⟩,⟨⟨(R u65 Z418 65),Z4392,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1093,(R Z5352 u100 100),Z1093,Z1093⟩,⟨(R (R Z2080 u112 112) u120 120),Z6889,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u57 Z3021 57)⟩,⟨⟨Z587,Z4752,Z587,Z587⟩,⟨Z1322,(R Z5484 u91 91),Z1322,Z1322⟩,⟨(R (R Z2292 u100 100) u124 124),Z7266,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3505⟩,⟨⟨(R u71 Z742 71),(R Z4958 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R Z5730 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R Z7729 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z801 96),(R Z5027 u124 124),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1743,Z5779,Z1743,Z1743⟩,⟨Z2629,(R Z7845 u44 44),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z315 7),(R Z4182 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z984 28),(R (R Z5220 u91 91) u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1945,Z6784,Z1945,Z1945⟩,(R u63 (R u56 Z2830 56) 63)⟩,⟨⟨Z473,(R (R Z4507 u100 100) u124 124),Z473,Z473⟩,⟨(R u7 Z1145 7),(R Z5388 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z6937,Z2136,Z2136⟩,Z3321⟩,⟨⟨Z637,(R (R Z4806 u91 91) u112 112),Z637,Z637⟩,⟨(R u28 Z1414 28),(R Z5566 u112 112),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2347 u125 125),Z7348,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z864,Z5079,Z864,Z864⟩,⟨Z1803,(R Z5839 u112 112),Z1803,Z1803⟩,Z2665⟩,⟨⟨(R u71 Z332 71),(R Z4266 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1023,Z5269,Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z6824,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u56 (R u52 Z2885 52) 56)⟩,⟨⟨Z515,Z4628,Z515,Z515⟩,⟨(R u56 Z1198 56),(R Z5425 u91 91),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2207,(R Z7049 u44 44),Z2207,Z2207⟩,Z3386⟩,⟨⟨Z675,(R Z4874 u124 124),Z675,Z675⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5672 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u63 Z2411 63),(R Z7457 u44 44),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3645⟩⟩,⟨⟨⟨Z184,(R Z4002 u100 100),Z184,Z184⟩,⟨Z905,(R Z5130 u100 100),Z905,Z905⟩,⟨(R u52 Z1834 52),Z6653,(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2725⟩,⟨⟨(R u71 Z364 71),(R Z4336 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1072,(R Z5305 u124 124),Z1072,Z1072⟩,⟨(R u71 Z2021 71),Z6868,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u28 Z554 28),(R Z4688 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1268 121),(R Z5460 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2233,Z7177,Z2233,Z2233⟩,Z3452⟩,⟨⟨(R u7 Z713 7),(R Z4925 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1574 u32 32),(R (R Z5700 u100 100) u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7614 u44 44),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3715⟩⟩,⟨⟨⟨Z263,(R Z4114 u124 124),Z263,Z263⟩,⟨Z950,(R Z5181 u124 124),Z950,Z950⟩,⟨Z1909,Z6755,Z1909,Z1909⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u65 Z427 65),(R Z4413 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1103,(R (R Z5356 u100 100) u112 112),Z1103,Z1103⟩,⟨(R u57 Z2086 57),Z6894,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R Z596 u92 92),Z4758,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5490 u91 91) u112 112),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2296,(R Z7274 u44 44),Z2296,Z2296⟩,Z3521⟩,⟨⟨(R u71 Z749 71),Z4973,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R (R Z5736 u112 112) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,(R Z7787 u44 44),Z2556,Z2556⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z769,(R (R Z4995 u100 100) u112 112),Z769,Z769⟩,⟨(R u65 Z1704 65),(R Z5759 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2576 52),(R Z7799 u44 44),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z289,(R Z4132 u91 91),Z289,Z289⟩,⟨(R Z969 u91 91),Z5200,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1921,(R Z6760 u44 44),Z1921,Z1921⟩,(R u62 Z2780 62)⟩,⟨⟨Z440,(R Z4476 u100 100),Z440,Z440⟩,⟨(R (R Z1124 u94 94) u118 118),Z5363,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2102 57),Z6900,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u62 Z3191 62)⟩,⟨⟨Z605,(R Z4769 u91 91),Z605,Z605⟩,⟨Z1358,(R (R Z5504 u91 91) u124 124),Z1358,Z1358⟩,⟨(R Z2316 u61 61),(R Z7287 u44 44),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R Z5038 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1761 u66 66) u100 100),(R (R Z5800 u112 112) u124 124),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,Z2652⟩,⟨⟨(R u71 Z320 71),Z4216,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u52 Z989 52),(R Z5233 u124 124),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1954,Z6790,Z1954,Z1954⟩,Z2863⟩,⟨⟨Z485,Z4540,Z485,Z485⟩,⟨(R u71 Z1161 71),(R Z5395 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2161,(R Z6988 u44 44),Z2161,Z2161⟩,Z3335⟩,⟨⟨Z647,(R Z4839 u100 100),Z647,Z647⟩,⟨Z1455,(R Z5653 u100 100),Z1455,Z1455⟩,⟨(R u62 Z2360 62),(R Z7366 u44 44),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z882,(R Z5093 u91 91),Z882,Z882⟩,⟨(R Z1815 u100 100),(R Z5855 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u52 Z2674 52)⟩,⟨⟨(R u7 Z337 7),Z4290,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1050,Z5277,Z1050,Z1050⟩,⟨(R u7 Z1993 7),Z6851,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2933 57)⟩,⟨⟨Z526,(R Z4644 u124 124),Z526,Z526⟩,⟨(R u96 Z1219 96),(R (R Z5445 u91 91) u100 100),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2219,Z7073,Z2219,Z2219⟩,Z3425⟩,⟨⟨Z680,(R Z4883 u112 112),Z680,Z680⟩,⟨(R u62 Z1507 62),(R (R Z5680 u100 100) u112 112),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z7483 u44 44),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3665⟩⟩,⟨⟨⟨Z194,Z4036,Z194,Z194⟩,⟨(R Z915 u66 66),(R (R Z5136 u100 100) u124 124),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1893,Z6723,Z1893,Z1893⟩,Z2738⟩,⟨⟨(R u71 Z369 71),(R Z4348 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1077,(R Z5318 u91 91),Z1077,Z1077⟩,⟨Z2041,(R Z6878 u44 44),Z2041,Z2041⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z574,(R Z4713 u124 124),Z574,Z574⟩,⟨(R Z1282 u91 91),(R Z5469 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2238,Z7222,Z2238,Z2238⟩,Z3471⟩,⟨⟨(R u7 Z722 7),(R Z4940 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5713,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u57 Z2524 57),Z7675,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z783 u32 32),Z5006,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1723,(R Z5766 u124 124),Z1723,Z1723⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7823 u44 44),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R Z296 u66 66),(R Z4162 u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u28 Z975 28),(R (R Z5210 u91 91) u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1925,Z6770,Z1925,Z1925⟩,(R u62 (R u56 Z2787 56) 62)⟩,⟨⟨Z456,(R Z4490 u100 100),Z456,Z456⟩,⟨Z1129,Z5374,Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z6911,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u63 Z3231 63)⟩,⟨⟨Z621,(R Z4784 u91 91),Z621,Z621⟩,⟨(R u28 Z1398 28),(R (R Z5530 u100 100) u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2321 u61 61),Z7304,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z5052 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,(R Z5817 u112 112),Z1773,Z1773⟩,Z2658⟩,⟨⟨(R u71 Z325 71),Z4232,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1002,(R Z5254 u100 100),Z1002,Z1002⟩,⟨(R Z1972 u110 110),Z6807,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R Z2874 u120 120)⟩,⟨⟨(R Z491 u66 66),Z4568,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u71 Z1169 71),Z5403,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7022,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3355⟩,⟨⟨Z652,(R (R Z4847 u100 100) u124 124),Z652,Z652⟩,⟨(R Z1470 u61 61),(R Z5657 u100 100),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u62 Z2367 62),Z7378,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3611⟩⟩,⟨⟨⟨Z156,Z3886,Z156,Z156⟩,⟨Z892,(R (R Z5100 u91 91) u124 124),Z892,Z892⟩,⟨(R u52 Z1821 52),Z6081,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u52 Z2680 52)⟩,⟨⟨(R u7 Z341 7),(R Z4307 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1056,Z5288,Z1056,Z1056⟩,⟨(R u71 Z2007 71),Z6857,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z544 u91 91),(R (R Z4666 u112 112) u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1231 u120 120),(R (R Z5449 u91 91) u100 100),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2223,(R Z7159 u44 44),Z2223,Z2223⟩,Z3441⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4899 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u62 Z1519 62),(R (R Z5687 u100 100) u112 112),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7557 u44 44),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4056,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z938,(R Z5163 u124 124),Z938,Z938⟩,⟨Z1898,Z6731,Z1898,Z1898⟩,(R Z2744 u61 61)⟩,⟨⟨(R u1 Z389 1),(R (R Z4363 u91 91) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1082,(R Z5328 u100 100),Z1082,Z1082⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6886,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z581,(R Z4739 u100 100),Z581,Z581⟩,⟨(R u28 Z1300 28),(R (R Z5479 u91 91) u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2272,Z7258,Z2272,Z2272⟩,Z3500⟩,⟨⟨(R u71 Z736 71),(R Z4950 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,(R Z5723 u124 124),Z1659,Z1659⟩,⟨(R u121 Z2541 121),(R Z7714 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3808,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z795,(R Z5014 u112 112),Z795,Z795⟩,⟨Z1730,Z5774,Z1730,Z1730⟩,⟨(R u52 Z2619 52),Z7834,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z306 7),Z4170,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u52 (R u28 Z979 28) 52),(R (R Z5215 u91 91) u112 112),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨Z1931,(R Z6775 u44 44),Z1931,Z1931⟩,Z2825⟩,⟨⟨Z469,(R Z4500 u100 100),Z469,Z469⟩,⟨(R u7 Z1139 7),(R Z5380 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z6927,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z631,(R Z4797 u124 124),Z631,Z631⟩,⟨(R u28 Z1408 28),(R Z5549 u124 124),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7334,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R Z5071 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,(R Z5826 u124 124),Z1790,Z1790⟩,(R Z2662 u116 116)⟩,⟨⟨(R u71 Z329 71),(R Z4247 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5261 u112 112),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6813,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u56 (R u52 Z2879 52) 56)⟩,⟨⟨Z500,(R Z4583 u124 124),Z500,Z500⟩,⟨(R u71 Z1175 71),(R Z5413 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7038,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3382⟩,⟨⟨Z657,(R Z4866 u124 124),Z657,Z657⟩,⟨Z1485,(R Z5666 u100 100),Z1485,Z1485⟩,⟨(R u63 Z2404 63),Z7391,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3635⟩⟩,⟨⟨⟨Z164,Z3988,Z164,Z164⟩,⟨Z899,(R Z5127 u100 100),Z899,Z899⟩,⟨(R u52 Z1828 52),Z6329,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u56 (R u52 Z2685 52) 56)⟩,⟨⟨(R u71 Z361 71),(R (R Z4322 u91 91) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1064,(R (R Z5296 u112 112) u124 124),Z1064,Z1064⟩,⟨(R u71 Z2016 71),Z6864,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u28 Z549 28),Z4680,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u57 Z1244 57),(R Z5456 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2228,Z7173,Z2228,Z2228⟩,Z3447⟩,⟨⟨Z705,Z4910,Z705,Z705⟩,⟨(R u63 Z1569 63),(R Z5694 u100 100),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z7601 u44 44),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4092,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z943,(R Z5174 u112 112),Z943,Z943⟩,⟨Z1903,Z6748,Z1903,Z1903⟩,Z2764⟩,⟨⟨(R u65 Z421 65),(R Z4396 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1098,(R Z5353 u100 100),Z1098,Z1098⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6890,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,(R u57 Z3022 57)⟩,⟨⟨Z590,(R Z4753 u91 91),Z590,Z590⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5486 u91 91) u124 124),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z7267,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3506⟩,⟨⟨(R u71 Z745 71),(R (R Z4959 u91 91) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R Z5732 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z7771,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z806 u112 112),(R Z5029 u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1744,(R Z5781 u124 124),Z1744,Z1744⟩,⟨Z2632,Z7847,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z316 7),(R Z4184 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u52 (R u28 Z985 28) 52),(R Z5223 u100 100),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z1948,Z6785,Z1948,Z1948⟩,(R u63 (R u56 Z2833 56) 63)⟩,⟨⟨Z476,(R (R Z4508 u100 100) u124 124),Z476,Z476⟩,⟨(R u7 Z1146 7),(R Z5390 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,Z6941,Z2145,Z2145⟩,Z3322⟩,⟨⟨Z638,(R Z4807 u91 91),Z638,Z638⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5570 u112 112) u124 124),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u62 Z2351 62),(R Z7349 u44 44),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,Z5080,Z873,Z873⟩,⟨Z1805,(R (R Z5841 u112 112) u124 124),Z1805,Z1805⟩,(R u56 (R u52 Z2667 52) 56)⟩,⟨⟨(R u71 Z333 71),(R Z4268 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1032,(R Z5270 u112 112),Z1032,Z1032⟩,⟨(R u7 Z1986 7),(R Z6825 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u56 Z2888 56)⟩,⟨⟨Z518,Z4630,Z518,Z518⟩,⟨(R Z1203 u32 32),(R Z5427 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2210 u44 44),Z7056,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3388⟩,⟨⟨Z676,(R Z4876 u112 112),Z676,Z676⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5673 u100 100) u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u63 Z2413 63),Z7469,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3647⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4012,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z908,(R (R Z5131 u100 100) u112 112),Z908,Z908⟩,⟨(R u52 Z1837 52),Z6677,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2726⟩,⟨⟨(R u71 Z365 71),(R Z4340 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1073,(R Z5308 u124 124),Z1073,Z1073⟩,⟨(R u71 Z2022 71),Z6869,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u28 Z558 28),Z4696,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1270 121),(R (R Z5462 u91 91) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2234,Z7190,Z2234,Z2234⟩,Z3456⟩,⟨⟨(R u7 Z714 7),Z4929,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1581 96),(R (R Z5703 u100 100) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2507,(R Z7623 u44 44),Z2507,Z2507⟩,Z3716⟩⟩,⟨⟨⟨Z267,(R Z4115 u124 124),Z267,Z267⟩,⟨(R Z964 u91 91),(R Z5185 u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1911,Z6756,Z1911,Z1911⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u65 Z428 65),(R Z4414 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1105,(R Z5357 u100 100),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z6895,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z597 u92 92),Z4759,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1342 28),(R (R (R Z5492 u91 91) u112 112) u124 124),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2300,Z7277,Z2300,Z2300⟩,Z3522⟩,⟨⟨(R u71 Z751 71),(R Z4977 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),Z5738,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z7790,Z2560,Z2560⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z771,(R Z4996 u100 100),Z771,Z771⟩,⟨Z1706,(R Z5761 u112 112),Z1706,Z1706⟩,⟨Z2585,(R Z7808 u44 44),Z2585,Z2585⟩⟩,⟨⟨Z293,Z4134,Z293,Z293⟩,⟨Z970,Z5202,Z970,Z970⟩,⟨Z1922,Z6761,Z1922,Z1922⟩,(R u62 Z2781 62)⟩,⟨⟨Z450,(R Z4481 u100 100),Z450,Z450⟩,⟨(R (R Z1126 u94 94) u118 118),Z5365,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2112 121),Z6901,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 Z3192 62)⟩,⟨⟨Z609,(R Z4772 u100 100),Z609,Z609⟩,⟨Z1367,(R Z5521 u100 100),Z1367,Z1367⟩,⟨(R Z2318 u61 61),Z7298,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R (R Z5040 u112 112) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z5805 u124 124),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,Z2655⟩,⟨⟨(R u71 Z321 71),Z4220,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u52 (R u28 Z990 28) 52),(R Z5247 u100 100),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1957,Z6793,Z1957,Z1957⟩,Z2864⟩,⟨⟨(R Z487 u66 66),(R Z4547 u124 124),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u71 Z1163 71),(R Z5397 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2162 u44 44),(R Z7005 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3351⟩,⟨⟨Z649,(R Z4840 u100 100),Z649,Z649⟩,⟨Z1461,(R Z5654 u100 100),Z1461,Z1461⟩,⟨(R u62 Z2362 62),Z7367,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z884,(R (R Z5095 u91 91) u112 112),Z884,Z884⟩,⟨(R Z1816 u100 100),(R Z5858 u124 124),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u56 (R u52 Z2677 52) 56)⟩,⟨⟨(R u7 Z338 7),Z4292,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1051,Z5279,Z1051,Z1051⟩,⟨(R u7 Z1995 7),(R Z6852 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2935 57)⟩,⟨⟨(R Z540 u91 91),(R Z4650 u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1220,(R (R Z5446 u91 91) u100 100),Z1220,Z1220⟩,⟨Z2220,Z7077,Z2220,Z2220⟩,Z3427⟩,⟨⟨Z683,(R (R Z4887 u112 112) u124 124),Z683,Z683⟩,⟨(R u62 Z1509 62),(R Z5681 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2449 u112 112),Z7534,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4042 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z916 u66 66),(R Z5141 u112 112),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1894,Z6724,Z1894,Z1894⟩,(R Z2740 u61 61)⟩,⟨⟨(R u71 Z370 71),(R Z4356 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1078,(R (R Z5320 u91 91) u112 112),Z1078,Z1078⟩,⟨(R u56 Z2042 56),(R Z6880 u44 44),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z576,(R Z4714 u124 124),Z576,Z576⟩,⟨Z1288,(R (R Z5471 u91 91) u124 124),Z1288,Z1288⟩,⟨Z2239,(R Z7223 u44 44),Z2239,Z2239⟩,Z3472⟩,⟨⟨(R u7 Z723 7),Z4942,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5715 u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u57 Z2525 57),Z7679,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z785,Z5008,Z785,Z785⟩,⟨Z1724,(R Z5768 u112 112),Z1724,Z1724⟩,⟨(R (R Z2611 u118 118) u122 122),Z7826,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R Z298 u66 66),(R Z4164 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z976,(R Z5211 u91 91),Z976,Z976⟩,⟨Z1927,Z6771,Z1927,Z1927⟩,(R u62 Z2789 62)⟩,⟨⟨Z458,(R Z4492 u100 100),Z458,Z458⟩,⟨(R u7 Z1132 7),(R Z5375 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),Z6912,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z625,(R Z4787 u100 100),Z625,Z625⟩,⟨(R u28 Z1402 28),Z5536,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2332,(R Z7316 u44 44),Z2332,Z2332⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),Z5057,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R Z5819 u112 112),Z1787,Z1787⟩,Z2659⟩,⟨⟨(R u71 Z326 71),Z4238,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1008,(R (R Z5256 u100 100) u124 124),Z1008,Z1008⟩,⟨(R Z1973 u118 118),Z6809,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R Z492 u66 66),Z4574,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u71 Z1171 71),Z5404,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7023 u44 44),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3357⟩,⟨⟨Z653,Z4851,Z653,Z653⟩,⟨(R Z1471 u61 61),(R Z5659 u100 100),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u62 Z2368 62),(R Z7379 u44 44),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3613⟩⟩,⟨⟨⟨Z161,(R Z3927 u100 100),Z161,Z161⟩,⟨Z894,(R Z5103 u100 100),Z894,Z894⟩,⟨Z1822,Z6213,Z1822,Z1822⟩,(R u52 Z2682 52)⟩,⟨⟨(R u7 Z342 7),(R Z4308 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1058,(R Z5290 u124 124),Z1058,Z1058⟩,⟨(R u71 Z2010 71),Z6858,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z545 u91 91),(R (R Z4667 u112 112) u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1235,(R (R Z5450 u91 91) u100 100),Z1235,Z1235⟩,⟨Z2224,(R Z7163 u44 44),Z2224,Z2224⟩,Z3443⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4904,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u62 Z1520 62),(R (R Z5689 u100 100) u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2453 u127 127),Z7583,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4060,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z940,Z5167,Z940,Z940⟩,⟨Z1899,Z6733,Z1899,Z1899⟩,Z2757⟩,⟨⟨(R u1 Z398 1),(R (R Z4364 u91 91) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1084,(R Z5333 u112 112),Z1084,Z1084⟩,⟨(R (R Z2078 u100 100) u112 112),Z6887,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3018⟩,⟨⟨Z583,Z4745,Z583,Z583⟩,⟨(R u28 Z1302 28),(R (R Z5481 u91 91) u112 112),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z7260,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3501⟩,⟨⟨(R u71 Z739 71),(R (R Z4954 u91 91) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),(R Z5725 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R Z7723 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3809,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z796 96),Z5017,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1735,Z5775,Z1735,Z1735⟩,⟨(R u52 Z2620 52),Z7841,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z309 7),Z4176,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u52 Z980 52),(R Z5216 u91 91),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1936,Z6778,Z1936,Z1936⟩,(R u56 Z2826 56)⟩,⟨⟨Z470,(R (R Z4505 u100 100) u124 124),Z470,Z470⟩,⟨(R u7 Z1141 7),Z5382,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),(R Z6928 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3318⟩,⟨⟨Z632,(R Z4799 u91 91),Z632,Z632⟩,⟨(R u28 Z1409 28),(R Z5557 u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7339 u44 44),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R Z5073 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R Z5830 u124 124),Z1791,Z1791⟩,(R Z2663 u116 116)⟩,⟨⟨(R u71 Z330 71),(R Z4248 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5264,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1977,(R Z6814 u44 44),Z1977,Z1977⟩,(R u56 Z2881 56)⟩,⟨⟨Z503,(R Z4584 u124 124),Z503,Z503⟩,⟨Z1182,(R (R Z5419 u91 91) u100 100),Z1182,Z1182⟩,⟨Z2189,Z7041,Z2189,Z2189⟩,Z3384⟩,⟨⟨Z660,Z4868,Z660,Z660⟩,⟨Z1487,(R Z5668 u100 100),Z1487,Z1487⟩,⟨(R u63 Z2407 63),(R Z7392 u44 44),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3642⟩⟩,⟨⟨⟨Z165,(R Z3990 u91 91),Z165,Z165⟩,⟨Z901,(R Z5128 u100 100),Z901,Z901⟩,⟨(R u52 Z1830 52),Z6581,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u52 Z2686 52)⟩,⟨⟨(R u71 Z362 71),(R (R Z4324 u91 91) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1067,Z5299,Z1067,Z1067⟩,⟨(R u71 Z2018 71),(R Z6865 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z551,(R Z4686 u124 124),Z551,Z551⟩,⟨(R u57 Z1245 57),(R (R Z5457 u91 91) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2230,Z7174,Z2230,Z2230⟩,Z3449⟩,⟨⟨(R u7 Z707 7),(R Z4914 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1571 63),(R (R Z5696 u100 100) u124 124),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7608 u44 44),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3712⟩⟩,⟨⟨⟨Z247,(R Z4096 u112 112),Z247,Z247⟩,⟨Z944,(R (R Z5176 u112 112) u124 124),Z944,Z944⟩,⟨Z1905,Z6749,Z1905,Z1905⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u65 Z422 65),Z4398,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1101,(R Z5354 u100 100),Z1101,Z1101⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6892,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R Z593 u92 92),Z4754,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5488 u91 91) u112 112),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z7268 u44 44),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3517⟩,⟨⟨(R u71 Z746 71),(R Z4962 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R Z5733 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),(R Z7778 u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,Z5031,Z811,Z811⟩,⟨Z1746,(R Z5784 u124 124),Z1746,Z1746⟩,Z2633⟩,⟨⟨(R u7 Z317 7),Z4192,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u52 Z986 52),Z5225,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1949,Z6786,Z1949,Z1949⟩,(R u63 (R u56 Z2834 56) 63)⟩,⟨⟨Z478,Z4524,Z478,Z478⟩,⟨(R u7 Z1148 7),Z5391,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2154,Z6974,Z2154,Z2154⟩,Z3323⟩,⟨⟨Z641,(R Z4809 u91 91),Z641,Z641⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5575 u124 124),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u62 Z2354 62),Z7362,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z875,Z5082,Z875,Z875⟩,⟨Z1808,(R Z5843 u112 112),Z1808,Z1808⟩,(R u56 (R u52 Z2671 52) 56)⟩,⟨⟨Z334,Z4284,Z334,Z334⟩,⟨Z1044,Z5271,Z1044,Z1044⟩,⟨(R u7 Z1987 7),Z6834,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u56 (R u52 Z2890 52) 56)⟩,⟨⟨Z519,Z4636,Z519,Z519⟩,⟨Z1209,(R (R Z5429 u91 91) u124 124),Z1209,Z1209⟩,⟨(R Z2212 u44 44),Z7059,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3390⟩,⟨⟨Z677,Z4877,Z677,Z677⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5674 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2423,(R Z7470 u44 44),Z2423,Z2423⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4020,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R Z911 u66 66),(R Z5132 u100 100),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1871,Z6685,Z1871,Z1871⟩,Z2729⟩,⟨⟨(R u71 Z366 71),(R (R Z4342 u91 91) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1074,(R (R Z5315 u91 91) u100 100),Z1074,Z1074⟩,⟨(R u71 Z2023 71),(R Z6874 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u28 Z560 28),(R Z4701 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1271 121),(R Z5465 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,Z7197,Z2235,Z2235⟩,Z3458⟩,⟨⟨(R u7 Z716 7),Z4933,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1582 96),Z5709,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 Z2509 57),Z7626,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3718⟩⟩,⟨⟨⟨Z269,(R Z4116 u124 124),Z269,Z269⟩,⟨Z966,(R Z5188 u124 124),Z966,Z966⟩,⟨Z1914,Z6757,Z1914,Z1914⟩,(R Z2771 u125 125)⟩,⟨⟨(R u65 Z430 65),(R Z4415 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1108,(R Z5358 u100 100),Z1108,Z1108⟩,⟨(R u57 Z2091 57),Z6896,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z598 u92 92),(R Z4761 u112 112),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1346 28),(R Z5495 u91 91),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2304,Z7278,Z2304,Z2304⟩,Z3531⟩,⟨⟨Z754,(R Z4991 u100 100),Z754,Z754⟩,⟨(R u65 Z1700 65),(R Z5741 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2561 52),(R Z7791 u44 44),(R u52 Z2561 52),(R u52 Z2561 52)⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39473 ok39473)
