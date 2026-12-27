import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s28437 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 57349) (lf 57349)) (node (lf 2885984291) (lf 8855401011470265925660) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 1103490771766001706) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 56631493189671) (lf 7453178242589612261398) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155211) (lf 1116978477548142603) (lf 1155211) (lf 1155211)) (node (lf 58827831861283) (lf 8855392017465150701620) (lf 58827831861283) (lf 58827831861283)) (node (lf 129207314800843) (lf 6789122469836043321352) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 7674755346455666966554) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1543675923) (lf 918836587893719098) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 9150539925943575281722) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027399313) (lf 7674512144379207122956) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 7453313361573549899818) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 1117010364661170262) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155389082) (lf 8855419056655101018196) (lf 104466155389082) (lf 104466155389082)) (node (lf 8120901705) (lf 6789077440436839301140) (lf 8120901705) (lf 8120901705)) (lf 3244321))) (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (node (lf 3557138469) (lf 1080958476085542956) (lf 3557138469) (lf 3557138469)) (node (lf 8486466154191170060422) (lf 7231754255613330292744) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843877) (lf 6789149499130388987926) (lf 843877) (lf 843877))) (node (node (lf 112711552966797) (lf 1035922479140667403) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 900822184887795766) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 7305658325498614562824) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943847) (lf 7674755349754201849888) (lf 16040943847) (lf 16040943847))) (node (node (lf 5704687637) (lf 954873077803057163) (lf 5704687637) (lf 5704687637)) (node (lf 12550824083) (lf 7896161336625625464904) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 6125012663782550487052) (lf 14430134467) (lf 14430134467)) (node (lf 991289) (lf 7674755358550294872112) (lf 991289) (lf 991289))) (node (node (lf 8043618171440365453450) (lf 1117018061242564708) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819308721) (lf 9150621006130030886998) (lf 12819308721) (lf 12819308721)) (node (lf 120410684874907) (lf 7969687075554907602964) (lf 120410684874907) (lf 120410684874907)) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631049348) (lf 8855401020266358947884) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5973286981) (lf 7674512142180183867400) (lf 5973286981) (lf 5973286981)) (node (lf 991305) (lf 7453367393773962166294) (lf 991305) (lf 991305))) (node (node (lf 1433739) (lf 954862086377865268) (lf 1433739) (lf 1433739)) (node (lf 1062946280693907620) (lf 1117004865827602486) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465227) (lf 7453313342881852227592) (lf 5436465227) (lf 5436465227)) (node (lf 7583965233) (lf 7453340379872779288612) (lf 7583965233) (lf 7583965233))) (node (node (lf 5838921751) (lf 1080973871060746312) (lf 5838921751) (lf 5838921751)) (node (lf 34638441930791) (lf 8855419050058031251528) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098997070630109332) (lf 7453205258689818394636) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227907) (lf 7969903271426765963326) (lf 3227907) (lf 3227907))) (node (node (lf 720662262378037388) (lf 8855211860285916020764) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 1103464381204840456) (lf 15235326147) (lf 15235326147)) (node (lf 14497218720) (lf 6494001592850987663380) (lf 14497218720) (lf 14497218720)) (lf 3244351))) (node (node (node (lf 1368199) (lf 900805696709787676) (lf 1368199) (lf 1368199)) (node (lf 401447) (lf 9150422829054728552500) (lf 401447) (lf 401447)) (node (lf 119311039013001) (lf 7969669054559328321544) (lf 119311039013001) (lf 119311039013001)) (node (lf 1071986469458690218) (lf 7453223280784909303834) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 5435957257) (lf 109960491499574) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 1080990361923141686) (lf 11879702695) (lf 11879702695)) (node (lf 62127843418185) (lf 909801897828368392) (lf 62127843418185) (lf 62127843418185)) (node (lf 1666396739890462770) (lf 8781478932684030279718) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214764553) (lf 981901276328181844) (lf 2214764553) (lf 2214764553)) (node (lf 466997) (lf 8855401037858544992332) (lf 466997) (lf 466997)) (node (lf 1108004270019068102) (lf 7453250294686092181516) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3227927)) (node (node (lf 10805829783) (lf 7822320292945868685340) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289283) (lf 1103492969312894996) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806341) (lf 7969849205141493235732) (lf 6778806341) (lf 6778806341)) (lf 3342667)))) (node (node (node (node (lf 286731) (lf 3490139) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 9150566931048665137180) (lf 11208532131) (lf 11208532131)) (node (lf 56630151012419) (lf 1103492971191943216) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805726941383) (lf 6125039690877872898070) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155085) (lf 837764098019508268) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 8412697181293080428596) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058123378647646346) (lf 7969714090555602108424) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110620845065368920025317422) (lf 7969732118148251156512) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403094675) (lf 1026922978950807610) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 9150566947541339553850) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 5682272791614206427148) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 7674755355251759988778) (lf 7986798679) (lf 7986798679))) (node (node (lf 87421711769747) (lf 1080983764853276683) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576148527) (lf 9150611997831264501844) (lf 34638576148527) (lf 34638576148527)) (node (lf 136903762043093) (lf 7453160227091591118868) (lf 136903762043093) (lf 136903762043093)) (lf 3162411))) (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 7822320301741961707564) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453701) (lf 5534689829625983565832) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121016393) (lf 6789167513528898502678) (lf 8121016393) (lf 8121016393))) (node (node (lf 7527046286980976582794) (lf 1080958477897957420) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1351104630041640972) (lf 918844280247222326) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713566560397) (lf 6494019600652427411464) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 7305658340891777351716) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136283283) (lf 963880280748900424) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387139475112869908) (lf 8634031099575349706824) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 8043744303020015894674) (lf 7010456379322219577356) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905573990584) (lf 7969849224932702535736) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 18143888236557) (lf 1117019160485757030) (lf 18143888236557) (lf 18143888236557)) (node (lf 12752191664) (lf 9150612001129799385178) (lf 12752191664) (lf 12752191664)) (node (lf 120410617757850) (lf 6493974571253223391252) (lf 120410617757850) (lf 120410617757850)) (lf 3506485))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 9150611975841031946284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 5682272789415183171592) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630363545429098570) (lf 6272613645666841002010) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695879) (lf 981883684142137396) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 1080980466318344246) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 7453340364479616499720) (lf 5302214727) (lf 5302214727)) (node (lf 132507191877809) (lf 7010528451209908797478) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117657878806662) (lf 981896878281670732) (lf 117657878806662) (lf 117657878806662)) (node (lf 93694038668630720082395158) (lf 8855464086054305038408) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52232775721031) (lf 6493992581253686394892) (lf 52232775721031) (lf 52232775721031)) (node (lf 3547567) (lf 8781541999571487998020) (lf 3547567) (lf 3547567))) (node (node (lf 87971467526284) (lf 8412526031313100505116) (lf 87971467526284) (lf 87971467526284)) (node (lf 14161633475) (lf 1103490769484300296) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 6494019607249497178132) (lf 7181492323) (lf 7181492323)) (lf 3547567))) (node (node (node (lf 598025) (lf 963856091493089308) (lf 598025) (lf 598025)) (node (lf 3288637449) (lf 8043681235024925491252) (lf 3288637449) (lf 3288637449)) (node (lf 972891882211819656) (lf 6051225685288554807304) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16175177963) (lf 747682206847385626) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731940489) (lf 119856096297014) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 1117024657037197366) (lf 12819226795) (lf 12819226795)) (node (lf 12396716465226540187664) (lf 5534689831825006821388) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007219) (lf 7453367402570055188518) (lf 2007219) (lf 2007219))) (node (node (lf 5972860937) (lf 1080980467862077524) (lf 5972860937) (lf 5972860937)) (node (lf 16644513972) (lf 9150611993433217990732) (lf 16644513972) (lf 16644513972)) (node (lf 1108004270018969750) (lf 7453277316283856453644) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3522841)) (node (node (lf 12819095703) (lf 8486403079600620503068) (lf 12819095703) (lf 12819095703)) (node (lf 125907840344261) (lf 1103472078994309146) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307497435301) (lf 7674737328758622568468) (lf 130307497435301) (lf 130307497435301)) (lf 3490125)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 8855473069064303984668) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 5460866824533992112136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846502) (lf 7453205264187376533526) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 80999653353768227677749252) (lf 918828887084204043) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 8855464075059188760628) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 6789140484234552836104) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194347) (lf 7453232291282698944544) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 1080966172666970123) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 9150620990736868098106) (lf 3691421747) (lf 3691421747)) (node (lf 5839151171) (lf 6272568601973985820684) (lf 5839151171) (lf 5839151171)) (node (lf 16712130791) (lf 7969822198936891752496) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407060603027) (lf 1035953265466703883) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732412989545260630046) (lf 9150639019429028773972) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16711885013) (lf 6051225691885624573972) (lf 16711885013) (lf 16711885013)) (lf 3309867))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 8633977040986658373676) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852103) (lf 6124985639985762959368) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584129097) (lf 7231952421693516349462) (lf 7584129097) (lf 7584129097))) (node (node (lf 647215) (lf 1116987274916986924) (lf 647215) (lf 647215)) (node (lf 130304007577771) (lf 1026930672914726966) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323533) (lf 7969759126551875895304) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 7010528450110397169700) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 1026930675532202056) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740197) (lf 8412679177889687191624) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531272257522515988) (lf 7969687071156861091852) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2015470) (lf 7969885253729721565240) (lf 2015470) (lf 2015470))) (node (node (lf 1279039888305635348) (lf 1080992562758418538) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12349472928) (lf 8855473108646722584676) (lf 12349472928) (lf 12349472928)) (node (lf 1576312102422429726) (lf 7305631310497920057364) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3522871))) (node (node (node (lf 13221798021) (lf 126452897726475) (lf 13221798021) (lf 13221798021)) (node (lf 126455515504774) (lf 9150638997438796218412) (lf 126455515504774) (lf 126455515504774)) (node (lf 119310502125765) (lf 6272568599774962565128) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407546245347) (lf 7231844337501482516506) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 7600842271574581133446) (lf 1035926879670681652) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 1117010363385823286) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 7969876220142187741192) (lf 7449862223) (lf 7449862223)) (node (lf 1085498367919390896) (lf 7969786164642314584102) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3825393685) (lf 1035940073810214988) (lf 3825393685) (lf 3825393685)) (node (lf 93696104730989123407757334) (lf 9150620998433449492552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232641372183) (lf 7969732107153134878732) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 972886377472131142) (lf 3326221) (lf 3326221))) (node (node (lf 6375612447) (lf 900805692213346332) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 1103466580496564236) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 792714904586289172) (lf 15369789603) (lf 15369789603)) (lf 3211591))) (node (node (node (lf 109960357789828) (lf 1035913683047514123) (lf 109960357789828) (lf 109960357789828)) (node (lf 3825606665) (lf 8855337974269622157364) (lf 3825606665) (lf 3825606665)) (node (lf 58829979623499) (lf 7010456377123196321800) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177957) (lf 7453250302382673575962) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715081) (lf 131950455947318) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 8043681238323460374586) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595529) (lf 6124985642184786214924) (lf 132505178595529) (lf 132505178595529)) (node (lf 1859795) (lf 891803991993270310) (lf 1859795) (lf 1859795))) (node (node (lf 5973155873) (lf 1117009263874179083) (lf 5973155873) (lf 5973155873)) (node (lf 1414164371814629402) (lf 9150639015030982262860) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426882133) (lf 7674674273965792755724) (lf 66526426882133) (lf 66526426882133)) (lf 3326235)) (node (node (lf 10805829789) (lf 9150503880653881835548) (lf 10805829789) (lf 10805829789)) (node (lf 125908377247941) (lf 1103483074781839396) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074083391570215076) (lf 5903651740395191353366) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 9150666010240467468316) (lf 15235113123) (lf 15235113123)) (node (lf 127008023060679) (lf 6051162634893771505672) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 6493992586751244533782) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95118293082253) (lf 963864887586111532) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633913991695749628042) (lf 9150620987438333214772) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12248998395249496195084) (lf 6272640657369000624136) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192058063) (lf 7231952427191074488352) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7748434236364146507923) (lf 1116994971498381370) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 8412634141893413404744) (lf 12550840499) (lf 12550840499)) (node (lf 14698586323) (lf 7453160222693544607756) (lf 14698586323) (lf 14698586323)) (node (lf 16577781975) (lf 7453367408067613327408) (lf 16577781975) (lf 16577781975))) (node (node (lf 120409073868947) (lf 1080989264223535204) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564847) (lf 9150566962934502342742) (lf 1564847) (lf 1564847)) (node (lf 1794139) (lf 7010456383720266088468) (lf 1794139) (lf 1794139)) (lf 3457325))) (node (node (node (lf 2483134469) (lf 3359091) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682631049378) (lf 8412670155297269645356) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166964745) (lf 7010429355525432049672) (lf 48933166964745) (lf 48933166964745)) (node (lf 827465) (lf 7969822184643240591382) (lf 827465) (lf 827465))) (node (node (lf 1302673) (lf 900818886352863243) (lf 1302673) (lf 1302673)) (node (lf 130304007577765) (lf 1117002666804314166) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697804) (lf 7453277314084833198088) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584211025) (lf 7010555471708161441828) (lf 7584211025) (lf 7584211025))) (node (node (lf 954862087049461892) (lf 1053952273028038728) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098979476296319140) (lf 9150548940839411433544) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311307530389) (lf 6789122472035066576908) (lf 119311307530389) (lf 119311307530389)) (node (lf 991345) (lf 7969930289725995352120) (lf 991345) (lf 991345))) (node (node (lf 88521223397525) (lf 1117024657037197319) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 9150639029324633423974) (lf 5033746499) (lf 5033746499)) (node (lf 1769680) (lf 6493992585651732906004) (lf 1769680) (lf 1769680)) (lf 3473723))) (node (node (node (lf 319495) (lf 810733704162213916) (lf 319495) (lf 319495)) (node (lf 2617548809) (lf 1026919677798301748) (lf 2617548809) (lf 2617548809)) (node (lf 119310502125705) (lf 7231799291609604079624) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411962059) (lf 6125057707475405668378) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473613) (lf 1116991671687872523) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 1117012562409111606) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 7969885227341442498568) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 7453313359374526644262) (lf 974899) (lf 974899))) (node (node (lf 5972959255) (lf 1080976070084001868) (lf 5972959255) (lf 5972959255)) (node (lf 66524279136309) (lf 8043735291414593568844) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748119) (lf 7453232280287582666764) (lf 119311441748119) (lf 119311441748119)) (lf 3260687)) (node (node (lf 4228112407) (lf 7379535384781250838556) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 1103466581033435156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772442819) (lf 7674674278363839266836) (lf 15772442819) (lf 15772442819)) (lf 3342663))) (node (node (node (lf 106507) (lf 1080949681536499740) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 7896161325630509187124) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 693629115714191368) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 7674674281662374150170) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027071633) (lf 136348770959414) (lf 14027071633) (lf 14027071633)) (node (lf 7583703085) (lf 8855337977568157040698) (lf 7583703085) (lf 7583703085)) (node (lf 114912724066449) (lf 7010429357724455305228) (lf 114912724066449) (lf 114912724066449)) (node (lf 2040053) (lf 7010555475006696325162) (lf 2040053) (lf 2040053))) (node (node (lf 10330573028832359645192) (lf 1080981567373705302) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 105015911276699) (lf 8486466160781729382484) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901719) (lf 5903633724897170210836) (lf 8120901719) (lf 8120901719)) (lf 3490077)) (node (node (lf 1319069) (lf 8634031075386093895708) (lf 1319069) (lf 1319069)) (node (lf 8412670172896167502018) (lf 1103500666968145956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 6493947550754970746902) (lf 7449927719) (lf 7449927719)) (lf 3473749))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 9150548916650155622428) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 1103500667370799146) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808136231) (lf 7674539171474529533974) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 1116978478823964700) (lf 1269899) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 9150539922645040398388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 7231844327605877866504) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856897071) (lf 7969903251635556663322) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812111379) (lf 954865384912748602) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 9150548933142830039098) (lf 16174686383) (lf 16174686383)) (node (lf 132505178546321) (lf 7969660049559096819724) (lf 132505178546321) (lf 132505178546321)) (node (lf 8121147495) (lf 7453340383171314171946) (lf 8121147495) (lf 8121147495))) (node (node (lf 85231410240267290920763402) (lf 1026940571136852058) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102816283967642) (lf 9150566961834990714964) (lf 102816283967642) (lf 102816283967642)) (node (lf 12691900403601495457864) (lf 7010438369321756573716) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3227943))) (node (node (node (lf 1204363) (lf 3228009) (lf 1204363) (lf 1204363)) (node (lf 6778363941) (lf 1116987273641377836) (lf 6778363941) (lf 6778363941)) (node (lf 8486466157489772093574) (lf 7305541231908302716936) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8121098343) (lf 7453232285785140805654) (lf 8121098343) (lf 8121098343))) (node (node (lf 6346382602072256233604) (lf 1053936877918584843) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 1053944574500094006) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 7453232278088559411208) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407411994831) (lf 6272640672762163413028) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46732801187861) (lf 954873081494143048) (lf 46732801187861) (lf 46732801187861)) (node (lf 837768498751226002) (lf 8043735289215570313288) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430134419) (lf 6272586616372495335436) (lf 14430134419) (lf 14430134419)) (node (lf 136905708437720) (lf 7969903263730184568880) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 8043618172539877081226) (lf 1053968763756265483) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819308705) (lf 9150639020528540401750) (lf 12819308705) (lf 12819308705)) (node (lf 14698561738) (lf 693635712783958036) (lf 14698561738) (lf 14698561738)) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 9150548925446248644652) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 7969660047360073564168) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196226605658701896) (lf 7674728322658879438870) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 1695883) (lf 963869282075574283) (lf 1695883) (lf 1695883)) (node (lf 1062946280693907596) (lf 963886874261880886) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465223) (lf 7674674271766769500168) (lf 5436465223) (lf 5436465223)) (node (lf 7583965233) (lf 891802892481642532) (lf 7583965233) (lf 7583965233))) (node (node (lf 84023517546408279781031942) (lf 1117002667811340360) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638441930775) (lf 9150566955237920948296) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098995421161226388) (lf 7969714092754625363980) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3318163) (lf 7674737355146901635140) (lf 3318163) (lf 3318163))) (node (node (lf 87971467575444) (lf 9150359765465805717532) (lf 87971467575444) (lf 87971467575444)) (node (lf 13624729795) (lf 1103472077786349576) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 6789149498030877360148) (lf 1859683) (lf 1859683)) (lf 3277119))) (node (node (node (lf 1630343) (lf 918820095219302428) (lf 1630343) (lf 1630343)) (node (lf 3825524745) (lf 7527172400960118521908) (lf 3825524745) (lf 3825524745)) (node (lf 972891882211819716) (lf 675614717204676616) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1071986469458493610) (lf 6272640667264605274138) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3288604689) (lf 112159514787894) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 1117019159478976566) (lf 12819243183) (lf 12819243183)) (node (lf 12396576851988690042896) (lf 7969930263337716285448) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023669) (lf 7453340380972290916390) (lf 2023669) (lf 2023669))) (node (node (lf 3825475605) (lf 1026937269984591883) (lf 3825475605) (lf 3825475605)) (node (lf 8120639541) (lf 9150548943038434689100) (lf 8120639541) (lf 8120639541)) (node (lf 972895731106496662) (lf 7674611223571009454092) (lf 972895731106496662) (lf 972895731106496662)) (lf 3277079)) (node (node (lf 12819112095) (lf 7896107269240841109532) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311491) (lf 1103472078725873686) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778560549) (lf 7453367392674450538516) (lf 6778560549) (lf 6778560549)) (lf 3375437)))) (node (node (node (node (lf 548875) (lf 3539291) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 8486529180390187106332) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 1103500668310323256) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 6493974572352735019030) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42333143965709) (lf 900814492534374444) (lf 42333143965709) (lf 42333143965709)) (node (lf 102815948431523) (lf 8855419039062914973748) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058124478159274122) (lf 6125057697579801018376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503521126143398363182) (lf 6494001599448057430048) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12013707411) (lf 1035930175722176523) (lf 12013707411) (lf 12013707411)) (node (lf 16174686353) (lf 8855464078357723643962) (lf 16174686353) (lf 16174686353)) (node (lf 5839167571) (lf 5903633720499123699724) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 7969903260431649685546) (lf 7986798647) (lf 7986798647))) (node (node (lf 102815008792731) (lf 1080983766665396314) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732412989545260630046) (lf 8855473099850629562452) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14564384969) (lf 7674521155976508391444) (lf 14564384969) (lf 14564384969)) (lf 3195179))) (node (node (node (lf 1597587) (lf 3506539) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 7896107278036934131756) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 5682263782215928414216) (lf 48933166964805) (lf 48933166964805)) (node (lf 991335) (lf 7453250300183650320406) (lf 991335) (lf 991335))) (node (node (lf 7527046286980775231620) (lf 1116987273641295879) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351106279510409228) (lf 954873077803057206) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886871693) (lf 7010528434717234380808) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911055) (lf 7453232293481722200100) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516339626117) (lf 981894678989979720) (lf 99516339626117) (lf 99516339626117)) (node (lf 11363446580124630417428) (lf 8855392028460266979400) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1744981) (lf 7231817308207136849932) (lf 1744981) (lf 1744981)) (node (lf 2007277) (lf 7453367412465659838520) (lf 2007277) (lf 2007277))) (node (node (lf 15944730714125) (lf 1117019159478976523) (lf 15944730714125) (lf 15944730714125)) (node (lf 12752191648) (lf 9150621008329054142554) (lf 12752191648) (lf 12752191648)) (node (lf 120410617757850) (lf 6789122476433113088020) (lf 120410617757850) (lf 120410617757850)) (lf 3522869))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 95668720124038) (lf 8855473077860397006892) (lf 95668720124038) (lf 95668720124038)) (node (lf 5436416009) (lf 5903633718300100444168) (lf 5436416009) (lf 5436416009)) (node (lf 1630363545429098538) (lf 6493974574551758274586) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433759) (lf 1026919677798285323) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 1117009263874179126) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 7305793433487435923464) (lf 6375989323) (lf 6375989323)) (node (lf 132507057660081) (lf 7453250308979743342630) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117658348609670) (lf 1026932871938015243) (lf 117658348609670) (lf 117658348609670)) (node (lf 93696104730989123407855654) (lf 9150611991234194735176) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775720983) (lf 7010501415318493364236) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 7674755370644922777670) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 8486313007608072929308) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 1103492968507588616) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 7010528441314304147476) (lf 15504023779) (lf 15504023779)) (lf 3178821))) (node (node (node (lf 79174032212100) (lf 981870490002604060) (lf 79174032212100) (lf 79174032212100)) (node (lf 401445) (lf 8412616116499787612212) (lf 401445) (lf 401445)) (node (lf 972891882211803272) (lf 6125012661583527231496) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15906726117) (lf 6494019610548032061466) (lf 15906726117) (lf 15906726117))) (node (node (lf 10805715085) (lf 125353654517814) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 7527172404258653405242) (lf 16040452267) (lf 16040452267)) (node (lf 114912858317001) (lf 5682263784414951669772) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023651) (lf 7453376409769309945894) (lf 2023651) (lf 2023651))) (node (node (lf 5973155861) (lf 1080980466318344203) (lf 5973155861) (lf 5973155861)) (node (lf 1531963) (lf 8855473095452583051340) (lf 1531963) (lf 1531963)) (node (lf 1108003719927611542) (lf 7969786150348663422988) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195163)) (node (node (lf 1318945) (lf 8855337961075482624028) (lf 1318945) (lf 1318945)) (node (lf 125908377215173) (lf 1103472079396962336) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099008066820260036) (lf 891794096388620308) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3539277)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 9150620974244193681436) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 5534653800828964536328) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071983720075411622) (lf 7969714098252183502870) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81000833945388945089052676) (lf 918828891312324652) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633859947400709554314) (lf 9150611980239078457396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 7231862342004387381256) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090831) (lf 7969741125347505913888) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14161207443) (lf 1080966174479351866) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 9150639005135377612858) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 6493929530858903093260) (lf 6107586627) (lf 6107586627)) (node (lf 16712130775) (lf 7305766433879904206896) (lf 16712130775) (lf 16712130775))) (node (node (lf 120409073885339) (lf 1053967664244621323) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 9150666041026793046100) (lf 12819325103) (lf 12819325103)) (node (lf 136903762026697) (lf 6125012668180596998164) (lf 136903762026697) (lf 136903762026697)) (lf 3326251))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 8855337969871575646252) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436416071) (lf 6272559592575707807752) (lf 5436416071) (lf 5436416071)) (node (lf 925797) (lf 7305739397988488773654) (lf 925797) (lf 925797))) (node (node (lf 81605370723245044590002182) (lf 98965375074356) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739125925) (lf 1035937872303685686) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 765686709752250376) (lf 130305886822541) (lf 130305886822541)) (node (lf 925807) (lf 7453250307880231714852) (lf 925807) (lf 925807))) (node (node (lf 810733704834072708) (lf 1035937874518523976) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973740181) (lf 8486466154184659615816) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531270608053633044) (lf 693631314737446924) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16510730430) (lf 891813887597920312) (lf 16510730430) (lf 16510730430))) (node (node (lf 1279039888305635340) (lf 1117021359509012586) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1597507) (lf 9150621013826612281444) (lf 1597507) (lf 1597507)) (node (lf 1576312102153994270) (lf 7453205263087864905748) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3359035))) (node (node (node (lf 1105927) (lf 774704900767711243) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 9150666019036560490540) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 6493929528659879837704) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407546245323) (lf 7305631313796454940698) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187857) (lf 1053941275965161483) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 1026940568519524406) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 882780300064096264) (lf 14027448523) (lf 14027448523)) (node (lf 132507124760752) (lf 7010591501604692099110) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5972877333) (lf 1053954470104891403) (lf 5972877333) (lf 5972877333)) (node (lf 1515577) (lf 8855491107652069310536) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 8781388846397831544844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162383) (lf 936859779476357194) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 1053928081825644572) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 1103472078054785036) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772475619) (lf 7231952420594004721684) (lf 15772475619) (lf 15772475619)) (lf 3227975))) (node (node (node (lf 109960827576454) (lf 1035913685531148316) (lf 109960827576454) (lf 109960827576454)) (node (lf 466993) (lf 9150485879449511854132) (lf 466993) (lf 466993)) (node (lf 99739700883462732043010058) (lf 7305604282303086018568) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177933) (lf 7453277323980437848090) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456905) (lf 131948911968267) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 8412616119798322495546) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 6272559594774731063308) (lf 16174948559) (lf 16174948559)) (node (lf 1859763) (lf 7674755353052736733222) (lf 1859763) (lf 1859763))) (node (node (lf 5973155849) (lf 981902375839809622) (lf 5973155849) (lf 5973155849)) (node (lf 1414164371814563866) (lf 9150666036628746534988) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 5973401685) (lf 7453340366678639755276) (lf 5973401685) (lf 5973401685)) (lf 3375389)) (node (node (lf 1319071) (lf 8043735265026314502172) (lf 1319071) (lf 1319071)) (node (lf 117111747289221) (lf 1103489671851704356) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820014244) (lf 6051225692985136201750) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3342673)))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 9150395803058917769260) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 6124949611188743929864) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584145509) (lf 6789140491931134230550) (lf 7584145509) (lf 7584145509))) (node (node (lf 112710479126669) (lf 981879286095626284) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 8855491096656953032756) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104460) (lf 6494001586253917896712) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192058031) (lf 7453313356075991760928) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 918844284206678088) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 8486421118188385828936) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 7674521151578461880332) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 7969876242132420296752) (lf 2039929) (lf 2039929))) (node (node (lf 6862900449933387776138) (lf 1117018059967332359) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564831) (lf 8855464093750886432854) (lf 1564831) (lf 1564831)) (node (lf 52232909840411) (lf 7231817312605183361044) (lf 52232909840411) (lf 52232909840411)) (lf 3506477))) (node (node (node (lf 4630618117) (lf 3424627) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 8855392013067104190508) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528713) (lf 7231790284410349322248) (lf 4899528713) (lf 4899528713)) (node (lf 8121098313) (lf 828744801116946454) (lf 8121098313) (lf 8121098313))) (node (node (lf 1433745) (lf 900818890849321012) (lf 1433745) (lf 1433745)) (node (lf 130304007577741) (lf 981896874993221686) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 7969786148149640167432) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584210993) (lf 7453277329477995986980) (lf 7584210993) (lf 7584210993))) (node (node (lf 7822230220957683957892) (lf 1053952271081603083) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098979476296319124) (lf 8412697192288196706376) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 117112149942421) (lf 7010483400919983849484) (lf 117112149942421) (lf 117112149942421)) (node (lf 25770786928) (lf 7453367415764194721854) (lf 25770786928) (lf 25770786928))) (node (node (lf 88521223397517) (lf 1117024658043895920) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 9150666050922397696102) (lf 13356277955) (lf 13356277955)) (node (lf 1769632) (lf 6789140490831622602772) (lf 1769632) (lf 1769632)) (lf 3506491))) (node (node (node (lf 581639) (lf 85771235541020) (lf 581639) (lf 581639)) (node (lf 319525) (lf 1116991671687888948) (lf 319525) (lf 319525)) (node (lf 119311039013061) (lf 7305586267904576503816) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407411962027) (lf 6272631660065350516762) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5435957261) (lf 1116991672963498036) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 1080989262411497526) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 891787499318853640) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 7674674288259443916838) (lf 811091) (lf 811091))) (node (node (lf 3825393673) (lf 1117004865827602443) (lf 3825393673) (lf 3825393673)) (node (lf 466999) (lf 8855392030659290234956) (lf 466999) (lf 466999)) (node (lf 135804250415303) (lf 6789167508031340363788) (lf 135804250415303) (lf 135804250415303)) (lf 3293455)) (node (node (lf 6375596055) (lf 8855274910680699322396) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115943860034904068) (lf 1103472078591655956) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15772442787) (lf 7969822183543728963604) (lf 15772442787) (lf 15772442787)) (lf 3162443))) (node (node (node (lf 221195) (lf 1080949679992307723) (lf 221195) (lf 221195)) (node (lf 32438747504683) (lf 8043735278220454035508) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416455883) (lf 6051252706886319079432) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 7969822186842263846938) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027202705) (lf 900822189115768890) (lf 14027202705) (lf 14027202705)) (node (lf 7583703057) (lf 9150485882748046737466) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 7231790286609372577804) (lf 16174948557) (lf 16174948557)) (node (lf 2007269) (lf 7453277332776530870314) (lf 2007269) (lf 2007269))) (node (node (lf 10330573028833030733832) (lf 1080981565829988363) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 105015911211163) (lf 8855401042256591503444) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865737) (lf 6124994653782087483412) (lf 66526426865737) (lf 66526426865737)) (lf 3522845)) (node (node (lf 1319057) (lf 8855392004271011168284) (lf 1319057) (lf 1319057)) (node (lf 7822338331541218279556) (lf 1103483074916057126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 6789095455934860443670) (lf 6912794663) (lf 6912794663)) (lf 3490133))))) (node (node (node (node (node (lf 548871) (lf 3440987) (lf 548871) (lf 548871)) (node (lf 3422871587) (lf 8412697168098940895260) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 1103483075587145776) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 693636812295585814) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1400971) (lf 810742494416699403) (lf 1400971) (lf 1400971)) (node (lf 90068884532267570048622602) (lf 8043744285419708792884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634004080183119200394) (lf 7305631303900850290696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076833871) (lf 6789140497428692369440) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1812127763) (lf 963872584167505978) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 8412697184591615311930) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 666609716973174796) (lf 16174948497) (lf 16174948497)) (node (lf 8121147479) (lf 7453367404769078444074) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590831888008332066826) (lf 1035947767908483083) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855786745484361882) (lf 8486529211176512684116) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564384981) (lf 7231799298206673846292) (lf 14564384981) (lf 14564384981)) (lf 3260711))) (node (node (node (lf 1335435) (lf 3359083) (lf 1335435) (lf 1335435)) (node (lf 6778429477) (lf 7379535393577343860780) (lf 6778429477) (lf 6778429477)) (node (lf 8486466157489704943750) (lf 7453115184498247565320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584145481) (lf 7969741119849947774998) (lf 7584145481) (lf 7584145481))) (node (node (lf 7526974222789667537028) (lf 1053936880133685292) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1351106279510458404) (lf 1080966172666970166) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724082829) (lf 7969741112153366380552) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411994799) (lf 6494001601647080685604) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83418980840616371454885892) (lf 963880277192015879) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 8412670170690432434248) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 6493947545257412608012) (lf 14698569923) (lf 14698569923)) (node (lf 136905708437688) (lf 909823888060923952) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1286173) (lf 1080990361923141643) (lf 1286173) (lf 1286173)) (node (lf 12819243169) (lf 9150666042126304673878) (lf 12819243169) (lf 12819243169)) (node (lf 14698561690) (lf 6125039689778361270292) (lf 14698561690) (lf 14698561690)) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 3691372583) (lf 9150566939844758159404) (lf 3691372583) (lf 3691372583)) (node (lf 4899512329) (lf 666607517949919240) (lf 4899512329) (lf 4899512329)) (node (lf 1925227) (lf 7674755344256643710998) (lf 1925227) (lf 1925227))) (node (node (lf 1302663) (lf 963869285632622644) (lf 1302663) (lf 1302663)) (node (lf 1062944631225090188) (lf 981901273039798326) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6376005711) (lf 7969822176946659196936) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107217) (lf 6494019617145101828134) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86871553228934) (lf 1117002666804314123) (lf 86871553228934) (lf 86871553228934)) (node (lf 31339772698647) (lf 8486529204579442917448) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098997070629994644) (lf 6125057699778824273932) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3350935) (lf 7969885260326791331908) (lf 3350935) (lf 3350935))) (node (node (lf 87971467575436) (lf 7379508363183486566428) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161600707) (lf 1103475376321282056) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 7453232284685629177876) (lf 6913040483) (lf 6913040483)) (lf 3309887))) (node (node (node (lf 1122313) (lf 954848888546885643) (lf 1122313) (lf 1122313)) (node (lf 466983) (lf 7822320306140008218676) (lf 466983) (lf 466983)) (node (lf 936859236700815496) (lf 8781325793804024987656) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1062978719843958954) (lf 6789149501329412243482) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5436088337) (lf 116557561364534) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 1080992560946430006) (lf 16040468655) (lf 16040468655)) (node (lf 101553901283135817486237712) (lf 936823495592640520) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007267) (lf 7969849215037097885734) (lf 2007267) (lf 2007267))) (node (node (lf 5972959253) (lf 1035944469373550603) (lf 5972959253) (lf 5972959253)) (node (lf 991289) (lf 8855419052257054507084) (lf 991289) (lf 991289)) (node (lf 1108004270019068054) (lf 7969759128750899150860) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3408153)) (node (node (lf 10671579287) (lf 8043681221830785957916) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 1103483073842315286) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 7674728321559367811092) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440973)))) (node (node (node (node (lf 286739) (lf 3162463) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 8855464061865049227292) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1103500669115629636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 6789122477532624715798) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 42333143932933) (lf 900814488306286603) (lf 42333143932933) (lf 42333143932933)) (node (lf 129205167038635) (lf 9150566944242804670516) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 6272631650169745866760) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 6789149504627947126816) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161191059) (lf 1035930178205564986) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328720) (lf 9150611983537613340730) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107603027) (lf 6051207673089068548108) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 909820589526040618) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407194837147) (lf 1117012562409111563) (lf 120407194837147) (lf 120407194837147)) (node (lf 1432179320012783646) (lf 9150621005030519259220) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 16711885015) (lf 7969669061156398088212) (lf 16711885015) (lf 16711885015)) (lf 3244331))) (node (node (node (lf 1597603) (lf 3539307) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 8043681230626878980140) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 5903624711100845686792) (lf 4899528773) (lf 4899528773)) (node (lf 843849) (lf 7453277321781414592534) (lf 843849) (lf 843849))) (node (node (lf 647185) (lf 1116987274648551468) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 963880277192015926) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 7305676339897124077576) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 8781397866791225835556) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670533) (lf 1026930675263766600) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387137825643986964) (lf 9150539933640156676168) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48933972254741) (lf 7305604284502109274124) (lf 48933972254741) (lf 48933972254741)) (node (lf 1999084) (lf 7674728341350577111096) (lf 1999084) (lf 1999084))) (node (node (lf 18143888187405) (lf 1117019160754192486) (lf 18143888187405) (lf 18143888187405)) (node (lf 12752126112) (lf 9150639022727563657306) (lf 12752126112) (lf 12752126112)) (node (lf 52232909938767) (lf 7010483405318030360596) (lf 52232909938767) (lf 52232909938767)) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3244417) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 9150620983040286703660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286921) (lf 6051207670890045292552) (lf 5973286921) (lf 5973286921)) (node (lf 1630363545428901930) (lf 6789122479731647971354) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695903) (lf 1026919680415924276) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 981902372551442486) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 7453367386077380771848) (lf 6375989319) (lf 6375989319)) (node (lf 132507124990160) (lf 6789194543922755797030) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 2214780949) (lf 1026932874555457612) (lf 2214780949) (lf 2214780949)) (node (lf 93696104730989123407855638) (lf 8634112164368642523208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 7305649320498383061004) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 909835982688829510) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 8855247889082935050268) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 1103500665089097736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772459235) (lf 7453250299084138692628) (lf 15772459235) (lf 15772459235)) (lf 3227973))) (node (node (node (lf 900799099506311300) (lf 1026906483658555403) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 466981) (lf 8486403092794760036404) (lf 466981) (lf 466981)) (node (lf 1663051) (lf 6272586614173472079880) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 6789167515727921758234) (lf 15906726093) (lf 15906726093))) (node (node (lf 11879456909) (lf 128651921014838) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 7822320309438543102010) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 5903624713299868942348) (lf 14027448525) (lf 14027448525)) (node (lf 2023635) (lf 7674737338654227218470) (lf 2023635) (lf 2023635))) (node (node (lf 3825475593) (lf 1117009263874179079) (lf 3825475593) (lf 3825475593)) (node (lf 34638576050203) (lf 9150621000632472748108) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777753) (lf 7231952416195958210572) (lf 1777753) (lf 1777753)) (lf 3277083)) (node (node (lf 1297054836638056464) (lf 9150485866255372320796) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 117111478853765) (lf 1103483074513403936) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820260004) (lf 7674755343157132083220) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178833)))) (node (node (node (node (lf 1138821) (lf 3342687) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 8855491083462813499420) (lf 15235080355) (lf 15235080355)) (node (lf 118211393167559) (lf 5682227753418909384712) (lf 118211393167559) (lf 118211393167559)) (node (lf 1108012517094375590) (lf 6125057705276382412822) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81000834017446539126980612) (lf 954857684640038923) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913991695816810634) (lf 8634112153373526245428) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 7453223270889304653832) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 7453250305681208459296) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013756563) (lf 1116994971229945914) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 9150666026733141884986) (lf 3959873587) (lf 3959873587)) (node (lf 6107586579) (lf 6789077436038792790028) (lf 6107586579) (lf 6107586579)) (node (lf 2023655) (lf 7453340386469849055280) (lf 2023655) (lf 2023655))) (node (node (lf 102815008776339) (lf 1053967666459263076) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325087) (lf 8412697199984778100822) (lf 12819325087) (lf 12819325087)) (node (lf 16711885001) (lf 6272586620770541846548) (lf 16711885001) (lf 16711885001)) (lf 3375405))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 9150485875051465343020) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 6493920521460625080328) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121000009) (lf 7453313350578433622038) (lf 8121000009) (lf 8121000009))) (node (node (lf 1187979) (lf 837768496066019380) (lf 1187979) (lf 1187979)) (node (lf 130303739125901) (lf 1053952271081603126) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027697860) (lf 6789194527430081380360) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584211025) (lf 7969759141945038684196) (lf 7584211025) (lf 7584211025))) (node (node (lf 954848892909928580) (lf 1035937872303685643) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 99517816152213) (lf 8634040106774604464200) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531272257522401300) (lf 8781343810401557757964) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2015422) (lf 8781541992974418231352) (lf 2015422) (lf 2015422))) (node (node (lf 1279038238836817932) (lf 1117021358502264843) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 9150639028225121796196) (lf 4765294659) (lf 4765294659)) (node (lf 12913148743045081579550) (lf 7969714097152671875092) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3391803))) (node (node (node (lf 73735) (lf 774704907143184412) (lf 73735) (lf 73735)) (node (lf 3288653861) (lf 900818886352879668) (lf 3288653861) (lf 3288653861)) (node (lf 119311039013063) (lf 6789077433839769534472) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407546245291) (lf 7453205266386399789082) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1140957193) (lf 1080962875676033076) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 1053962166686400566) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 7453376393276635529224) (lf 14027448519) (lf 14027448519)) (node (lf 132506990543024) (lf 7231952430489609371686) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 2214780937) (lf 1053954472319729740) (lf 2214780937) (lf 2214780937)) (node (lf 3825655861) (lf 9150639012831959007304) (lf 3825655861) (lf 3825655861)) (node (lf 103367511405016791359471638) (lf 6494001588452941152268) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211535)) (node (node (lf 4228112411) (lf 1080949679992520732) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 1103475376589717516) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 7305739396888977145876) (lf 15504007363) (lf 15504007363)) (lf 3260743))) (node (node (node (lf 109960827576452) (lf 1053928081825431563) (lf 109960827576452) (lf 109960827576452)) (node (lf 401417) (lf 8043699249423435006004) (lf 401417) (lf 401417)) (node (lf 99740291179273090748661770) (lf 7453178234893030866952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177901) (lf 7231952423892539605018) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940553) (lf 131950724382774) (lf 14026940553) (lf 14026940553)) (node (lf 3288719405) (lf 8486403096093294919738) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 6493920523659648335884) (lf 14027432137) (lf 14027432137)) (node (lf 1728691) (lf 7969903258232626429990) (lf 1728691) (lf 1728691))) (node (node (lf 10330428900450144256008) (lf 1035945571099918422) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 1414162721943142426) (lf 8043744303011894837332) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426882121) (lf 7674755338759085572108) (lf 66526426882121) (lf 66526426882121)) (lf 3440925)) (node (node (lf 10805813393) (lf 8412670146501176623132) (lf 10805813393) (lf 10805813393)) (node (lf 125907840311429) (lf 1103490771363348516) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 6125012669280108625942) (lf 1892455) (lf 1892455)) (lf 3375445)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 900814488306368556) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 6272523563778688778248) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121016421) (lf 7453223278585886048278) (lf 8121016421) (lf 8121016421))) (node (node (lf 112711552868493) (lf 1026915279751708683) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 9150639001836842729524) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495237412451287052) (lf 6789149491433807593480) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175194319) (lf 7969822190140798730272) (lf 16175194319) (lf 16175194319))) (node (node (lf 3557007381) (lf 918844284475113544) (lf 3557007381) (lf 3557007381)) (node (lf 12148170899) (lf 8855355999663247949896) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 7969669056758351577100) (lf 14295916691) (lf 14295916691)) (node (lf 991351) (lf 7453376415266868084784) (lf 991351) (lf 991351))) (node (node (lf 8043492070650799079562) (lf 1117018060974129252) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 9150611998930776129622) (lf 12819325103) (lf 12819325103)) (node (lf 1558297154224209946) (lf 7305604288900155785236) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522861))) (node (node (node (lf 2483200005) (lf 3506547) (lf 2483200005) (lf 2483200005)) (node (lf 1026919682161262724) (lf 9150539918246993887276) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436416069) (lf 7305577260705321746440) (lf 5436416069) (lf 5436416069)) (node (lf 991345) (lf 7453340372176197894166) (lf 991345) (lf 991345))) (node (node (lf 1695889) (lf 918833285130780683) (lf 1695889) (lf 1695889)) (node (lf 130303739076749) (lf 1053954470104891446) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027648652) (lf 7231952413996934955016) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129856716849) (lf 7969786163542802956324) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 954862087519248516) (lf 1080973870792310856) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1098977826827436180) (lf 8486484168583169130568) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311307415701) (lf 7231844329804901122060) (lf 119311307415701) (lf 119311307415701)) (node (lf 3187075) (lf 7453376422963449479230) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 1117024657037197323) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 9150666053121420951658) (lf 13624713411) (lf 13624713411)) (node (lf 1704096) (lf 7453223277486374420500) (lf 1704096) (lf 1704096)) (lf 3522875))) (node (node (node (lf 1122439) (lf 837755301926486044) (lf 1122439) (lf 1122439)) (node (lf 3825606695) (lf 7379535397975390371892) (lf 3825606695) (lf 3825606695)) (node (lf 114912455598217) (lf 7453160220494521352200) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411765419) (lf 6493992588950267789338) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731785) (lf 102263909990454) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 1117018059967332406) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 8781541966586139164680) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 7969822193439333613606) (lf 811059) (lf 811059))) (node (node (lf 5972877321) (lf 1117004867103031372) (lf 5972877321) (lf 5972877321)) (node (lf 8120639543) (lf 9150539935839179931724) (lf 8120639543) (lf 8120639543)) (node (lf 119311441649815) (lf 7231889365801174908940) (lf 119311441649815) (lf 119311441649815)) (lf 3326223)) (node (node (lf 6375858207) (lf 9150422815860589019164) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 1103475377126588436) (lf 117111478853827) (lf 117111478853827)) (node (lf 8634112179769926238370) (lf 8781478922788425629716) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195211))) (node (node (node (lf 352267) (lf 1080949681804935196) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 8412670159695316156468) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314784459) (lf 6125039683181291503624) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855504637150434525356) (lf 828747000140202010) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7674638256168252833928) (lf 900822189384204346) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124826914795126800) (lf 9150503897146556252218) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027432081) (lf 7305577262904345001996) (lf 14027432081) (lf 14027432081)) (node (lf 2007253) (lf 7969786166841337839658) (lf 2007253) (lf 2007253))) (node (node (lf 1269787) (lf 1117010364392734806) (lf 1269787) (lf 1269787)) (node (lf 104466155454634) (lf 9150548947436481200212) (lf 104466155454634) (lf 104466155454634)) (node (lf 5973385289) (lf 6272568606372032331796) (lf 5973385289) (lf 5973385289)) (lf 3178785)) (node (node (lf 1335331) (lf 9150539909450900865052) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 1103492970520854566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808365639) (lf 7010456384819777716246) (lf 61029808365639) (lf 61029808365639)) (lf 3539285))))) (node (node (node (node (node (lf 155659) (lf 3473755) (lf 155659) (lf 155659)) (node (lf 6644097059) (lf 8855419025868775440412) (lf 6644097059) (lf 6644097059)) (node (lf 56630687899719) (lf 1103490772168654896) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 6051252714582900473878) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1663115) (lf 94567328563244) (lf 1663115) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 9150548929844295155764) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226456714) (lf 7453205256490795139080) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030076833839) (lf 7453223284083444187168) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10134659219) (lf 981886982677020730) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 8855419042361449857082) (lf 16174686381) (lf 16174686381)) (node (lf 8855378520966094717072) (lf 8781316788803793485836) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121147447) (lf 7453376411968333201450) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590957989897410068490) (lf 1053962168901124186) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 8855464092651374805076) (lf 1564735) (lf 1564735)) (node (lf 119311441764553) (lf 7305586274501646270484) (lf 119311441764553) (lf 119311441764553)) (lf 3309863))) (node (node (node (lf 1597579) (lf 3441003) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 9150422824656682041388) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 7674476113383164837896) (lf 1646665) (lf 1646665)) (node (lf 925799) (lf 6494019608349008805910) (lf 925799) (lf 925799))) (node (node (lf 7527046280383705464964) (lf 1080958476085461003) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351106279510458380) (lf 1116994970222805046) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886871749) (lf 8781397851398063046664) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 6789149506826970382372) (lf 16040943823) (lf 16040943823))) (node (node (lf 99516339626131) (lf 963880280480464968) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387139475112869924) (lf 8486457146985404858440) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698569875) (lf 6789095450437302304780) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521802424) (lf 7453340390867895566392) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 18143888236565) (lf 1080990363735162982) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416589985) (lf 8855464095949909688410) (lf 12416589985) (lf 12416589985)) (node (lf 14698496154) (lf 6272613642368306118676) (lf 14698496154) (lf 14698496154)) (lf 3473717))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 6912663591) (lf 8855464070661142249516) (lf 6912663591) (lf 6912663591)) (node (lf 5973352521) (lf 8781316786604770230280) (lf 5973352521) (lf 5973352521)) (node (lf 61030076604459) (lf 6125039693076896153626) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433735) (lf 981883680853491723) (lf 1433735) (lf 1433735)) (node (lf 1062946280693858444) (lf 1053958868151468086) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449747535) (lf 7305766411889671651336) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107185) (lf 6789167522324991524902) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 963857191810515078) (lf 963882479772155980) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638307581975) (lf 8634103157169387765832) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 6272631652368769122316) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 891820484667686980) (lf 3514795) (lf 3514795))) (node (node (lf 86321998758028) (lf 8043591149838238384156) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 1103483072902791176) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 7969741118750436147220) (lf 7181475939) (lf 7181475939)) (lf 3350935))) (node (node (node (lf 139273) (lf 954848892238331932) (lf 139273) (lf 139273)) (node (lf 319497) (lf 7896107282434980642868) (lf 319497) (lf 319497)) (node (lf 972888033719779464) (lf 5903651732698609958920) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1071985919098699946) (lf 7453232287984164061210) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5436219409) (lf 117657073008694) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 1117021358502264886) (lf 11745452199) (lf 11745452199)) (node (lf 12396716465226540220432) (lf 972852292611670024) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007251) (lf 7305793449980110340134) (lf 2007251) (lf 2007251))) (node (node (lf 3825377289) (lf 1053958868151468043) (lf 3825377289) (lf 3825377289)) (node (lf 16711622837) (lf 9150566957436944203852) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 7010555458514021908492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3490073)) (node (node (lf 12819095707) (lf 8412616103305648078876) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 1103469879971020826) (lf 117111747322053) (lf 117111747322053)) (node (lf 130307497681093) (lf 7453376399873705295892) (lf 130307497681093) (lf 130307497681093)) (lf 3457357)))) (node (node (node (node (lf 548899) (lf 3244383) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 9150611967044938924060) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 1103500669249847366) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846534) (lf 7231844335302459260950) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 42334217805837) (lf 900814492802809900) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082649251) (lf 8486529193584326639668) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921925) (lf 6493992579054663139336) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090855) (lf 7305658338692754096160) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403111059) (lf 1053944576715079738) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 8855473085556978401338) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 6124994649384040972300) (lf 6107619411) (lf 6107619411)) (node (lf 2040055) (lf 7453313364872084783152) (lf 2040055) (lf 2040055))) (node (node (lf 102814874558611) (lf 1117012563684425818) (lf 102814874558611) (lf 102814874558611)) (node (lf 1432179319744348190) (lf 8855491114249139077204) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 14564368585) (lf 675621314274443284) (lf 14564368585) (lf 14564368585)) (lf 3260715))) (node (node (node (lf 7158066364012550996100) (lf 3260783) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 8486403088396713525292) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 6051198663690790535176) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121098341) (lf 7969786155846221561878) (lf 8121098341) (lf 8121098341))) (node (node (lf 385055) (lf 1116987273641295883) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 981894675969933366) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 7453250292487068925960) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855513644349823500462) (lf 6494019616045590200356) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136348821) (lf 1026930672914726923) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387139475112755220) (lf 8043744296414825070664) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531272257522516036) (lf 7453178237092054122508) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577847487) (lf 7674737348549831868472) (lf 16577847487) (lf 16577847487))) (node (node (lf 10477894764999764770828) (lf 1080992560946429963) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 104465954111648) (lf 9150666044325327929434) (lf 104465954111648) (lf 104465954111648)) (node (lf 12913148743045081579550) (lf 7231844334202947633172) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3408183))) (node (node (node (lf 13221666949) (lf 109960223064075) (lf 13221666949) (lf 13221666949)) (node (lf 126455045701766) (lf 8855491092258906521644) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912455614661) (lf 6124994647185017716744) (lf 114912455614661) (lf 114912455614661)) (node (lf 1630361895557480490) (lf 7010483408616565243930) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695919) (lf 1035926877187244043) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 1053959967663112246) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 7674728314962298044424) (lf 7449731143) (lf 7449731143)) (node (lf 132507124990128) (lf 7453277330577507614758) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1543675913) (lf 1035940071326973963) (lf 1543675913) (lf 1543675913)) (node (lf 93696104703966975552176150) (lf 8855473093253559795784) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 47834326425623) (lf 7453223273088327909388) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293453) (lf 7969930297422576746566) (lf 3293453) (lf 3293453))) (node (node (lf 4228128799) (lf 9150395794262824747036) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 1103463281961631756) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 7453277320681902964756) (lf 15369789635) (lf 15369789635)) (lf 3162439))) (node (node (node (lf 900799099506311300) (lf 1026906486276390940) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 303113) (lf 8633977045384704884788) (lf 303113) (lf 303113)) (node (lf 50033081294923) (lf 6789095448238279049224) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726061) (lf 7010528444612839030810) (lf 15906726061) (lf 15906726061))) (node (node (lf 14026940557) (lf 128652189450294) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 7896107285733515526202) (lf 16040452263) (lf 16040452263)) (node (lf 14027448521) (lf 6051198665889813790732) (lf 14027448521) (lf 14027448521)) (node (lf 2023603) (lf 7969885243834116915238) (lf 2023603) (lf 2023603))) (node (node (lf 5972959241) (lf 1117009264881107028) (lf 5972959241) (lf 5972959241)) (node (lf 1414164371814629418) (lf 8855491109851092566092) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 48934106603593) (lf 7453313345080875483148) (lf 48934106603593) (lf 48934106603593)) (lf 3293467)) (node (node (lf 10805829789) (lf 8855355975473992138780) (lf 10805829789) (lf 10805829789)) (node (lf 125907571875973) (lf 1103475378200330276) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099004218327990436) (lf 909808494898135060) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 9150638988642703196188) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 5903588682303826657288) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720617126) (lf 6272631657866327261206) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000834017453136398098442) (lf 954857688331354156) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8633913990596238000266) (lf 8855473082258443518004) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920104516) (lf 7969732104954111623176) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175194343) (lf 7453277327278972731424) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 1116994970222805003) (lf 14161240211) (lf 14161240211)) (node (lf 3691405331) (lf 7896125307828606435400) (lf 3691405331) (lf 3691405331)) (node (lf 14430150867) (lf 7231799293808627335180) (lf 14430150867) (lf 14430150867)) (node (lf 2023639) (lf 7305793455477668479024) (lf 2023639) (lf 2023639))) (node (node (lf 120409073901723) (lf 1080989262411497483) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564859) (lf 8855419057754612645974) (lf 1564859) (lf 1564859)) (node (lf 1117012018962530504) (lf 6789095454835348815892) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3440941))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 810742502000967812) (lf 9150503889449974857772) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5973286983) (lf 6789068426640514777096) (lf 5973286983) (lf 5973286983)) (node (lf 991333) (lf 7674674279463350894614) (lf 991333) (lf 991333))) (node (node (lf 1187975) (lf 900818890580885556) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 1080973869248479286) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 7305703361494888349704) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584210993) (lf 6789194542823244169252) (lf 7584210993) (lf 7584210993))) (node (node (lf 954862087519248530) (lf 1035937874786959432) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101716973625493) (lf 8855401035659521736776) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530437) (lf 6272613637970259607564) (lf 119311307530437) (lf 119311307530437)) (node (lf 1949886) (lf 7674755362948341383224) (lf 1949886) (lf 1949886))) (node (node (lf 1279039888305586188) (lf 1117021359777448042) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033730115) (lf 9150666049822886068324) (lf 5033730115) (lf 5033730115)) (node (lf 14564335777) (lf 6272631656766815633428) (lf 14564335777) (lf 14564335777)) (lf 3440955))) (node (node (node (lf 188423) (lf 810733698323546123) (lf 188423) (lf 188423)) (node (lf 3825524773) (lf 981883680853508148) (lf 3825524773) (lf 3825524773)) (node (lf 114912455614601) (lf 7010438362724686807048) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307900137643) (lf 7969714100451206758426) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 2214731789) (lf 1080962874132037643) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 1080983764853276726) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 7674737322161552801800) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 7305739406784581795878) (lf 974931) (lf 974931))) (node (node (lf 3825475607) (lf 1080976068271767563) (lf 3825475607) (lf 3825475607)) (node (lf 3825655861) (lf 9150666034429723279432) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 6789149493632830849036) (lf 119311441748167) (lf 119311441748167)) (lf 3244303)) (node (node (lf 6375596059) (lf 1116978477548355612) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 1103464382010146836) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 7453313349478921994260) (lf 15504007331) (lf 15504007331)) (lf 3293511))) (node (node (node (lf 1138699) (lf 1053928084040663068) (lf 1138699) (lf 1138699)) (node (lf 466953) (lf 9150503893848021368884) (lf 466953) (lf 466953)) (node (lf 99740291233317385855918090) (lf 7969687068957837836296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676941) (lf 7453313352777456877594) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879587985) (lf 136348502523958) (lf 11879587985) (lf 11879587985)) (node (lf 3288702993) (lf 8633977048683239768122) (lf 3288702993) (lf 3288702993)) (node (lf 132505178579145) (lf 6789068428839538032652) (lf 132505178579145) (lf 132505178579145)) (node (lf 1108019663920054450) (lf 909818390502785062) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10330573028833030750228) (lf 1035945568885194763) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 105015911276715) (lf 8412679184486756958292) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973401673) (lf 5682272796012252938260) (lf 5973401673) (lf 5973401673)) (lf 3473693)) (node (node (lf 10805813393) (lf 8486457122796149047324) (lf 10805813393) (lf 10805813393)) (node (lf 125908377182341) (lf 1103496268921569316) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927751) (lf 6272586621870053474326) (lf 7449927751) (lf 7449927751)) (lf 3424597)))) (node (node (node (node (lf 1335431) (lf 3506533) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 981879282806997036) (lf 29140078338083) (lf 29140078338083)) (node (lf 8486430125394151096454) (lf 6493884492663606050824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6913040457) (lf 7969732112650693017622) (lf 6913040457) (lf 6913040457))) (node (node (lf 95118293049477) (lf 1026915282369413164) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131661) (lf 9150666023434607001652) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920055308) (lf 7231871349203642138632) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175194287) (lf 7453340377673756033056) (lf 16175194287) (lf 16175194287))) (node (node (lf 5704491029) (lf 954873081225707592) (lf 5704491029) (lf 5704491029)) (node (lf 12550824099) (lf 9150503904843137646664) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 6051225687487578062860) (lf 14698602707) (lf 14698602707)) (node (lf 991321) (lf 7969885249331675054128) (lf 991321) (lf 991321))) (node (node (lf 8043618172539944263818) (lf 1117018059967332363) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 8855473100950141190230) (lf 12819325087) (lf 12819325087)) (node (lf 1558295504352788506) (lf 7453178241490100633620) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326257))) (node (node (node (lf 9463472261) (lf 3539315) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 8043744281021662281772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 7453151213295266594824) (lf 44535120437257) (lf 44535120437257)) (node (lf 925769) (lf 7969849206241004863510) (lf 925769) (lf 925769))) (node (node (lf 1302667) (lf 954862082686615563) (lf 1302667) (lf 1302667)) (node (lf 792728653582860428) (lf 1080976068271767606) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 7305739390291907379208) (lf 1695823) (lf 1695823)) (node (lf 925745) (lf 7453313358275015016484) (lf 925745) (lf 925745))) (node (node (lf 5838725143) (lf 1080973869248479243) (lf 5838725143) (lf 5838725143)) (node (lf 1098979476296204436) (lf 8634058121173113978952) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1098997070630109380) (lf 7305631306099873546252) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195139) (lf 7674755366246876266558) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 1117024658312331376) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 1103463281693196296) (lf 14161584323) (lf 14161584323)) (node (lf 14497218720) (lf 6272640663966070390804) (lf 14497218720) (lf 14497218720)) (lf 3211583))) (node (node (node (lf 1237127) (lf 900805696441352220) (lf 1237127) (lf 1237127)) (node (lf 3288653833) (lf 8633913994989921583156) (lf 3288653833) (lf 3288653833)) (node (lf 119310502109321) (lf 7674521149379438624776) (lf 119310502109321) (lf 119310502109321)) (node (lf 1071986469458690250) (lf 7010501423015074758682) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 3288473609) (lf 109960223064118) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 1053968763756265526) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 7674755336560062316552) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 828753597209968678) (lf 679987) (lf 679987))) (node (node (lf 5973155863) (lf 963886877818667092) (lf 5973155863) (lf 5973155863)) (node (lf 8120639543) (lf 8043744298613848326220) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415255) (lf 7305676342096147333132) (lf 135804250415255) (lf 135804250415255)) (lf 3227925)) (node (node (lf 10805829787) (lf 7527172387765978988572) (lf 10805829787) (lf 10805829787)) (node (lf 125907571876035) (lf 1103483073708097556) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 7453340371076686266388) (lf 1876069) (lf 1876069)) (lf 3260747))) (node (node (node (lf 614411) (lf 1116978478555529244) (lf 614411) (lf 614411)) (node (lf 58827831894059) (lf 8486457135990288580660) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416439491) (lf 6493974564656153624584) (lf 120410416439491) (lf 120410416439491)) (node (lf 1957999) (lf 7453340374375221149722) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 918836583665713163) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 8855392020763685584954) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 7453151215494289850380) (lf 16174948553) (lf 16174948553)) (node (lf 2007221) (lf 7231952432688632627242) (lf 2007221) (lf 2007221))) (node (node (lf 32437673631771) (lf 1117010363385823243) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466155454618) (lf 8412697198885266473044) (lf 104466155454618) (lf 104466155454618)) (node (lf 8120901717) (lf 6493929535256949604372) (lf 8120901717) (lf 8120901717)) (lf 3211553)) (node (node (lf 2617548835) (lf 8043744272225569259548) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 1103489672254357546) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808365607) (lf 7231817313704694988822) (lf 61029808365607) (lf 61029808365607)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p28437 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x404c7554f0d86da01f41678f0c9fe305547484f0d8eda20c43c7828502aa053c14d8e911fd637123c6d07f21020b6403d81d51e1a3bec3c1c25f195d102683e840920fe3b3c7658ca31cce388c6ac82cf00fa0db406f81d500660a7c142878b0f22211c40987550e9e02440d48e911dee1d8602a82cf20d63bcc0ae875b8b6e3bd2204d08320fa3fc403d81d508123b3c7658d59059e0db414f87c1050910260ea807b00b20b643ad8cb91df638b46b4836d0406041406a8033050e1e343c58841108e1d043b087830eaa00440a1824901660ecc20485470bea12fc78e842580c610923adc2d903aa01ec3ad8f0d86da080c3e2c2870f831e2c42387bf07211d6e7158caf01be3c3408282d900b2075403d838f0f821f1442088130ec21d6c0a185ad01653fc67f890839cce420663a825f1ce53fc6841807b03aa42040ea807b05b23fc477d8e2d06da080c0828187207f40ec1434ff185b2097c0ea807b195e31741b68ff1020a40fc0c350858d221cda841d0831cce0d1c700508380f6075483f90819d9e3b2c7118d59059e0db4082829f030e0a1481dd03b0ed941fe1a38e2d04be317283bc25d20ed41f6771907b9e2a41e612f8cc8a0ef098c65c50758dda1cd2839d0731c460d0c76c5073868e0d0471a47e18f8e1f82838c1e101a13fbe0798feea03340641434f69810a3da2837c05d008601ba836c831102216c2835c0e7098a02ca3acc759016541a601f8f82a0cf00fc02e8786a0cb010c7c15063834a060a830c0431f31417e01f8f98a0bb03ec26a80d0a0b7402c04a5059828a005c7ed4075808a01d282bc4ff0da9410e1dc9042a0ab07ac2de505381f6413a828c7d10fbb211c3ee504f810a0b7c0684487810e121a184c30901a1122e043848aa09b1af4274504b80c20b840685049887e138a823c4fb0da9411601980948ebb1d7405950438c8e11e23a9c75301653e260268f889fe30db41c547c390621f0a39fc01101663fc439f4ff7810a3fda3e6c8410f99410610582c28fb31f1c3ec503f8f8a204c3b7500ba01602ca81ec75501653fce1b680b31fe6060a7bcc0b309d23de43a94fe7820e3f92424c0611fcd1ed642487b4a07720c43c7503980ba40de0208fdaa04b017481250358fe61f1c3a85033850640c6048902f8f22204c3a7502d810203b415b90128e8b1d143f949f9823a04844fc424b85c2092a062c0b9018a40127f3c2e11fcd40ae3ad80b2a0530c4c194502786260dc2812c0f32009408e0fc83aca0430c4c193501f87623fae0758feaa03b135c068500981d240227f2c05f1fc9406e19b8236a02b0c4c80a501981663fc43c54789908a1e2280bc8410f05400602b80b32002050a80ac3271fa20dc23d9c84b0f651d36423874ca02701240515011908e1e2a807c1f9076140360e581a90166024c805c753108a1d2a804c081007e028a3a2c0b30e8a1d723abc75701651f4e42087d2a00f0ee42a88410a00b0104035406d808201b2801c8410ec140063b088410ead3fae04081bf1fd53ffe1768ffd80c2092a7fdc8310ed93fe6423876a9fef082c14c47cf908a1f3a39ec4c300b6075c05987530e7a3fd63f684e29fe71dac7f8c8470ea9067e041819e8f0f03a40354785820e05123b1c76310621e12120c08504811d0e3a187869fdf00fc035424185d20a5211cc239003209027f6c45f1fc5068e041810f03453fae02380a29fd301841768fe78412092a7f2c1e902893f8e02e80709fc30184176820904993f7e00d802d046d3f760228f709fb703c40354fd98106068a3d8c6970e650f9e37e83e70a7d1d263a487b09fa33f443d94fd78426085437b47238df2164c3914fd5830206c23d1c8490f453f4e106802e8f5b212c3d64fd190961e827e7c50d0a613f360a0834c9f970c44123834a907720ec37047758eea1fde42187f69007200c42587729f931c3c39947678e1e1c9637c87248e8f1d1c3b34fc78e1e3eea7e2c0690aee31827e1c4fb0d993f0640488170f753efe3fa8fbd9096200a7ddc6f90e453ee63fa87ff90961ffa7dbc37f07020c7c14945dd8bba1bda7dac3291f671dd43d2c8430f493ec6185830301a11776014802b0bb93ebe10c82eb05253eb60fa809b03893eae372872c9f530ba41484fa785ce0a4a7d2c67707e212d27d1c56f1f43142c2974f9f802e00ac1fd4f9d86fe0e0c042820b05d20a4a7cdc39706fd3e6602e80f300d53e5e19a810b026515a61e185689f2b021c26c83c30915338e7ca8ce3086633627cac447086e335a7c9c063083e1c6420e406d80ba03c40364f918faa20c43b14f8f86320ce27c6c0c3019200ba106c20d041e1bda7c5c06309b210727c4c3370265291e339867b148d3e1e08685289f0b1bac37885649f0703c47c0c05d00d52036422880c8e5316543944f7f8df21c3c3934f7d80ba03cc0374f7b89c61f3c7bcc8450fd915a604384d90905158e2b486ed0ac53dde2b285630e323dd27b7c087077a3dba7bac4d500c6113c1dd841e9ee7017426a8457083d3dc602e80f508ba01b27b7c4a109a6120a7b6c4d508ae10727b5c235045a00ba7b4c2eb05293d9e10882909ecb11c43264f638dce3d8633d872c9ebf11c42cf4f5d821a045c0e14f5b89de14040684f59822e06727abc6f10dda185430782ef04953d5628d851d005d094e10882e704a5) (q (ReplayFast.packedGroup 6 0x410a2dac4d10b69208e2659006903b018c82e481b80f2411240bc04d20351ca637c8728812b01e404a428380fa0a0a0c2c07b0309061e03d8186881b016c206409180f2024223ac07f08e9102e02d840a8823016c208440f80b6103a124c0590491050e02b814288e701fc239447780fe11da049c0790125025e03c8096850f01f4143447980fe11e240ac05f2009204e421883a9023210c40d4011908200423edc84110451d7e420875e8ea721143a947c9908a1f6a3dec7c90f791eae3e487aa8f3b1f243ce477b8f921dea3b4c7c90ed1202640b88088ff7205c3fd47e9902e1fa23bcc8170ef1200641b88288fcf20dc3f347f3906e20723a0c84b0e811f1e42588248f231f1c41a478b8f8e20523c3c7c70fe51e0e40988328edf20c4408476d9062200239dc84d0e751b8641f86e08eab20f4370474190721b82008c74100210e2e1b681d505aa0e2a3a7c1cb0ed9092e030824a8e471c443914727810a3eba2f9c0851f4d17c60428fa88bdf19dc52345ed809a3e5a2f5c0631ed9120e04384828157020405540a78102029a2afc6fb0bd90cf637f833c890b021c2424489810e1222127c061049d0936030824c84a301841284299810a0a62148c08505210a4e0428292852b021414a4559810a3d9a14bc085052d150637e8540883f018c20f414580be05120a5c05f029501ce02e8072814b020405240a38102028a054c0810151052602f8148828f017c0a345458df617aa2a1c6fb0be514fe37d85ee88471bec2f844218dfa151220ec6fd0a7d102637e854280df0174037433b8dfe0cea19fc6ff067d0ce637f8338871f1be4393438581063d620cec0830339066e041819a8343020c0d0428580c61082129c0630845060e031841c818b1bfc7c740b387863e2a038c0431ef901ae030825280630bc480e400380d6000c7718f151cfe3c0c02c82cd00f6080c0628e9f0396038c0c18d73053e06a4141878b0f22211c40987550e9e02cc0488031006600ec0388cc883073c543c39078818b3c0c1018e7f00f63c5416687851bbe03146b980d9053e00dc0d59032818b41ec02f838e800701ac0628385030639cc65c8c091d9e3bec6b4807b03aa0b641b6820301aa0a1c3c888130ede41dc7838f0f1e1a3a5c0d4876d0006373c14d82a11d760cdc2ac8f708307060c142840914be1e0a2acc04d020e017c0a28149017e15742ac855f0272083429e823f005e173c1e64a5f8406097c1678c871c7a3092204c07b059e3b2c6518e911ab20db406f81a900660a7c204418397c2060c142ca5f1ccd060e3c281e1059e017c0ea836d03060514167820301fe1e3412f8c3f035630920c1c07d1ab2371414f810303560a1481d81828f0b07843b0c05f0f090e16062806b0ec239cc65c8ecf1df601ec0ea836d00aa0b6410182870f161e4442388130eaa1dbc1c28e9701ba02cc3b68dcf020e017c0a48f25099a3c742ae8f7182de3c8a3b6c07b0206069c0c1438580be07840a2801701fe044408383850ed91d86062876117c31e0c76545d98bb200ba3dfc66d0e591e663d3876b906e1e623b0c0c500d61d843b587bf14bd1dae03e82cf00be328c7338e9101be07541b681611b8a041c0a2814901723bdc5f088470ed61e2c1439013001a418a5f0c0550eaa02cc2668eeb0aba05bc77a4761818a01ac3b0820303c20b3c02f8145002e03fc0888107070a1db452fc25f18e91db6075808106da1e340d280a5014619ec39686ff0dfa1b945f0866513f2297a3b0c0c500d6328c73381e100be051407f801700520db40ea8bfd01d601f4167808104d23aac3b081a503061db4418878f050a0a6c0538f3d84763cee33b872c8ec303ac04080a51ec2028a062c06b00be1d847398ecf1df601ec0ea836d05b2080c143879110261dbc3c38d691e0e3c3474b81a90f1a040c0628dce9e1b017c0f081449e0f01ec07f8107030606ac6e7476180d609843b040c5818a051271ec0d9053e06a400147c58f8a06a40d38cfe8f8b35040d58db28f7f0b3c03e820306da0a1c3c588470f7e07541c6400380fa0db4143879110261d3c3c6800301211e3603e81d506da40fc0c14761859e3b2c733807d03aa0db43b08e9101c61e1c6ac829f03520a143c888130e9e1dbc7864787807e017c3c3476180be078482c4409a0620a12035c40900d63b8c78a8e7f1e0638f402c82cd00f6074c10187611d3e038c8338d73053e06a4141878b0f22211c40987550e9e02cc0488031007601c679d805d00e23dc42298f3f09863cf23b0c25520ca3b021c7c03f1fb501ae0358e731d9e3bec716807b03aa0db416c8203068e1f12035c2cf20ce1d8402c838f1ce238ac6b080d904aa3acc02190651d2a0564785807b00ba01ac03880f508be11647848f051e0e125401d84c320190e3e167807d04060e3c7008d1903aa0db406c829f050e1e44409874f0ede1e3470881a91e1b024400181828f1b419412a8e1c871f080c03e82cf03b20d1c3c68d2f053e0a0c3c588470f7e0e3a3c6c34703b2080c03e82cf06da1f123b0c2cf00ba3b2c7338e231ab201f40ea836d020a0a7c142879110261dbc0c181a903563a4481b8dc4881341f4204878d1d9e3b2c6518e671c4601f41b681d5020a3c340c18ff1034a01f416780eb20263bdc3c588470eaa1d82809c07d01020a1c14282010536) (ReplayFast.packedGroup 6 0x309402390251796211c396475b84061e343ad90671d411d6e02e8fef0f8a0e846d945db84ae0a1c00680030bb61d6c3e0878f190d1f0606988148f1f039466f475b9d3e080c833878c84af095c3ad903918e91d6e41b82579f4e0034001825718ea39dc8308dc484af3e9c006800304ae0e942db87c120c2419c3c78dcf2091095e00183a5050e000c006875b01b63e9c3e09061198220fc12b8d4e998300347d390670f812ff623080728bb70a1c00185db03d6039474f905f19bd176e14385db190e419c74f45db8bb620de00688370005176e14380030bb60a1c00680030eb6036c1d383a50f82418470e906719fe054441f4837874e0e9441b483f9e6e036c6b74837a0721f022edcc8720be3a7a143c00d04ce0a1a2ecc5db0bb11e263c484c5099a3d2a3c4cf5309863d32304c6050c121bda1c6c7c307190ade1d38feb037e011c15d82b71d2e0e2e37e872c850f0034101800307161e2463a8c870f1a0a1c66087c102ae3f9c62e428798ea20dc16981cb050d20de1d08cc88f1b321c61f904502c63a0441b4789800603cc006884105a61e348308e551b3e398482f8d2f035a1e223c6d06105a6080c3c690670f8a20fc3c48dbd1d0e058c75f483f99fe35bc0b18d408f1b418402e8fef0f8a1e341d0883e871700341698203000635d41c58bfd1c4631d2740c3a11981388e1d383a50f812ff65fe8d9f074e39dc0b585b71d05373e793816b1e8135d6001800d05a6080c6ba838ba0720e2c63a47c199820b4c10187c119910e2e1d2838b199135d6001800d040601643ad8d7518ea33841d281d7098a40646644d75800600341d390611aea3f6a6e2c2571cc135d6001800d17fb0e9c8309067074a0b4c824878f1ae6373c760478f840640c412b878e907f35cc3c48ec08f1b1e343c781030f1233fa3adc20319be3a046f69069074a35d441f8f3e801b000c733901b194601543ad8e9102da03740b0816f02aa371477a8e23020e3f9c7718ef7001a1334775855d029120ee1e383c50ded003674881cb203200341008ff31d560694816883a8eb7406c6518bfd00063c8c07080d51de6356478781690eb53c8e001901b1946416c6e28fa71db205cc0ad8ef51c46041c0f081470aba3bac21d901b19463e9c76c81731dea056c711800320b637140838ef703c2051c2ae8eeb099a399c0eb854700aa3c8c82ec07d05aa40643ae800f0fb2102a82dc167074e3b627f9c07d05aa3fca80cc07d05aa0db480c501b800603cc420800320c23aac10080f31cce3714081905b1d2205340d38e230f1a406c771505b800641847558dc51cce08048338d59107e3c8a82cc2e50e6d3c1e783836ea00f419412d8eb29fe3135420f48478576211a750d00701ae3fc274fce9f01ae03946ba4e9f9a82036c7504db39b66040c3c68d7301ae3a7a6d9cdb301ae33fa41bccc9106e30fa824cdbd04ae375a822cc3f034e321a821c69d0e6140fe1728732a07713143a9503780460512708c7170e6920ee3e2883b1a3206a47084e9b8f0e13a241dc1a5206e20ec6b781a91d3540de6a781a91d0d40c68188d6e8f1f353c41f8dbc850f080c1b682870f1e1f0c1b6838ca06719b43325031907e375a817c6a70e61406e7f29013802e3e02806c5cd0a89401e1328e9aa00b1a443314ff184ca35ba70ece3504ae38727edce6104ae39da1c5c36d050e0e2c3c74faf80be41c27d5c45700dd1f061b681d506821f021c5c7c307153ea6365872c87170e9c1c5878520e53e9e1d380029e470e947714f0f9b8a3c3c7f54f218cea0b1278ec39501a13c66339872c9e1f0aec3964e97826a04f408583389c5b0ed420546938d26034239ec547028d00c60f4805f0061000e39e8ecf000609947874dcf83561e226b4c3c107fd2f862e68664907319a4332400380062f8439e8ecf1df60e8c41c8d691d9e0b4c7398e970352035c3c48ebb00f601640218dcf1fce38b47c08fe301ea3c840ac8f2308be116478c8f1d00763e9a6e7cd691d9e0b4c7398e970352035c3c48ebb008601ec02c8dcf006e05947c08fe31e4603d422f84591e423c6478e8fa7892a130c419478985421e227cbc7591f1f1dbc2d9473d84c21cf27c5c31306dd3df624a80929ee30ffc33b84b88e7b399c39e8eca97c3419c5f088391d9d3c9626a818297c3419c5f082611e493db61dd83fa9ecf00b41fe4f598df21cb2792c73d1ccd3c562a881429e0f1ef43704ee98776109273fc5470bea109271ec7410f41377e1da840c9973135421248478962029a27bc4f70da91d2e1f486771f56151239ec0030e963a4442380e303960b2c8338d59053e06a43c48eab00863f8c7c080f51de61cf46e28fe71c46015c0ac8ef508be11647748eeb0076125426188348e7b109c0b28ef508be11647748ef71dd6125439e4c0981de12bc053484b87760ffa41ec66f05851e2601c8201012240bc141474b8596212c6ac829f01b2211c07890391b8a06ac01b80910e961e241418201107a3aaa1e0c3c1077e1bda52fc049057a12cc0534a47857a1cb2426c1d70ea5212e833884784ea328a422c7170e61210e3d687a0908301047c0483f835620da41ec0431f0120ee0838f889073099c65c47c18f820a1a41bc1030f191cf603d873c906b01e482d483381ae40323c6c2d50f1920c6070904890531314274482580fe))) (q (q (ReplayFast.packedGroup 6 0x19d41614d95810202140418d231c9206b46ca509b8302261a2d5c0870106147c2d55005810e1d6c44d4d3b810e02148024d298102020c694909b1b5a06ac69d4d299a52393a853c2b90619429604080831c9a349c0d68d96a1471bfc39650a18046005437f86fd0275427e383831506b20ca4421834ca13b1c4c1c74d998e72244a694cd99035a34a284dc1a7035233e26a1c1ab1a854266338872ca12f012c0535095842e086437b509380fa0b2c815509184120932847c603081d423603f84cb0ea5422e02382af81da0abc053508981ee421e0f180d0894f129c39650838b4a3dba840c4dd04a541fe16f8293061a19a432f507d84160a42789c3a707463c4a83dc6350c5e2d3a83cc6230c5218745a4435180be0d4283bc51f114137362c285171b9941ce2e385e49ad301446b450718922123c67d506b9a06057467450698cce19b424150638e2616347dd435180c6158a1a4c3490db20d4282fc59b08e5416e0268138a09304547ec504580a200ba818c3050cf602741615025899e17dc206501b819e02f4126801900dd40660f2810f028d3d0626c8f409b670dec2f8449f811e127c6d981b4a00f16142c583fa9fdf0aec07680a69fb73f6c31e863315253f6e54f8fa78c6e2a421a1cedd068638927c8c5c50e813dd628f85a4827b04240cd4137827a005c09b4f538b223bda7a6c5951ded3d2e334872c9e830f0c20f4f3f8cf21cb2793c6710da9233e2e8822b0abd100e467849c87f30fe400d84029e4703bc0534f1b8de6108a77bc5190a813b8e23e875a9d0f0c641c14e718a3210226e7c231067935d61f884089a670fac21043bf8de2157c2a28051077e0fea4d5c5170a8126963e3879493470fc421149919fa240a24c2c28d070525de3fb87b692cb173432f494f83f20eaa485c47d0b45233e3e387e29143064c2d248518ba200ba096c12d081112662e885cf005d0dce28c85a2861321441b98807100219fc18489a3093226944d588cf0cde2282467c373100e1dac03c807d10e30be4153430980fe01f4326430186020c2224cc49910a30dcc40587bd1dc61cda24cc373100e20046e7437380f601fc1b985090932167c4c244999ce20dcc37687310d221a7434f873510a201dc03d807f00f201f4292851f0a4e10944bb84990b4e121427d85bd03c635d46998d2d0aa2051c68444998a4e1bb4398869d0d3e1cd42d081e7126a03440cd850506f616f46ba8d6086e739c4428807700f601fc4678965093221c46e289850b4a0dcc0c689350e6d0dce1c3849910e239c4428807700f601f42d28193031a242c49a87310dc63a1c1b949358d3e1a7406881f10a0a16f224cc8cf12ca39c4428807700fe01e477b89850b4a264426f84f30a0a13fc27d8935129e0f4424c87e50fee3e8c4bb87170e6a1cc40f38e558d3e03424c8ce710b7a07ac72a8e7100f601e437186fb0e62264434881b313461ddc4008e94919f39c437e8f1b1ce21bf446787310d3a1a7c428807703e216f40fbc6c50e5907c60fb81f101a1233e37786fd1ce2233c78dc8711cab1cb403d807f00f219cc72a894f105a20ac3bd87e9093606cc26f9054919f1bf403c807d0e5a19c433a8e5513222284416879d0552087411388cf1e0b04bc19e4e879ce21ee44008e550e593a0617886ae9ce3269403f807900fa3bdc4c28f05129e3a042d385a30dce1bb439a873105e219fc74389a30d5e193426b882b0b721fa424d84e1126a16547384e8783ce0bc4428807700fe01e403e86a701a21cb432a8d6101de35d42de4e81934a3a1c74087310ca626ae39c8f5913553c5e09181b49e1f1e741544e87934a3a1c26d8f0e9e0b26947438f050b4611f423d89a51e1f1abc1788e810e693c1637687350e620bc4782847d08f61aba782c6ed0e6a1cc4178867f0a123c144b2807b00fe01e403e85a71e1e268c357864d09ae209c41685bd0b721fdc3bd81eb0ada14bc1e784b7037606cc4384f0f8dce1efa782c9a51d0214642d186fd0e6a1cc417884db0d5e194c3964ef780f601fc6e2859f12ca142428789770e2e16142b085b91eea107277ac30707593bce3d987729dd70a343304ee380f601f41c38373072e242a760c28d06f93afe18983749d430bac74fc20b05253a5603f807d1c453a461cb87349d0f1cc4740c70f1ce31ce44d54dcf80fe01f433f86911b9d395603f807d0ce219a44c889a31c47171c3274e1d8cea1cb26e7c64d1345373609785409b8b14342cf4dbd80f601fc03c81af093636ce3f387769aeb020407580d09a830eec22881829993012c0524cc18e9a1f42643c0570aa2208c7c8814297c31bfc37d823c9797174c32f444397963c7c2218f16979710bc21c8f1a907f00fc052483785ca1b24419c4d70d5d1f160f2810f03351f0633d84ba8f1f1ad42fb86888f1b045418c819a8f1307940a2475b8a3e168a2edc10903be06e40cd4287847208ec18d833a84af036c01d8495012900f63358be0801b066c0cf81170b45000e001800d1d9600f41338cae80cf0c340678506807b39c48038e9520c23acc079805d00f601648128fef1b9a3e040398d6102ca053401e8017008a3c2c7158fe51e0a118422c8f030f123c2416c8495106500361438067050e000c12b800d18ea395402e80d71fde34ba006c257050e003400185db0eb6034c8128c8701ae) (ReplayFast.packedGroup 6 0x21401280830e5a1b9c37f86e521422f842d4866510b2205c4648873130d216600a802517c21bfc042885910ee21ce110827d17dd205e040808303022f445ec81ad17cd05ee72f85ab016a2104012829b102e03047fe8081010605ec42d88e9030221cc471808f1182347a439c0c1004a3ff414d80b50cee19b433988eb061a21ca0bdce5f0b5602d442080250536205c45988bb02f621cc33488e710c625240c0822318e1239e04088e710d6262c04782f904463522473c8d111c31ce443e48d1810202140418181011e31c4692829d1a4505ee45d80250536205c05a88411cbe16ac45980c107420c3436386690e661c540bd862b12a105ee04288c504fa088c0bd48c58102020c43b834d011e088c68f48bb804a0a6c40b80b51082397c2d588b302360304043808511760e8418686710cd225344c18e2b132922ee45980870102021404183ad070e22ec01e8669129a21bc4c18999011e060417c8d249177020404188bb04fa21dc4aa834d011e31c4460cd2104b2305245dc31506de1eec3bc88bb0ce21ce446048bb90de22ec4c148c190fa262c45dc085010606040da8df318e122ce14d80c1016a19dc3368673061a21cc39c899890e702141118c71069a09f4391ceaf191a097c751434da13621da0bace5d02e905ee7588e17068e3a8a0bac0c1004a3ff41b3903702ea05ec1a68723023a22ca391c01506ce02d47c085ab0106047445a88c903021c8c0a08153029e23142c48c768e47020c6fa8c49048e01a4468872311750d360118015026603040128ffd016a3e0442d88590b22230443481411f8a2184699872310de08f44398225048e38520bdc175004600541b3813306a640dc042808302f6216c42e8859062a0ca43d087ad0b220d3443488c18e263eea1a6c315069916ae043808318d505ee0bd8175004600541b38133018200947fe80b51f0240dc04080830b5616444d58905028235ec61490bb04be0e9c6bf45ab82f605d4011801506ce04cc7a98d9282f705d4011801506ce04cc05a8f8106a640dc04080850106237445986d706260ca43d487470ef216ac0bd81550b22310a0bdc1b102f6060403488e91e9a23822d5c56d02b23bdc0d8818111d105d6011801506ce04cc05a8f8106a640dc0408085010616ac0ba88dd10b622cc472831306521ea43bc87fb0dae230485f90b311ce021c286875b11d1230642d8087010607ac0d8818111d21d6c2d488e70a1242c236bd0b921760e8c6c145ab8b56047c08e88c08b572164090886682eb05d4011801506ce04cc1a99037010e0214041890310ce230418a83290f421eb46c9875b12be0d36386814121720d320bac023002a0d9c09980c1004a3ff405a8f8106a640dc04280831b8e217442c831506521e843d487ad0ff605d461c86d7185205040ac88690a6214342d5886a8daf0c540aa816f21720d3436b8530987336946168d79068e097c6d683a11b5105d618a835306ce216419487a90e8e008c00a8133016a3e04042808303d60e8c0ba806910c2165461c90b69b8f008c00a8367026603040128ffd016a3e041a99037217a22d418883290f521d1c3fd90c103d60e9c1d1817500d223f42ca8c391af6097c6bf4c399bc205741a38dc682eb05d461c8347186143060438081010642ec0a089050eb6241c28690bf8a6205640ae8c2ca17b008c00a836702663c0c6c950bb9aee33a40d48d789b2740dc1a98367018200947fe90631b2542de85c8d829bc330e40ae8de0a16b38441d185ba9b270c540428083216e0ca43d090b5217205041a389730302364a85ccd7d06da35da85bc083119223140c081411aed42d618a87ad0f660dc40c089731f9b1c347e650b38a1642c62b985308383246481b81c11cba220c857c1811f73263c781c0870106169a765c70d028215cc08f85531cdf3ee42984e5f8046005409a4e2b84fa11c47818e2b068e3b2a72ec081010607e40e24e4f8b8e09f4238864e9c9714c4723c3291bf31eac3fe4df3854639aa638c081010a020c68f8e5b053e3972635c5190b510706635888311f203040128ffd038222c463880810106071c19b836898e302040428083057e0e9c0e241c1816a00540e08f811bf1070663880831c8e0702638c29b010200940418817038d070614d8087010200540428025010637cc40b823b038200f41d189b704fa39ba635c353010e00540428025010631ac14d8c711c96087480a88db066e08ec01e89b704fa39bc1d18d949c9731c463580c1004a3ff46f9c0b50102005404280831f0237e468f8e5f1be6396c634829f07420e8c0aa8e4a9bf3021c04280830446268401e89b704fa31b412c8e6298e331ac47c80c1016a021c00a8085004a020c6fc8ffd1c8e088c4d0803d1f0226dc727827d1cc531ae4588c6b18e139662878f5e9c8f39641a38df298d722c447c80c1016a020400a8085004a020c6fc82bf074e3e047fe8e4f1c8e31ac0aa8df49c9f0d1c62482591be537e606080251ffa0e1c47c808101060da419b8df9074e37f685683471aee37c40d68d089bf302d400a8f81010638444c081411bea312412f8df898e302d40408015010a020c63882c30cf219d44d08633137d31c61d083a71bfa3e04727815518e140de05f9036a15b02040418e471b2606b469050ab8102005404280250e5a42a65f082c49c93)) (q (ReplayFast.packedGroup 6 0x164409a88970a16047c0a08ecb1aee36242cd85a71135000e0ba834d1cba40dc001886907ce21dc13e8f7f016a008c00a80850b22165409a806f028235f4714816718a10f9e1a68869016a021c0138023002a021401e870f10de0e3c2c8859510ce04d4430806f07fe05041ea8d8518b2059c718400382ea1c8c1a68e5d206e224c2cc81811efe020c04083e7011e008c00a80850b22165409a86d70b6e1d54001886b12aa251c13e81411bed21ae0438081004e00547b884b6800702d400a806f010e009c04280830c8a00f4431800307fe251c0a0886a912705d41a68e5d114a224c13e88a90e1e0e3c2c88863206e02040118015026a3c0c4b989611292023c08f814119d122a604380830b4e261a452c387113f1c3c39a4893869a0c541b787b70fee1c3c781838f12e616444b08889823e42ca0bdce5d0cc605ec0ba90371162220c4448fb91162397444180c1010a00940418181112626dc13e8e6d1bee0d147fe8e62912719b41c58862911340dc060808701020214012808312ba023c444827d136e3c0c4c7818107ce0934447c5d30d42199a444c081010a020c8578d22910f0e1c3d8c7150f6121f61c387328daf020c04083e7215a42941a286d71aed21ae040808310b6252448e859b1892380c21f8dfe90b7216c68d848f1a2d216e24884931c85216638887248eab39f470283451cd11c8e06080251ff9198e0bd88f902ea40dc3aa86630b223dfa331c8e51cba216c0c086f9110e02d401180150106198c387838f0b2a04d4037811f1856056c6bb434d8b1a42720bdc17b1cba0d3442d87230eab3c0c47447238302020404280830e7223d444488ef04fa348c047881711c5198e0408085010639b4693827d011e23bc3df88e2869b40dc0ba817b069a198a2d5c5170e2e15921a6ce5d10b21bf472e872d0e7216ac0408083069a262c0c0872304fa26c43368959011e0d746934723810a020c3aa434d8cd219cc1a6466382f639744358175206e3c0c3318739010a020c40b8863131626c40c0827d0ea9198e39c80c30182021c0408027010a0094041872312b2262c04781811a460f9c13e824d13621a842e990690cc51c8e444834d911e21f41a6827d0e45223e042808311820d744aa827d1cd921f60608081004a020c0478ffd07cd218e0438085007a0204013801510c521ae0ba885890c719b448048598e7221f440b8f0310c621ac42c8877111319a469d4859810e021413e847106ba3c023aac35d1cd91c8e0408085011e0d746ad43e79a4e34241a28d2083831d543fd852e82f7221c0ba817b06ba397442a81c107cd11766d58d97035233da1f3c8930e7222a41f3818112250f9e0438081004e00540418d271cee124c2488e751cf213fc1fd41c1902e1ce4454417b910e05d481b85ab1136021c040808306be397442a81811a4e39dc6fd81411132145c2c2841d1cf616040ae888f18de0f9c22e8893092239e20bad03702ea07040bd888910b2221c06080251ffa1c8c72e8855010e00540128083113e225c37e85ab0e5a226c0c087391152205c33486711126229411d84711cce398412a8e72913f0c543838087010a1ce445488171126243c4898181129a227c3fa8fbd0e823d7c2e18839114925362b68571216a2262489cf031135243e04380830a1214342d4889a902f19cc40b4901897612e427a83fe913f047c29890b30a1a401444c472390b202d4060830d074e0e840128ffd110e397442a872321421cb43388637113d216639c885911d719e4470c6fb0e59216646688e08e472164694836d0e45239e2c7841c91c318dc4cc48d18fe61e9a444c17b02ea07044448d99119b020404283071c9122d6188811d065121ce188832882f705d40e0817b1cba21744688e5f120621cc781890690e7233400a80250dfe1bec5f088b510e6048c5ed48d18dfa16ac48388cd8e5a0a6c0438081002a009439c89130cd219c4339890f121208ec4808223011e11c46a748c98b0a26aa45dc68b11671e0c81547238102020c6fe8d288daf06b46f8417ba06e05d40e0829b002a00940bd83a71f061b5c391827d117631c45f088c88e4703040128ffd010a020c7318e6b04be31b236bc0151f060e9c72e80c1004a3ff404283690dfe22cc36b8723119a32641348ec4919b096412a8ca88e4703040128ffd010a1c8a36bc8b30e5a00547c183a3074e03040128ffd0536020401180851f1208ec79e8671119a238436b8cf3183a053c68846d78102021404181ab011e1b5c6df834711c523360428ef91d92097c65548b387460e9c14d808104fa0db446688c911652336150829d1acd23263968087002a0214012823b007a19c439c89b0918b0e1c1d648c190c606044a448bb8102020c150829d1a4922ce6a5829f1d7121ce11082231199205e043808109f612e20bdd03702ea070472e829b002a009440b817b10e61664459885904fa22ec39c89b10ce219cc11d8995118a255245dc1810536030405a8087002a0214012803d0cd219b411d830d11a231c4111894c91671ce443e86710c6e21ba439d03702ea070472e881702f621cc781886b130e09f442c487382ea070472e88170536030405a8087002a0214012803d0cd219b411d830d1e06260c473894890b302146ca8859035206ac6d348599b2a02040428cf3034e34da40bc087002a) (ReplayFast.packedGroup 6 0x81c031805d177e25d4665806300ba109c21e8cd705f6308c649872c85f70174031843d19ae074421380d700761cb4063806300ba014c00f88350d9619a433a86c518da32dc1498cdd19aa0b3465684d10bf20bea41ac0c9018e02dc031805d00a6007c283848d0cf619b4251829319aa32b426582d3106a0a7c1868cb692eb10dc2218823040e07ac64f806300c2364c2de8c3b0b2216146c285fb0aa225d44be86170c761b146034c93819202dc2588d370a0d30ee221882300ba324c2168c3a9927327c411844300ba00740098139066e10b412d8c929b27208c5df872c998310cc6604bbf80ba007400986ff0dfa04e45df4d8580be01742168c58993f208c221806300c20174650842d193d208e22288229b070a8c04a4cab88963d0a411c063088610ec03082671dcd1286338885c888710dc1038443094210ec02e84270042004c1fd853d00be30a42a890070b221d16320897c894310dc2138cab040e110c3a28d83087615440ed84cd00c201740298c41186212842fd8c3f10463e3c3ea4d8380ba017c68bc43b18511d16219844289cf1d142734c078b0a25e2221c06300ba110c6038d171bd1301e21b84271955110e21b84271956018c02e85b700be30f46c381551b6110e63fe87ab065d10de2dc8437087610dc0318061087211347774439887210dc21380631b06110c6038d3e9b07097c21b4cd19dba097c788443780c6017421b8cd9179a109c2168d3f19a110de21384371a96109c21b844999ce1cb221cc42700c601746698439089232fc6628bc7085632f469fcd4b0e5911260318c968873018c69f8449087210d479c44499e6211247974d7d80c6017421d8ce29acf15444bc863b12f93526222844d1e89334e1d385ba840f334c21d82071a92334a6a5c0c9016e12b463785069a93018c2268f509a7f018c02e8cbf198a10c46614cd3840e334a69bc0131c3a3c8a220cd2319b110de031805d086e11046654d1f8d421cca673c02100261bf437d83fe99a701740318cdb086e339a103c207084e018c02e8021002634dc66d842d19a532ae29e8caa99a7347c6694cab995614f469d4cdf803a004c37f86fd0271309e66f8493184d34de2228d37040d34ee010801307fe19dc1fd4d1f8a7a347a69bc06300c20074009843b1e8e3ccc778853d02720cdc12c8ec29a531bec79d4d25885a32f2691c42d19a1347e1ff83fb0cee32aa68dc44b089a3d3a68bc44b1879081e10380631bd5081e21d805d1889081610382050e8133062168cce9973172c2af4cab803a004c85181388c2f185c3758612992f113421d8f3098fb38c40aa8e9898ef168c0ce4c7198e2394c0d58d3e98e306b40d38d2c98df008400986730ce20ff24b0c71512c131b6064802118d5319e1dc8472982b30546168c11035230aa60acc15182e06ac6334c15835a069c60a4c6b8ce619a42424c3980c6017c02e843318b52f9e338854497b30c1c1d8499580be01744ca4bd19982024a4fac25904be27d41d38ebc94fb048429a471380c2017c0ae816f1c11159e389856693eb017c02e8e1f192e055474449c980c2017c02e8ca51c4a055474949b180c2017c02e89b1189e05a46bd49b180c201740ae81531861159e031805f0a2e159a4d3cc4b02be32024cac987132a269c61b89ab82ae30a24d3c05f00ba058c4ccc14d18a9265602f898700ba312c61681511901261e4c3816d02aa05846c04987930e36ac0ad8d78930f053c0b38e0c930709243b1814292e71e8c194496180c6018434b861692bf018c030843b04ce3bb24aec261191d256663e826118fd255613382751d1525461cb83ac929b048481487a90ff642ca4a4cc3504ce37024a3cdf92051250612f82591d6d24de33c82311e360ce248ec6790a85244e0318061121f172c30a490d83ca15740a34909876a10ac2054689807e1a22483c0451fd9241626e841e9207174c3334901877a120a47ecfd71ff9061e2cd81868723077416e839091eb074c082814291d30e8c1be43cb87961bda459c10b00320c6c099479385a609220dec1bd02791e460ec81428d1303a403742fb80fe191c10188b305061e4c8088791207a0bec34448b385f20bdc4598688913307ec44c48e5838a238e0e481091fb1237626d8659079612122d5c585119216ec3c285aa918307c42de48a99002201a452c7c70f41226e04c81c4913313f42de489788da19222f0c7a10bc21d02449c893023a04844fa48939392047c53e4803900606ca43bc69710df1c54398446788ce32e4235486b80823f8a195c3d50a6a1fe43fe87f30f56179436e832a90d3147c2d18f410ad5219e0e281c3008e029a42ec5cb0a8921563f4881e8eab0c74094833c8e471a042e486488daf0f7c1f7802e8cc7012c05543e787ce000c46681750cc6269c315862d137e1ca44a046638c7a0f9c0ba863f0c4e26b4394893687cf1c5400188cd02ea1c9433189bf0c6e0f9c4cc46638e7205d439280030c6626841f3c679215505ee04080850cf208c41624003800605ec48c8d99000605ec48c862b0c8218dc48688fd121213fc33886970d9905ee00188dd02ea40dc0438023002a020c72e834d10ba24140bd8591120604d4285811f02823b2c6bb8d890b36169c483417b82ea3dfa001c175206e198c72e817b069a000c44c8f7f10aa021c01180150106)))) (q (q (q (ReplayFast.packedGroup 6 0x6bc0d98874835f01fc03c849f09be126c3f5879d0ef6123403d807d0cde19ac05488b9023606bc4368853117b089c15448b980f601fc03c854108423bdc1c28f6f1a5d225624684030a5604dc44a866f0152048403f807900fa33cc32b8cfe912b21d44fc8dbc8fcb1ae424f88bf10ca18cc44a866b0fca24ec2ca88b88fcb15b403f80790fc922562b6807f00f2225449787e589c20f4424d87e50fee29f244ac5951179219624f807b00fe01e403e89670cde19ac44a8963044e0aa43cd87790fd2126c26f85bd03d607e40d98864917f1ae42c78591117219ac45e86310c5e251245ec739133d22e639c89b49123163c2dc488d83f216f2442c19318751ae603f807d0d72346a438c2091ff91ae624f807f00f220ac3f4849b09c2137c24e83cf0e7220b43bd86b900f621c44428945133e0f5c4b8858f0842170408d81f9036a2202442c07f00f220ac3f4849b09c2137c24e85b90b2a164449783d7124121c633c888d115e1b0e2ca8fc68d7301fc03c807d0d721934416882b0f3a1fa436182a68d7301e403e86b90d760a9a35cc07f00f21e6c3f486b90935127e03d807f00f201f4442866b0cf219c433b895312ae2244438864d0e46193c33f83090dba1c5439986bb054e1e543d98375093d21c603c807d105a1e744384885910a01e403e894b0cf619cc336889d132e264c438807f00fa1e543e38d1a910b01e403e8633110a22e4339866d135e229c74a82271e1e20b245cc88500f201f44ab88910cd2089c4a982a9134a3a52442c6750cf6255a42bc1212165127e1cb88fe8807348c69288d710ae127c45c807f00f219e4337867b1196234c45e83d308063a5224fcd2511ae348c24f88bd0cf6215e17c8884893f349446b849f0b2a34c224fcd3f119601fc03c88c709361f8c3e38e9511a619bc442807b118622fc1eb85bb03f2215c08f849e918719bc44288c300f6146477b841d02360f3c24f88571afb07e42dd4d3f9a4a235c691807f00f219ac33b88d3117a34fc41587e90d871b0c24d4d3f9a4a235c691807f00fa1aec32648c39afa22f403f80791186201c3f3849b118f348c69286c311ad230e4638d3f117e163c03d807f0b3e1424287841d0a82230c2dc85bb0f0a3dda6bec8c71a7e22fc6b3c58f1a8713d42dc4d3f80f601fc6e28807100234fc03d807f1b8a201c40087e71a4a235c691807900fa127424d83d70d7a232c7b2866b11a534fe45e86770cda232c74a88d29a4b19a4469867111963a5441587e900fe01e433988bd093a19d4442807d105a1e742f182a89a4701e403e8d2311ae19d43348671110a234c4658d251d29348e69188d30cd634fa691cd23110a19e469fc633119534de1cb87329a631ce446c4d2380f201f46918d25905a1e741534d2380fe01f468dc64d0e4619fc437830899cf0b841284ce58052005c11e4ce38412093a66ec5cd0cd6157a66cd0690cc1335e18c837e999703bc0544cc789b60bac32e86ae8f27080c3c94cc18a1633042b88e6e998315c428585548f871f0c6a18e5682d705ac6144cb781f603dc2df463b8c62189431d8bb2995b18f43138b50993f327c6714cab87060ab47ce4ca194d62c9409189e6993f10ec68d4c978c7e18f45a54c93971a0f5c5b64c858c3618c43178b5098db2d2c83c8b44907f03a441f4c5d841608ea61dc5190b4930e637b83c11847175c0174c0787763c925e6c3b7091e11ca2f9c2110be52f263078719028d2f0614682c092eb0b3c07386c11ef110de02580a2840f310c0ad8d8c827f1fc42714101820210ec103805f00ba04fc0808bc1086e1cb2224c59b18b910de2138d4b1b09081e02f805d027e081c61c8c5e840f10ec080413f840e053c224813f040e040402e814d086e16dc4ba4437889210da5dfc1bb014925d62168c8292bf0e8c2de48358a1a14ba224c835027e0404103814f084e257c2c8811b00ba11246378d4b1192359c6724449884e11224afcce712e920d62198100904701e403f8d588f8706b40d38d30827f04fc0a78206827f081c0a9805d0202348c08084271afa01745e68d3e82031f0c0808063192e04fc0808063074e1f0c411844d1e3d208e3e18101089a018c030825f1ddd1f0e080813f0b6e112c4af4745888a32aa09fc101027e018c03082671d1d04fe0808161040d0406031805d040e017c62d8101027e20d21c8c1ad01ae024a09fc05d00c604fc66c85b7177e1d14031805d027e33642db84270b0a10dc02e8063179225d209fc05d00c6017c0a98c5a82030174031882319ae081c02f8c5b020232fc5e484270042004c0a0814d027e321466d872d072219ec33c83fd086d0e46262806100c601746508c2307220b3416c8f12872330ec030806300ba32840638053003e1d643ab8ffb0f86405c6038cad05220a4c1b586570caa335466e8187072231cc1bd8cc69877031c031805d003e01f403f8cad19aa195c1494c2380c6017407383a7196d301e10182d30c5a09225dfc59100ba018c5e48427086e25d669d872c90470174031805f18b6081c4118835829a3212411c05d00c6017c62d85b719b6152c66c44438de2102221bc06300ba0bee66088351995081e4118443086e018c02e820705f6332c64285b7106b10f466b42fb80ba10b464185b71981081e411844300c601741038d25197d081e64f88230886) (ReplayFast.packedGroup 6 0x39d42cf4e8b8386071c07580a69d1314347af4e7d803200b41fd4e7b85f20a9245bc101116d39be18f837c9cc739bc7314e79810600946f04e7789b6215273ac17d134939ce2e486810c9539be06382929cdb078c0e14e6b8c7a18ac54b4e6986fe0e04042831e9ccf020c04283809cc70c7c0178e61831e378218fc31f064200ba72fc0830102071a723c38106fe02143778e469cb7033c05e830c934b26947484e57872e0eaa729c3870e6925964b284ba9c930b7c1494e47872e3edc1c082eb0e65100e1be84030ded390e37d90989c570ef42424e2983ea0eb2702c6711eb1380e11083269bfb05f47af4df58c2a18446f9c4dd0305244633b891098731c5461c48a7914e35ca6f8c08f1b7d37a6015801b0265175e2eb86f69bc30e0c1bf82e90525371e37e8f189b5b1bcc1be48118f4a20441968dad0bc936fe188811d06ae3ed40da4dbd89fe22426d6c3cf023610226d3c50d1b33142c5cc4d958cea1b32479c3d711e5364e37787249b0b0d5419348bf81d6028a45cc6e30dca183a309c8bf0c26136c45c4d83828a15aa6b9c3970d71358e72385349abf048c36f9072832f065c1cf90750b4935762b68fc690a30c44385874087eb150c2af83f510a1247e080891e9aa70c441934d4f9c8e215a6a6c17d0361352627d85bc9a8f13ec2dc4d3f8e3234d620c856090ab1c3c398449d893a21542f24d3186a61d9a697c7a5064e0d4c3924d2d809202aa692c31106b20c9a1e5c3c90795348e27f86cc9a43023c1544d1b8dda1692660c10110bd325602480a4990f234419646df903e20843d587fb0dbe0cb25e6c4d30b711b7e36f8532978303bc05249f98cfe0e1c39b49af82fa3dd2462c397118926963778f9a9327134c242498987ae3e824bdc7190c1d25ae1e184d909091ae635c87349243248414c49678e2e1bda4b2c48b09a612f2096c3f30259258e2ed85ba92af3f041ba495381ea01ba4a5c02b003604e24a0c01b047913e627c80d0927f1484017493b8dc61cc2497cfd11f15248610c820b0abd24461f4885c914f0e5c453490d8b961c4430748ff8a461bda479c50d1b8a3efc29748d78dc61cb2469cebf1fa24082463c813104e193a119c2330845231639686e30e6910e621c8534918708441738298914f1cdc39a8715198d228e1b483aa913b02ec05c82990052066a44ac1eb118921ee0ea8ff28e0b1c14660486d8e5642a2432c0f100e5214e26285b2908f076c643478f899e1e3a414c66f178100e601c8d82904b098c4a04823887635220c3c1d7030d206e267908e8fd7187483d47e981b63df23f1c2e3211113de33984f68f8f039441447b9899220922dac1dd0b691e262608bcc872300dc1c8472783c2051a32bc10f1219162608787888acf03bc42340d581aa206a2acc31906f9127e3358964893716242b344038cb61c9a15ac2e70ab106ce32b84ab056a21b446380a6835f1bb4399403f807e19a40d7866b132e100c24f807900fe01f433788a7044e0aa444a879a807f06bc201807b00fe01e403e87eb007e06cc6b08d2f09361f1c2f988a71046214c3dc887512220dec6b987350e2e23cc80c83471a311f1e03c807d00fe358424f86790566265c3f48d4e893700fc0d9849a8b0f230c149449b80f201fc33a86710806126c11c8d4e893719c433a889c836700fc20181af093e123403d807f00f201f4451849b114e214c3bb87b9100e21d448881b310f61f1c45f89891f2a121c244859f1b8a357c26983bd0792143c4b58d631aba10744bd84290b0e24fa0d9c07b00f206cc0da812303d6046c4b587e309a616f23f1c487090a14641de84088f8f01ec03c85f30c26033c26d84d905260a5401682190912064c2d28d211a6a34b437688648c27121c242802d0792228414b449b893600fc03c807d080606bc4518671047222746a3449b880606bc45187eb093e123403f807900fa17cc30984df0d8a134c24d84850fc60f0c3e348c78032006c14980cf0909184e20181af114600fc30988c385d60b7c36946138be619c424f848d00f20a4c016820b0432121426d84d9113a184a45cc7310e6e1bb41bd85a48c2735346a98d450c06184c18447c78c2e1f1c18485c90c9d00fe20181af1172230c3f588c7093e123403d807f212e02a40538047007e229c42987b9100e21d448888cb1312167c6e28509081225aa01fc49f0ce21234053804900fe01f401f889d1d6500fe24680a7009200fc00c85f305260b7c44e807f1d76325412f8eaa9197064c2d348c7893e1cac03f807900fa19e433a8a47056a265c75987e99d2a20ac3f485e3093922e620181af1172230e07780eb0b7922e624f848d00f601f445180a9014e006400d80490912121406784d3052622fc45c88a71222214c18987b906e922fe0c985a50dea0e0a45cc07b00fa19c444e8e5b037616f244ec22504422272451c7eb093e01fc03c86790cea265c74a882b112b1fa424e849b07ae0f4c26f896b112224fa3f5c49f00fe01e403e89af0fd619c44c9822705521e6c3f4849d09360f5c1e984df12ce224449d487580f601f475f486d817602f4149802d0909219630186190611214e03c807d0ed6088415447eb935e19d445147e5870e408a35cc6ef06f906be20186b9093e01ec03f80790fca16e42dd84df03d603e40f981f909361fac3bd889510ca)) (q (ReplayFast.packedGroup 6 0x64c37a837e91431bb445050ff8cba121287ec0c9018e19bc33a86aea1f71c5c031805f0a3e15aa87cc3130e8143de02f805d21ed3856030805f00ba313c704826f02c2385419b8d7aa1ef099c61450f58cea0c1c36750e98dfa1bdc29c833c9dd73ad41468dac9d6b19bc775460b8c1642ba4d1c6691d69036633b89a28073036401c48cf8cf2233a82ec1070e4d2b7e0ea905c93a70c1417f80d091db23b44e985bc958f013c7cf813491df1c3c39882f1113d23b647784ff156a23b434b862d15bd23be57288ef15ca18fc55a48ef8d8643a2476cac70e6e141487a88ef11da43ba87ac4d709e62b1e42a8ac6a1e71c543568732a1d71b2439b4fd5906e1cda7d9c04f07f5395618e833a954703e480e49d39546274c39a4d4d9faa3ecc8144ad583f643ba551c9d30e1e2b9c0f981fb11de23b439b8aa3159f1a7472a4ac795ce2a8e39c8ae493a707e44e981f303d60e5c1cc8aa321d61bb438a87170e1e2b7c5678ae70af243cc563811f0eea42cc56a87fd0b4a1dec6a650f391de23b43148ab51eb62242875c1f913a60e5c55188ed11de07ec87781f303d6410c3988ae509b6135c00685b90b4e15b456a877521d62b1a3bac50d023e14c43ba8fd4a1e31cd4877c39b07320342876c3990e660b9481150eb8b2243a639c8ae6a1cf081c6ed8cc5029e38e230cc661056a1862872c081010e12ea411c083010e16a2220c8230881438e37686ef023143862e783e50a89314e0b0814d18a5437e0fc81c8a1bb14342994cb587ee32d2861c1c9038a042482d50a1809e04e20c7c02f031e39a277ec5210799320613e82a49333261c6408999186d229613e90b9114a192a75ec3e50a36102275ac68f0cc123fe38c88fe9ad7020c04283829acb021c8614d519aa23bf46b582a11d7935466a8829d054635926a8cd51053e3ad20c8c1912141436e16f82e50cc1436616f8290a1af09f41b750d5808a3f8a869c33d063a3f62868c6710abd1fa601d87e8a19f082c14b4a5b86c2296a866c3190675432e1d18cd706d1081e103816702a23182864c1e71fb1431e13e88d29fdb2e647f68ba2a1870ef40174c43a18636d462181551b19431618382c6a187430463081611c2543060a6814f191142fe18382c1075a42f617482988507191c14143c98792120a49fc05f03d2044c49f814699a3334466250bb8312070c0f08118920b3fc448286d29b33184c6cc8b82904b06342d2425584aa32444128ea6a17308848104cbf8866112c65f50b78abe1bcc19c50b58cca1a5414850b1824e00ba856c31b063a00ba65ac3e5215930260258c0884ab095465a50af85de0932856c12f21571d5419e831b005d095613482551939028605084b8996b3b344128cb4a15309dc13982651935042e085810d0ded427684e8ecd04ce32d2852c1f101a2026447250a18a4e169284ec261213709d464e509781320b0a78ec3931e39423e337872ca113026418282c2a0f71494242438f8e1e0d9c1c748a3914615f42b98b38a06f2e4c2b98ba49ea315fc2c08a28952f128c39648a396fa15dc59641979d3e1562096c1970dfa1cb481b812d1ea219f2096c8a30dfa1cb40fc85c1095a107437a83970259228e2c888a28c5f18743178a969fa30df439982790cfe3ce2445c101111539e639c8a9a9cc7064c2d4428f949a089c54c412d9cf229641be8fd1051e0bac39986ed083a04b41f08e629fa33f441ce85b8a0f30eec14250698b8e192281bc197063204bc19e81f90392012411d820b200f0e5c1be50058c3e2eea7f9c4ff08d13fb62388b62928704044a14fb9895a16e2451c1f9072e228a7a8c1f91ea21ba43778fb90e593f16286850b172d3d4672e81f9072e3f141be83ad0dc60c0c7a88fd1803e0a4a7e2c1f9072e3ed41d64fbf828238e249ac3d712693ee61cb83ad0d8e1cca0cbc1970dde3a42195c12106553e8e1cb889e9cc3162c2dc41979d1e065a201c44b17850abe3ee87ee832f29640cb8e611cf207e41cb83ad06fa0b7c1498019003e00b42948fa3055e072420186e30e5a19f47dacfa911193e8e1ce888c94b30e7c0c5837e926b0f5458f4403872e100c37f8138919724d439846138a1a143c5be440388061cca1cec4fd09da03420cbce7903260dfc6f0819711960e7400f86131f5a3c7c06848a991523d7a1afc36306be29627a8c3971c8e1ccc0c58f5091a323441934c87844e321c8394f8f9f620ec27bec3690751308e38c86f70e0f175461145e18e0e17827bbc3e108113dc602883fd1ea700b411d4f518d3a3d422f0c31106b207042f085e3064d38f671e832c9ea31a7c7d88f4f9c5203427a6c31106ae353a468c8d120e53d1e3ac876f0b5d39860148e609e8b0c441ab812106513d0e188870d10253d060be81c29e7b19cc7ac4f398b8e192a799c35b14a93cc607881c89e3f11ec2d344f9882a158a275c4eb09f13c6e01685289e2710543574f1188e2125a787c2271aa53be61e083fc9de30bac1494e4b862214347254eef83860714776c04702713b2e17788fc9d931c2428581c09d8b044c0a44ec38e2a1cca75dc3670ecd3ae629089669b0b0c441108d849d6f1924759c67f10a924e608089389d630fbc29f4d4f8242353a757c2090c29391e1cb8e469d570f447d14ea38d3a13c43664e9984163922749c5cb0a7d3a3e38b8e909ceb) (ReplayFast.packedGroup 6 0x188431b8639171a34d45964b858df61bf4592841917092dde37d86fd0c6e2dda634c31318cb09f41ba4c638d2221524d2c1df1349316e04c82c698af0bb47f48ffd04260ce2628c2ed11f931261cb83a8988f1a843074c4580323d9a61fc047015530f633c8231197130d633c855e98671a8442a4c2b8e2a1a84308434b848e0c541a549e38802163c1fe49ab805a009400f80191cdd268e0248f2284f7174c4d141ad835a09ec0d58e4c90c304243c0c10d0b491dfe3478bca8efb02141758aa2835b06b413d475f974215cc5c6474f85d60a622d6c4d504a50956854825481f316e407c85ba88df16447dd41a788de06ac0d38d3c88df34ac0d68e50852b0a5467e4449803601ba1c4cd031b4206a46da42959b6206a46ce427b9a72069c69341cb83da072a10fc22104462a4a0f6c62b0c6e18f45d841cb83962edc3138bb2839718840b8c6331775058e31c8bb6824b097c7124105820a04940ac8157198904960828c5502e23182082c16f02da055471c4093804e0ff2008c1eb1aee0042019d095052100460f585bb0a6e163c019816301ae44dc4d5808921be00dc0a6810503d6232403c86fd0b7a301c0088c6318b626640e8805b099a07b43bf877d1ff21d3440687530122024c6248125039631440fe8c5705ba0b3c6328c5309ae352a0fec1e706f600320e5c2d5053e315c1d08c52824b07447b785990b61024e631817d221a420c22440118b1e23240f585bd180e14dc01980d7226e26ac01b810500f240648418011039607b43bf877d1ff21d34886874f012602440fe821f00b604943a9421f99b6166c66a41fd88de33842668cd4824b0a6c1b582c904f60494659859b195d049614880290291004606b9137119240640198105006e26ac03c86fd0a5631e46398c7503a2016c1dc81ed0f021dfc3af874d01220a6c6c48011024a07f410f832518d2446c0c2c5e90e5904160b0803383d616f446480330396074461a90191b4500ce06b91371356022486f81eb020a061401985bb0b1e16444f688c913c6301c29b815500aa01e437e81ed0efe1df43a6809301221ce44f584f30a0a30ac80c8c3b2106279414a8def1a9611bc6e882f50ea50a5614d886110be16b43a982c9134a43bc84289d113b20a5413d83891b9530ae6c78d87099a352c3a982f51afd06160f588c90b7631142c78537180e278c61e8551185240646158c3b210630fc4f2410581ae44dc46489ab020a40640c28c3503da30cc3be8c29188a203426685510b6530ce21d8185a032109c6038c3d02aa361a082c8c9084e301c06b9137135630cc0e581ed0efa20340828c3b1bd63dbc6f384cb188d041606b89ab226e232461981cb03da1dfc7fc8d911a2e04140c285991ede31da6c8c0d7135644dc4648c33039607b43bf8ff918763dbc63b81851b1303fc0a44c778876311461fc59b187d311e2cd85b09867109c6038d90935726ac82a8c77084e38ac4648c07035206b46198d88986b07440e68d8e986706b480c8427180e055421d8d869357415463b84271c56232460380d7226e367c0d481ad0dfa30f461590191852073462285511356109c6038c3d188a133402d807907421cb461a8f9705920b2c16682d1186630c4623837b0422195414c4e2b83d635da6cfd137034a31dc213905503d61bf42dd85850a6e14f46038d9f1c561cb46a584ad019e033426985a3001a067401480170056450408a83fd06fa19e41494e2b83d60eb26cfc1a9035a36466158d89887636726a5c72d095a352a63bc1eb18ee35de29e85ba9a973ea407d8506889f113c6034c778dfa1cb482a8d9f0a82163c0f59137119206b40d486fd1b1236448a28d4b095a06b40d481a503d635dc04191430cea19bc8a38e2b18ed450e39c91431f5213cc28290ef0759451e05c80cd0a0d4516256801700560ff433c86710e72450e58e808f1465364625690191856450c0a3801700560ff42f4826f1b21450e05c80cd03d2141c7d483ac9b3f07ac29b85ba9b1307ac6c485910b75362682a84ad035a06a40f58b1f011e28d42dd84ad0cde38ac5aa8b1f11922ce429b8ab90282168c5a184711b3e40646c44e2b89a638aa89ec0172279450601580170cda19ac1fe4d97862a0dc24d5d141135640646cb514186a605b44d590191855413e827855906d1442e0b189aa98a7442c6298c349aef35dc0aa8c2a935707ac4c389ab133144de0f58045226e03d42e0858f1fc544fe5b18141158144f601583fca27705340ab8cf6a26f07ac89b51399fba170289bc0451fba01bc22f85c097fb03d45fe5135808608f411b91338cf21512898c9e90c622842897c21105ce3ff2896c0410271109626c83c308493eae07d8faa8cc319ac330468d89a21a32895c675058144a60838148a24f0bbc128512583d2052a4b9c12112e52f365e685a2a2473c742ac904f075144860918872a23f0c441ac8d4ea23b1304272511b80a208fa88cc6f50dde159288bc66d1eb144561c083ad03be2a8a7dbc37f0dd20e04042872d0cda19ec7db511383be066a888c6c70e593f5e7eb824e92131334484510f89920ee4205510d8206072c0c24219852a0a4410c865e9e2b076c78a510b82c205546bf4d0f9826099c68746618b9a1982367c6910d9d442634886609e530d1c7945107844a2342882c67910b9440e0be9026a203))) (q (q (ReplayFast.packedGroup 6 0x1dbc3e9831f0a8e0dfc67e8411103633ec21390d5087630421bfc547021e33ac0ea802b003a008c7308d050b6a214c2cc859b1a0233fc7f884eb0ad10c7e730814a85b7398443e871902950b661bf829885a7181c30686f6815f02bc16482cd80523ff2058c4350f1e3042057c2c90056005c00e80231cc233c416c82cd05a633e467a8cf31ece379c6088f97063e0dec0578cab04b233ba057cd0519e20b4c67982db1a0e197467f864505b233e47cb837b19d60dac1668cf51cc2008c1648f671bce304400e87e319da379468080b1015e03fc2cd81870ee21f843c5847908ee16bc1dc90710a8e33f46a0816f1a053e5e67882cd19ea398401182c91ece0b6467c801d01a20b4c6798029060a17c27b3ccf105b6341c26d8cff1a0a0b4c67982d919f202c405782c901fe00a4353829906d60dec675859b030e1dc43c585b09bcb0b6c6838e6109ae379232dc72f0cb61bda64dc7310dd6197a323c3a119e90ede26384df19fe36e47b38647076e326a70cc1d11c313de61a2834719ee3dce1d08cf891eb0b6c2a8860311e93dbe67e85f719fa0ed42618427081a1f4c3f886b50f8d3d9e74d84df19fe36e426084e285af0b9480e428385ae0a0a7a7c0f500e53a7612d826119de01c467a4e9b81c2039474d4e8784ce3042716c4291c5939867438cf11d3a3982790c5491a093a961308cf09d3b3a1c1338cf081c7425414c40df81c6037c74dcced04da3042743c0b901963ff400c82091f0230441378cee9cc3304405c8f810086096c6774e5f8aa2103a728c2ad061939360f481469307056468146b781ee3eba274c6b509d109b64c18cf704da1ada4c1d06519de09ac1d38cf48893115c2248f728f0733c41308d1319e91af61308cf48d6f4194677468b8bea0b9c67982e119ea0bbc68380570592424c3c186b70d1500261738cf300fa0b8467a82ef1a0e015c16480e7098e1af445d4007800e00244c148f584921d8c47a4e2b89a2341270cc4c51ef1384e68080f51bdf09d46084ded81e633d4130826b19e23fa46774deb9b3e33d26f3c05d01e6034216ac07d05aa1d5a6f2c2cd05a633d48298cf29ba313146824dcb878241123c7c42919f601143c74cc799de156e1358cf484272f3c00c802d042a084c2ad80f101ea16fa2adc4590ab6060c05e806e92eb133468247d781ce1b04274479f85d6136c32e8cc7090a00b470e82928f1f109c7f141d799d6075c68242fd88a601ba005c4c300b610cc13a826104d630446788cef20ca3fa46768cf9039e0bf4812800b12e90bf63cf826b19de09d4608906519da09846788fe919f2073c35e80e705a20bf414d84c300b61f5c3e987830eae1e3c03e86450be633ca3cfc4330d7a039c2618e9b0f3d35e61d18cf89a27096c8308cee8823180c1da84cf082126464c89026813302640e44d0d8ce6219a644d04301a111760268134835b06b422e455b8ab6155c37b49a7934e322474e815b1c25269e4d3815d02e6383263ec15d02d205bc6bc429d98fa0a8414e8d1298fb343414f8e1882db31f40b6815b1c1d37068388de49b7336e46f684931a0136e624a848f19fd17ae2f5801b1f5536d66498bb28863130c21884e89b47006c20f4d5580a2100209dc0470275352e2478c8b0c8e326e3f787dd08e9322e247911c9097012c4254c7198e2099c12d8c9098e33a9c1378c9c983f09b413b8c8a93ef0e0c0f3837c939727dc09089ca983731c460f8261183531c613382751aa92566854909c92ab25544ac499997fa25724a4c999129130c608a819a9333352c1308c3092bb2664638895c933309ac137825b1935261e4c38999221630b40a88c4a9b4303cc03a4d9f81e601ca6cec12f1cbd20e604380851071364628585710a61362633b8d889b1f143408f85308f8719c485143898f860e226c4c3f121c934ce2c78d329b0f02040428f209aff0054012823c9aef163c2a04d4b84ce09d46e04d3d85420a7c6dc4d399f82167a69ac4ff1cc1240e0438085120534ae37786f30c1d323e28788508e8b10ec3a24c7184ce09d41378ea48f3342e43cc8c80983b0f9c1cb8e66852b31c414a4c19983a323c60c829d183d323e14f82a1191d32a667785e319f525764ae8c8a994f32643238ca6991b1f4c2064083810a020c7434c1d983a32341518ca8988f1c542e98c4687eb19dc1fa4d27805a00ac1914d178cee1512670c6751eb1110e28784711e86209c32440d987e2110c06c45d78e2a175a23dc47b0b45336e0428087007908ce33c83f7046520a61468829058a03b40524cd58ba208ac06c4a91a0c20ec2547ccd5150518be37e85968c4718bc5478623152133561eb8a7690db1ba40128085002a02046b5886d0005332682586109473088437d86fd044a28e2662c9d31e9d129625280ef09a6141a659ce11108a32be2dc85bb15470e641cd8aa298f31f3c3e54c779ef6443a257c4af19912f4606d910f09222f4263ac12313d9212e37d86fd10952e164fe8121139d2dde5c28c750df21bf45bb8b7c98eb1be437f857f02422a1a639c5030da92e162b68b8518e6188431b863918ea31dc37184190dce158263bc6f90dfe048454c4c758df21bfc0908a7298e715b45c286fb0df21bfc6398121152531ce2b6857f170b1bec37186f90dfa1b9c6398b890c5619045c2856098e71b8c37c86fd0dce) (ReplayFast.packedGroup 6 0x17e467885f503a602ec109824c83a7002c2fa85f719fa037c68085f919e201ac6798c1d1cc20734213845319f60edc26c904b0ab50736037901b1b45037e07a844880171e0c0058ce719c6331a005c05919fa133c0058d011fba33ec21683b5081a1f4c02d867f183a09b4676805d000e398430b81d30086082401785d5179233a4424912f1fd2073467a8cf319f2037c16a41d38cfe016430b912f001634047ee8cef03a6016467e84cf19f610b41da840d0fa2404407a8c1d1cc233cc663820120960b8426984f119fe0c3414d828283a7002c7a78d008017016467e84330d6a3a6c267800b03a633ec22f8d0308621fc43e98f21081d074e02c8cfd001609b46768f6f1a09002e0058dea80b3074c05e84d509b2340467f805919ea075c20b807100ea33ec25b90711d2632a421e8b1883af074c26a826d0b7e116474e901b19e101660e982f3017a033c130826b19e233bc02c841720dd074e60e805d000e2f3c0e98cf504c209ac1398cf119de33dc0218209005e0eec1e283c7226a0cc40eb41d3983a3984079904b1a2633c20c3c4db05ca379a0a1c7d30e7a102a058c0431fc502be26184291bbd02b6261878f0fad016667a824d041209ac677400f83a24232004c0fb05ad001e0048cfd12ea34140038cf1030e33d406f805919d2076c014824f0d163ff2003c05919d2001c1a380ad19f1001e1308cf5001233f40078d070c0602c402c8ce903b6154405780ff03b2001c80040ad84c233d402c8ce9068a02b2058c00919fa016467480ff05be0b8c6798cf9068e0db478a400f84c233d402c8ce903b6002467e8551015e03fc17282db001e40040a1834719da0e9467c400f801e33ac015802900fa01fc67980b119fd050e1308cf505ca0b6c02c8ce903b6002467e8551015e03fc80081ff2275046632e874e8163136c32e82990332122a007c119001e341c02c8ce9003a008c73082e505b60b9c0078d0700b233a40e9807b001233f402b80af097e136c26b875d19fe341468087d907721544058840a823333d406f805919d2074c057807b00ae050c3ae878b1a0a002467e805919d215440e985b2801f046467886bd001e002467e811919e2016467482df05c633cc67c8203068e23d4682400f801233f408c8cf10c060164674800f01be07647bc8cf4801f046467886bd00b233a408c8cf11ef2003a0ffc3471ee5003e0048cfd099e016467481d3015e01ec02b875d0fb240ac3a1811919e2180c1248261001e07fc67a840d19de109c0348071182107660048cfd00b233a407f801d004639840698e9b01a234042698d05108e33fa08cc11905a5050e004897519f9046602c800902fa046417782cc8233438c695860f0de20462004c1d919e201646748143068e33e41a28cf70c8e002412f8c1083b30024608802904960c7a004c1d90bea050c02c8ce9005209b467681cd08aa33e41a38cf105b23ff422b80091a01115616c81d9003a008c73084171bda034417182ed1d4a33d216cc0171fc5076602c802b03b2107c16c84771a010b6626f802b03b2107c16c8c1104da0e3622c85be85b3050c02c8ce902b6055467b8ced05a633c41a38d7885a700a412741d98286016467480170052033c05e824d19e20d1c1a28cf919ee076403783a305b1076667481d91d0d050e02c8ce900ae02bc07f802b028612fc26c84d509ba341467f8d011a0e076c03f8e9b0eba40043c385470a96340c1698285084e114467d86b519150b4e0a18d0500b233a425f81db09aa340474d80af09b233fc03f80570eba1e1c26e8d07017a005c20b806f1822112c2744143802e050c1698d01071a254c608438d85a6340402c8ce9071a05542db8cec871b00ac0a181830a463e4c02c856485a7341474d802b0286107c2fa81830a46151c02c8ce9015e03fc5e781db098a400403d800719d633c408a82d28287016467481d9182241ac22a8d011ba2050c18fc27519e907661368459130633b20a1c05919d2015c05780ff00560c7c17082e305be33c467c8cf303b201f40a187571d3634041c6847788aa115c8358c10871b060c20f85470bea1e441b6c7630f250c7e02c8ce9003a008c73082e781a2379c07b82d998220554676418785c20b320a1d003202e050c73f879280b301640c38d0705de33c417286bc830f01640c38cf505c233c46898e86830f044c0888029179e0984678818719fa075e169824e830f043c675805904c233c41768cf905ce33cc1b6818701be01ec05781d718220154267838d0eb1075e02c80bb2025061e08781d680b3016467c82cd19e2098467a8d131822098c056c3a119ed01661668cf100b2043c675807b022202bc07f8029070e075405682db063e3fec23b84bf09ba136c3ae8cfd1a0a33fc3f0859b030e0ee41b682d908f111de1668cf100461046730826104ce33d46f38c1086ff1694245431f815a0b6c0878ceb03aa0b34678805900f602bc00e80231cc21d6425f80d11a0a131468080fb1c2633d216dc01d004639840698e9b01a2135c68040ad821e33ac0ea8387059a33c408880af003a008c0148e611a0e0b6c0698e9b01a2340426a84d319fa341467f86030b3602b441787df0d1a1ee416cc64505b233ca056ce9b1a0234142698cff0b3602b483642db9a0e043c67581d5059a33c402c807b015e0b6c71587590eae)) (q (ReplayFast.packedGroup 6 0x26724f1c05d00c613fc2328cf50042004c27b8f2713c50496030805f024a38ba67dc599090533e637a840899ef19e41c54cf580c601747f94cf380c6017c7198e390a9238ea678c58b06a133be0978ced881233ae37a833a82db05b465e415782da31640ab8c8299d319d4851489b83ea226a66fc4db0e6118b63168bb30c722d42316c62d0c422d2a66cc6f30dde1bd430a8ecb1a5529fe1748a7e999f1c340a08ccd84860d3a663c11f1b211fae37e810b0a761faa421c843069d32be39586cc992f02d4037416382c618dc64b86411691058e657816316ad32be3198c969957023c0034ca987fe0fec33b8cb8991b29cc63cc73914e11d0e3a181231535133e24a803b08520ed40578c7907b1103e267840e91e711c447940958982124427190350129322e2c78420990f3d542044c8585de3ff2639c6f718db149c292802e90b7216c3018d19092a3912633c4c72099317e10384db1d69310628286d0986f136c87f484d80f62132007c4c101ca003c7fa4c3183ce0de46184ac3958615cc2bf8ad095872b0c2bc8aca985734f40034c2983d207841d544c9899241448874c1f87522b541d8443789f61b5425c80ed086d304637786f30c2110de25c84370969301e28781810d252f3e26f85bc97833eec2b68bc10e492f2e6fc8fce81270054049415982b230a25e4c081057d145e28b841c97830d4c4a34bbf8e622ec66578734928f251c7e74b85970a047c08e8a828bbb30c42ee819a95bf0afc035895c953b44f420448dd91ba168a54dcdf906592a5628f8f750e2e1cd44b381e718612a06348884494ff1bbc37486f501c529be0888e4c939b1bcc37786f5212a230c3a786108c1b18342d442b58ba60ad24e5c4cd1cbd04b62ef812c8993132463349a7898638b20c3c087030d260e2e98c2a92eb0c1c89549098a9224224a9c669221110b633a90c4882306fc20841b9837210b247ac66b20191dfe38b904283cb19a43bf41a383ca068a257c0ef095d22ee33a90be9153016c56f48a38cd242d243ec7110c21214e66f872c908f054c86045d58baa228a1e2c3bb078a1022417c0b3180e12e240dc0eb177d1fae0268fd28953012c1de84a907f91f86175865d1d3d07760ee88ba8fbf0bb412847d98cea0e2a3e8c3871f99158638b87351a7e15841cc8f128f731c2c1a54793861619c4639423d8cea0c1c11e90c48f231c44486890f19720bbc438446b8ed60aaa234c46b1dd211a23c7c17d0b511e0e18a8fcc8ee3046c7a04759828215cc6c647578eb21d5c54d8771153a165431f8a6e8ee31d5c73c476f8af23efa3acc75715363f1c3ac47639c2207fc42247598e722a723abc877152a1d5c3168a6e8eaf21dc54a86c30c562a7207cc0f90a0e16e23a1c1230a691cf681790f0856b1a845e586670cde0ad22eac5810af215fc590429d8baa0a7468846bd86260cb234ace8d1c42055464e424d85da0932349c47111521922346c3cf0236321a11ec239047a19d4820468b805a37d2323c5c50e121b8231dd0ef1c2118d638a86298d561cc2306c5a30341181e66784911999180e42d8e408bab022414e8e170546389a2dac83b0305159600c80290269156e014802d1cfa0fd41ff4523866e416a275c9cb023e047453f44e981d602a226ec7150e69132e2698482897f132c82f4479838a011c0e141c7809a01240e3447784fa39ca22fc66f1eb1115624c82310425112611890aa886704240ce4431808e2f02216c10903be0672208c0eb008e0292206c5270a4a3daa205c6ff215a1bda1f9c0cf05ca0b7c66c43c798e2099460f41d783ae18ec1d986350c522ec21d9c63b07662eda1dbc6e31ec10ece2ef863b20090db633a8d0c868f00a400b823a863f126429f42c58cde0a3416242e787ae441a170c6910e650b6e33a83070da90b6634a869285af42b419e42d58a7e1bcc19e42d387e61022166c5cb1d610a0e20c890e84e709cc08f8121139909ce4fd811d150109be13789f3023a29ea137c11f0242271a0b3ca19023a2a7a0a8c1511b1638dc0b38c5e82a30544620815b1bb105460a8814f198509b6873815f04da36040b48c5484db05740a98c3684c30c1c1d442498cea19ec2834105820a269a109c679084508261888d4e840f19bc1468664840711f4819416b845e04c419e40a18cf602820afc20702be05cc0b54201898a07743a941ff85e2421a0ecc0e52075075e63687eb190a2d5a0e9c3190679002e1dd8182800f002c0038dee8017002c67a40df9ec2141a056c2df1ca1016689788490589002e0038c1104ce09bc678884919dd001e06f85f503ae001c0e98cf4800f075c0038d07183a017473080591a02135c005405983ae037c2fa805919fa001c6838c1d00ba398426184331d4a0bbc06884db015a33fc3f883b91919075e05d80f319ea075c678826b10e233ba0ebc0bd0176307420840df983a037c67881d7017602f420841d780b233f406f8cf10bf61af40e9c05919fa001c6838c1d00ba398400481871a0233fc74d84c308660ee420687d30fe2138c83881cd808a3e0206fc0071a0e0bbc8579091003233bc7c080f30ab5002e06882ef1d49001e60e805d000e002c2fa85f90bee33c467e806b19e6037c6808e9b098e1ad40e98cef00860824848802f01760ecc1dd83c3039a33ec67f84271a95074e00585f719fa) (ReplayFast.packedGroup 6 0x454019863316a5045e00986350e1e3d6433e90ed022d045601981630aa62cec5928b470a1a192c08a8e8910161ef4328867f1f920e1c6cb8ab08ca33a2440587bd0e1e143434986dd1ca60dc208ac9310df205f40c089e71eb2045433e464b96922d1c5a286810b921a4c0c0885511de279c35784d71119154e579863315f10ad639c8b54822f429405c90f0822b004c31a872d03f2226c23c81c521de3fbc1d6403380660ad438786f910aa227c8648115022e1bdc3288f5885d30d4c1b3894d14d50ad610281d6806700cc37886b90c960ba435082b510f90ba61748b250c422c9a174c6b90aa60ba431986588d9f00a478d45538aa62bca35cc1d7188e260c2b482b48cb7060404781b48c971bb481783c88c0f1a9c422455395f2186c57a42e996761c3c303403380660ba437c872d0ca62152174c0330ad2311c0eb40338066223c1748553163a2c6430d8b1a8aa7223c2a98b3b1682186c59e4553911e0fe432585531656186c593455387ae154c32cc621169d154e2868fc70ada20d43fa87ff0c361634599870f15661cd43868141224a154c6ff859b1c81192e3878af3164a181e75d85d994d6164e0908bc088bf1a9c42a42e98066223c0eb403380660ba437c870f1f924254354845f05210ba601981d7042f1c5468f403385d2085c395866f00661c5438781d684331ce4595421785d2164c1488219042e1a8432d86f903ad164e22f872d0dca197c35081d68acf0a346d6820688fb02ac33180470811080e8808e6283fb11f410181fd0b4d13365968935169512f637886eb0b461964398449b8e1e16441a8446f802617621a8c0131e062efa1a5cc7516590c5e33486ce853b3a4437186ed072e137439b86b90b461cb445386730f3d08262cb87171eea162443442058d4221ba099c677097904b633984bc824b0dec0cf4101802604ac85840dd820e051a064c6071841031e124830c816f19dc85140638cda428a030ccf90679017e0978cf91e09017609787591e09014e33990a2806b1d6419e4021826a0cf200fc11f1af5004e00983530ece007c1ad88f6803f0d94009401d811e0aaa009c0b7003a004c080803506a21ce402980dd124e24f400f88b700ba017c48f802110a604cc33a86690ce207e44458939125a0db4113812d02fa431c47d405f8202447c46f402182021bf4010885f016e004c1c58f190cea246c0528cab1115008605b80130041017605b80130236048408e891f19821bf4010d0df1c3a018a00fc03506a2040406e8739127a014c493805f11be007c3b7803506a2014c06e8739020224f400f88df02021bfc78c891b124e032405b805f0042004c0a08597071633a46378c6b014e38c471a84931a29007e08086ff1e32246c46f89270192031c05b805f0042004c00f8579028201742cb838b1c8633a47a58c6f18d6222c11d80a70526216c7d4829c80bb018402f805d1c4a3184123812512660e843d840dd80a600d41a88739018e02dc030805f00ba03744bc82090b1e15e410290a311e205047128c611c72049485389f4840b00d41a8873900a603744bc82090af2163c02f801d0026235418b81f910f204cc08e82051b190c5e10482458b1e16ea104c03506a2037439c88f1006a0d4439c80dd00a625e412281f912d215c402f805d003a05041048c43020a2724630852313e9082606e803506a21ce4029897912d2447c46a8141048a07e410484f50ae20d2c08d90b30ffa1da418b434ba1461bfc05b80610026437c2b380a7148e266218bc06100be05e41338e151c4109164b4806100be00740098879026a047c478814121ee35ea104c03506a21ce402980dd12f225a42b885bd03d607e443c8cc7023e1ff43b48177040b050447840dd89fe16f44f183a50e6e1cd4371911080c73c64053405399e200d41a88739020224f443b90fb1d1e384442285ab126624ac47d83870d22247c381850d11be24e418a85c90dc21d241a5403584120d34104872908de247c08089270a16213c104806300c2017c02e8053003a004c2b988df02821c347108e3318aa126c08d81351eb242cc0fc894f1a761fd470683871c621eb43ff820501ba0ed401a8fcd0aa60c5c26681d1048a1cfa24dc10100be26546c081f9023e217a104c46f02020d9c83186c3124e247c46f8209116d11be2c9849b0202018402f805d003a004c493846f1266164446f8f7f06ce05041238e25189e26c4325871288df1c4423745938b263f1a325c1f902650d464a183510b1e192a32ac319200d192e32583cf1286018c02e865509fe119232ac9131376189c4d4464b922626a432586211339192e4a1891313520d444b7856d0b1625f47d087f91002195427f86710c95195637d896f06a215b44a189131352162c4be8fa10ff220043fa850b0e12031c00f89bb0e5a19ac33c89b3052622b42e48e730e8209f418786548c97031c00f82db0d9a22b433f869113660a4c2e4864b04fa35cc48a4655a00e24521a8c65506a225f232ac9130ca91d6637a85408cab250c06480c7016e017c00e80131afa23dc3ac84f5014a21fc37e85bb028233cc1d3872d07461cdc39a90fd0dda22b42a08f8909fe1abc32a829c90ff21fc47b896f0ae6017c00e80130282047c09a8d8c8eb335f443f805f003a004c448896f026a047c3ac491392c226ec38a89130c66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x200c2cf499d8af22bba4cac03302c626262c88fc693071c54748497d8bba150244dc89b0e61258e28c8ef712c616924bcc40900c2147428d822f045200ba4bbc1e1029513262cd84c892d30e9439a40c990b603240ad896912ee12442478d6c92ef3cac24a8d6e819303244b7cc27091e125461249699ae23cdc2498f2c92c30e8c3b3494380061f8a49ec0cb1277033449cc6af0e6d24d686487348c531c5c3144933a1be12c444649318eb6194c422492d86d20ec2495d0c91c21249e7ec81c492473c8c86481c4923f2d0c2bc8b2e9237349c2da41f1910e07c406880ef0391245605f80cb019a079c0f18593110e12c40e248cb83ce39b2019c033072e227c0198e8f1195244e2b2833c91f70c2c47848cb8066058c47d88cb06d123ee1cb8e671892395c18581f311e1232e14e88cb072e1bfc66b85971c3a23dc0f983ad21d616fa47bc19d08660d1c0e9463b8efe18ea478c76f0e6d237e39c8ab691ab1ce459b48cb9d1e1fae2cb8d7c815303b4054401380261faa460c013190d22de0098c72915b004c636489b80262ec2448c013183d1d8e00987629117004c551473d80261cf2224c01308910c7e009831e85af004c16b440d8026103222ac01308a9156e009855a910f004c460470780261c1a43fc0131845102e009840a85b3004c16c463b802618ea43ec0131b950026009800883ff004c0ff487980263222434c0131965217e0098cc48933004c24c48538026413a427c01321e11df6009877c906b004c73747e58026274a3f1c01321dd1e7e0098ad48eeb004c891476f80262b3a3acc0132229063e009818e8e93004c6b2474380263c723a0c01321591c8e0098cb4873b004c1ce4713802642aa370c0131f1d1b760098e688daf004c61c43f580260fd235ec0130dad1ae600987e28603004c18041f1802607c232cc0131f6119460098f6a81a3004c068461d80263d6a017c013005d17760098f5486a3004c7ab42e78d221cc20fbc67b214500ce30e82e7006607dc1a880130e1e410c37c8f030e6a21dc2ee86470ce613ec6a487e30da917760f3819b0a4e1772323c5a520f6169a1a8c2e718c607de00982e700663c0c43b83510a0a13cc87790f10e6e1b8c0fb461d80660d2c17346198d2224ec7a5434b80263c0c446834b0e5a1b2c28284f321de408a1a5c0131e061b9c371882511950ba637f8f4a85cf00cc0b182e91e060b9a174c163069600cc1748b2b0c662c9224bc00d0b4d0ba6387873507360e1c07c856d1e061c0c42a82e9092e2c5c35c8aa90c8e18644ef811f0c3a42ca323c35306ce253453144979e061c0c24b8633166d125e1eb870f0e6a0e6c1c38f030e0621544c487f90fea1f9c3d684970b4e00343238618892f004c38787351e0611b473b849715aa2f3a323c35306ce1e0c37042e996622ac4285831505d218644f3811f0a6218763fa87ad06b63f3230cc013111a00248074593802603348a388c086a308242dc40f986a203e43768bcc8aa71ed488181c286e3004c38a863521e10d2e2a98af310ee188457a42e780261c3c477889f11320e6c878839d1cee169c446800c806700cc1738f3d00660b9c1b8834b16462bb45928b2d145219cc2c990a313c229940c0822706c6187480a8887164d0d2e01982e70696004c2b68817196617522f0c20b12a5176637786f306360b842f88952869700cc17383710c8e194433984fb21460d2c59d8a2d13ca29a4113812306261d0c35e83cf0f5204b43bc8089036e07ac6a4434b80660b9c33990a30ca20dc432385e1169628d4539834b044e17622f0c50d00660b9c33990a306e2191c32886dd0cb218642f083590b8a251c091887713d1186650e861913a1196633990a309f6271452a87750cb207ac1c385c11c22165a36eca6b19420d8c4a346518066164c173464795e62bc457d8a250b26276430c805314b9186611381231f9e1ff43d58721065d164e27d888c86e300cc17384fb05b50d362e9861885cf00cc0b182e715da2c941a68a651646164c51482270626248c38787031642143c32889e10302047419687a10f561ecc3238c6906e22c9c5948387042d19461138313222e2ca413e8d2f0f2e1edc6408f8b05e61f921a6cb230e1e0d9c39a8aab070e164c5148315069a445c5908b290a1e1b722c9c6f91ec10b9e0b182e716822be43878ebb0b2629c22eccbcb0d790b9e0b1865105ce18cc2ec47038026163465946e194aa253455645d98e1e176459d46dd8e1a171c13e8f068cb306046c789771b2d19463198af285cf3aec0b1403380660b9c58c862110ee2c6a173c03305ce2c94310872285cf19640198c630e261b743288b3f155e0c543b3835306ce0b9c534465187ae194455a850d0dc21c0a389cb3b15e62d1c286847110ee2d1455885c90e251c8e43b8b268e270c543858813104e3ada381c87716991b862e283150e1635740e046dd95e2194457b46b9862a2aa232cc0330c9721dc32586370c59192e43b8b4b022f18ac5a241158cd21a4464d403380662c743198b18806704540198633168100ce08a803302c6154c32585c70ca2248c32c811713c2060435c850f20c62c8235cc6931ebe19fc4058fc90f7a0e1c6cb8aaa8cb32cac2388b271f8e1c8c2c688271642143c3848813062a2aaa328c47107ae3f1c2b688350ff2200475990688c97) (ReplayFast.packedGroup 6 0x315c1cc8aa90f3e0ec418280ed1bce11740d685ed18e12ace31b8b86942318dc506457f8dfe30742bf4891846a0b322bfccd908261d0220ace11074616fa018c0310cb2224473543638c7a2842018c3630026163c01885b886c71ce4448865900261c6c09b841515ea0d8c4bd836904e644843d487fb1b2227ec2c5857f1bb527ee3158b9e882b19644488031002627ec4ea827306b20c442bf911f1ac6280454e83cf0b16105423148918e360da40188c1d0b7a18d444883a509b9119e2bc857f16f500c60098b25165e307432c80310b1e14045a083eb1a662acc233804d1f012d0632c8b4100262c9427a86fd169319f43964b25802613d439c8659002630745a48b25167e39aa5a4c6590026307459f8af4964b004c32c8b41183a00c43908ccb16922c9459f8a10964b448409187a90ff636445208b61011e2c925a4c6590026307459f897a806313bc0188a9c968f048c6c84b4191d62d025a2cfd5075928463158a109683004c32c871b183a2d0256dc63715b52d060e58b3f8a020dc259dc4d70e612cbe2c78c1d16531c5444d4b278dda226a570cfc50a5d2a767088e81108900c628084191c2221142c580310ac525ee3158ae088cf163c233851b11cd0a0e20c88cf0b960a0c642897a91fb1bd437788fd182120d633a8a9d12e906560158017106a1b74144819501a127d63748cd893671bb442746c7873607bc1d686c70e6d1a762e4847111b91966009869d09fe19644d98b270da61a7c50e89f4964f1b1c514c3a10e6d26ce85180130d3a1c6c1b486588d3b13fc34e8737136616f232cc4ff183a196444886c71451196627f8c1d0cb21b5258cc73520860e6c3cf86e095db1bcc18d831d0d7a2f9a010c02d0056006c11d80208f8b147c7ba85a30f8a2b3e4b58562955330c40f3813d0675298e531851f0322360a54ac339067e04ac3a0410182021d0419d49b3874a1b4a0eec4d103b925be026802e88bb0ce419d834708b9237e065829311bd244e18d891292af3abc1a848df872a1562141c7190505237618a89b28e8b048c6b143c18e860eb2038c6eb11b9004e0098aa91c86045a009c3c112de172c61a8071119e307411985dd0cf2151487086fd0026198e38a86350dee060c66c40138e32004c4644641819e3ff22a9c22d0bb90f063208877006601c437e8c1d07821c842d5872d0aa604bc3318235045a17a446045538e721c5438d8c8d1d222cdc0fc8ab70e362be42a98723870e1d12331cc1d0e463a4a1e0c0710c8221dc01983c10b96237c39c8b53163a27ac38a86350b56260c3318b37159e2be45a0831512ad237e320887711bd25be3208032925719ec1c542438e2a2d845b281410a1e15542028735121e0e1c12183488e8b0da44a746638c8e279c32acc310e690f062e58aec86bb03bc16142fb8e8a0bea10cccbf198610ec7974071963223ac43b80710c820862038c739152a190443b8b190b961bec60e8ab7078208b411a835d0e2a18d46948b1d0cc607e439685e921da3a7c7fe86550c2a1844567896b00e20cc419b88b70dee16d47458f5d125501c660e894f201e3bfc763839b00e23fbc004826712dd198e58e8ab706ba28cc4f580ab011e198c19b811f000d198e74890cf159e356a1e0c64110ee2c6437d8e93197219dc38a83c1197219dc58e8e931f3e28cc4f58663011e047c003804f02692a5638f864110ee31e439c8a9510ee190438a8b19183a2d4c55b8a3306b22c9c0fc821d15e643b46a98e9f0f4e1e843b587b316522be41cb8fdf10692ca613e8c69055205f404481c4952b21dc3208b190e36323438a85cb0e721bec55b89eb06b2048c89087a90ff63f3c6c88b41152a2cda593c7150df63a4c65c867707832c9c1dd8cd907812c9e6548fb30096437a592c273164704dc0034b219c2222643f14a959d222a5258dc5b91812437a0cbc0cb072a065a58cc8770e36058a58bc22d046a177447348dd8de2237439843e387c6345a57bc661007a1a9c2414af58c562e2a579c049009a0722578c5cb121e0eec6fa43f58cee0fd2576c3f11a2d2b562e586fb183a3a4c166833d078222dc7c34acf8c7a19045a98af904fa28ca525c62b14952ace29f86f108392ac660e853f05aa173c2e889de955f032c05c830c955703ec1864aa98c821c6c656862b169d11264ef84489547307435e84990a892a7664a82c2912f02c486a854287eb30742a183e307e9222e87a82db1116098221bc9e30ce6225c21b4a9b8afe15e45bc48978cfe225a535c02d003608ea534c017014d298e28f8824822f18dc320811694ab14642d4c60d021216a2516c5dd0ded28a660e86d30cb3196450ec1f30b7927d660e80d103f616f24f4c6690d1e1b324f3c6fd0a321bda281c4f10a0603424f2c3cf1f41277e09889de813f027c0e449e38ce63f0a4f0c1090341277e094802e88ff168c23d888d08fe12044c949d38d5a1aac068450b8a16048c54d853090ff19b428345218a4221fa4e8c1090269145e46485850a2e046c0d849c98ce6411a4e2c5850a2d06c60d880110369154e18a81411f9a427c3d7811b0aa51a9613c89748d471a8c35280d0932b0c54325c27d12ad00ce01989890c9626521c2c385033a10cc54e478f88da1e3a4ddc6fd1e9526ce13e88c692af11c4287818112ae167a4d8c0510bb926a60a08ab89007)) (q (ReplayFast.packedGroup 6 0x112431f80d88a6b113c10c90a3095a19f44fd89f50e2a14d24fdcadf13df0e847ea4011802225562f490a28023014419b8219214612b433e8c4501260ae42ee85410b6e0eb47f489550022306a033c0fb00cd270612c896b018e270420c49db8e2a16d24eac2bf225e25724e6d0810b7a0e8c39b43c5866e10241e286ed0de20a140c18df5019e21c220ccc1d02c62ac41168235083127064e09079077618d40c149c1a146086464f853d02c60f941fb85e90e2523f61d18734843321ac05890d500c1036650c8ba514a62ba45b98069011e050460940c7a146086406c8f2509aa113c28d841d0b6e0ec41d580fb05c6031a06cc97b11fa11042db83b1075603ec171830d01b2058a47ed0a307c3058c2f483e507ee0ce406283e70e8108664bd821907c205ae0b5844b087a32f21f0c6ff20f20eec0c18df3019e16e429e88fd06750b4e29e83e105a51c4e38981d302e925ee43580b1067d25ae2c8838e91672124125833911660cfa45bc9df067509a6840885484b309642b6838f0ba9096637f8ebb0b2e22dc59c89ed165a047c44487fd0ed225ec4b58ab9028236340bc8565066e387c12c82691c4a092c717497b8b2e2ce430b8fbf157125ae0a59125019602e406681f3075a16fc06f830c92cb050456e494396fa050456548b78c7e22da49fd1250e6922de75d8a19174a2e4c08f88890ffa1da45748141116b01a40bc408784fa28f2040c081010e12da27cc4f90f3d1ca639488b5177a22dc4db8b28926f1c5431a8b3f0e6a1e7c2e048b58b161ca450b8ae70b1e2e8c0a0856d177a2e4408f88890ffa1da40bb81eb116a22de3138bb8916b26dc59f85bc8e530d9c394416b9986111479640d9926e14f40b5404981b236241f886771d7a259402488c119aa028c05e80ef09163e92456c02b033522461f880308f8b1b6c29945638f8a3dd43ad819912d616ec7868562820f3dd4083875a910f361c1808c5b01a1214e750873690533af403083f70e2515d6414857b0aea29e2414ca670ae229923bac7150ac21bda0bdc3f11ce105ae0bd823102d6373c75e83f70e810b4e169833a8ebf08946a9459380e61a244358f3088ab032c2c941118292052c08890ba82d71d5422a82130de605aa224c17b0cf24384467854307ee1122169c6f505a506b678181ac880b1c5c202419580460652316c3971285045e08b862c81cf039c63347598dd227322adc0250ab516ce26285b28ac31bbc2b040319b3a00c23a5c357116904960f38124825b13ec09643e38b9e0f8a390c37714fd1c763a188528e0b399c3ac46ad81061dd22adc0190ab507660e881d88b6707442d946558cde20a231bca9b0ebd11560bd84548c2f44a472a814887db1bd419983ec8c071d6c4b58a628aff295424280cd027a30ea2b0c6f50caa16922a9c74f0c2d116e38a845a8a6b1bfc0b58ef88a631aac42743dd87ba239a284c39d0b79116e3838a2c88330cdc46043ed9eee0b4e18d89df05a61d021cfc39f09b90f761f683dd13be17746bb4413a0ca2a421e4c63d14950d8e0fc90df021207121a4c9f50675004e39c801284cf0c5463241078b122b3a018c12f00be102411a85528027004c01881070b1e35f2121c58f025e017464581f921be2c6c851809914bd06b631a886f0d5a221a083c10700621964009871b035a072a083c031020e004c0d6cc1d02272cfc44641078e4219640098af512f6041c7358d7d0622353c2c589fa820f004c0fc81130e9623ac083411387de2bcc09582d4820f004c60e810702260b54093831e8227223422d8d7c820f004c60e888d03f2268c28084ef03921f8c19b894e8063004c60e8031035a041c1f58b171561041e38f81ad00621bfc32c8013183a041c4ea8a1506c602dc2e58c3d112215fc59f87150c6a27bc0558983138218dc37b89db219e08b4456835104fa281c1e48419082611c450085291e16358478481410226114424a8602820f06b439080310cb2004c0838ac915ca25ec05b811f187a22442bf8abf0156260c5108637154a433c047827d000e0cdc6ad4107835a1c7c3908243002600c405b865915ea047c60e8267020e244c28485310dd627ec85981410fea1c143d68348820f196429a8af5023e00c40098c1d046208b40558a4b0a62023c4fd8007028204d419b81071a2914d63158b6a869305047488735070e1e0c1a485fb161d14c62c58845153a38442b0893f09f1142657a811f0dfe307429f8913079e0f7c35e85350e821ff419e876902161c5c4fd814102ee07ac2de845b0b75099e08f8c1d07de08d429f86eb080a27ec85981410fea1ff43d687690e6a05e41c38267069110162c5889a848706b438e871f0e4200c437f86590026172c4888c3d112215fc0558243171e293c5b78715023e023c37b8007021a04d2121c891187a15fc37f8c1d0c6e08b448880ab0b961c544c186f7116e14241a884050832104c7c3824316b628ec57f8b81132a2dea121c11f000e14c43fa87ad0ffe090c0478a410282155231bc6ff0b961c5437b8c1d167e0ce4489841515a906b632c80130e3606b459781ca8bdb0524894851d0a8106b601886590026307438d872103962b6c5088ab3167e1c5408f81ad082a18dc5cd90b30fea1eb439a8e91070e1e0c58544158b1610520d6c71b039618d438a8c1d14223a4439a884f0736) (ReplayFast.packedGroup 6 0x3244fd8367063e058a1c4cf250b710d4627682d58fc62d12132c0c906ce09940b142778de61bbc4fa8df50c823502008c01300210996132815f01920f941fb89fb13be25543894265819227ec0af82770eaa0b5401980c902be27ec13b838906a20f8420489df21460f1c13284fd09da1bac42743e1819227ec13b8389078e451c1f0800914510f86127895c878f03244e682fa85ab0b54098831e8713032413b815f13f61d5437f806102620ccc22d43518dea146c142c9df067909de064836702be27ec19b88c1046a058a008c0c906a60042064c97b0191098e33684ba819305cc131815f13760322131c0c902be0d440288277079a098c142435182be032447a8253079a0d1c53580630a6233b40988c5d08de10d401982fb00ce2562142c0631ee109de06482538dfe423a064c0c902e70ce437786f502e60f1a125c30d07320eaa0b9c6ff116631441d4416b87123272094c85b13e22bf451b8b6704fa06046fb40c982e60f34094815f019201440b582631a8e3dc20b5ce4304950326298812902be1bfc064841d0dda1bc428d8e431bea0a1401982fb1f522562064c12902e6057c67686170dfe0324096ce430065032612982870192390c53580d985f637cc36940c984a609dc1818e9f0a62094c096911102d6036406442539f520f82094c17302be04a402883cd04c605cc0af812900a2094c2578f7084a714f419d83cd0e820b4c85183e50cf904a60af817319da04a41438253083a146c1e6865106a10f36041800286a3107437690a319da04c411d83cd0cfa00941a4c4fd09da213a129c34902be33b429c859102e60a1c19a853108320d4417d8253019e02f41868958883305cc1e686ff0b961c5437b43fd85260a5c05d80cb019e1ab2064c35b01910f36851867d096e02cc1fa4351802611221a4c1730b6e0ec41d580fb05c60c32143d02d203d09962d684a30799098e11683e504c5092e028853d050d05ce0b98339067e1bbc12581f704ca0ea41a483b084cb1cd41d282650b79092e0b9833f06720c6c06281f70eb2092c1d88411057d092e37986ef060a092c6fa802708310d262088721057d05ce0b986ff0e5a0ae41d48fe112b109de05982fa84c71d0445b423184c62f620b9c22f045208c40af86ff04ee05cc33d8093227a0ff42ee83bb0692150419a86d6869314f41a4427782ba08bc114823102be1bfc6768129066a128420e86ed04ee0d42250c15f19da0ec42db86ff02520cd401982fb0e2a09da0b9c38b02bd057637f82b90e59056e0ad8edd02ba38820adc17302b6389221ac0b31be6199a138c2710bf217ec79a42719dae17dc770415f82be1bfc7a5827087133b5c21a8eda84e33aec0af81630cd6428a0afc15f04e21284344842d122625ec435807306ce0cf40e980b9061603c42cb85d50f1a0a5c1c48d510cb2270a250c2710a6a12842f680c503a6432c14e81b88bdb057c13889130cc625740af8271122612842a183a70bda19c485b4663849e3ffc3d845b58c721964524454392ea1d3c87a44a184e2244c0af838f0a860c640628ce9094225722a1c15f04e2244c29a85d50b2e22ec14b85430b6917b613885350bda057a2a1c27102be19c42a190d10de6173c19e80b71f6517b648982970baa165c2dac0330c7219645868bb5149209f40348cb08a6b0d9c2da44a186060e84149837c871f092c7ff83ac868b013c1ff42718162057c13885ed0cc60d1419883a7071e1b4c79380211be6327c019438f82be1bfc84c85ed0cc60e3c2ea86ff02be0d1429a83310942110401944a19e4a135412984a1004114d602890990a690d162f686630b7217b4331838f0baa057c37f90a30ce219cc36286cb08ba0fe41d486f50dde31440198c110689198e0af859706ce1c943778e0508b917b6674815e868707ec3b7427184e20d9c2cb85c102be0d0c1d68ce90a0a13cc31643458b5a11021a1c27106ce165c2df8271074243ac0af427184e2185c4c34271866e185c08287670b2d098e466888a84bb3344138825d04c632ea138cca504e23b421a0c34306823ca471c4341868a0d0471f434386863b9215ac2b516a516d66c983388193032455e45359ea60ffa298c8491fd20ea20afc01302bd12be7dc90a2886300ac00d813484cb20dc39842598e5a0e7433e415f84b20d4c132815f06720cfc3798e97009e14fc0b144198dde14c4608415f84ca09641a986ff0b2e175430b8419046a25ec0af81350056043405b8f9f08620a142208449995a2d5a218c5cb0cc51066132816287eb0bec01942ad855a3a6213bc83b1f1a16d2132cd3104b1036613b826501b10f862db83b081b3329c65140c7809e014419f401184b225ac06383e1083215b42f682190b7212bc008875502c60fd406c43e1886215b485183e1083a1bd428d851d067219440b144318aee2602063c25912d61bfc06382191382112429a8061066628040fb843113de1c1c26a89da8e0f1d544fd806102621c1c19984410e2a43a24f7c9ef15be135c5144a01889227ec3aa806102620c7c10c90a30cfa13f4276837113df094c22085b713de26643ef83ac8a6b27ec8518337084210242db86ed0a3614744bc86510a6927ee04181748a6b19f427e84ed0a69255e37886ed12ad14d629a83a10e6914d631683ac8893086425780110eaa052429a83f101b3))) (q (q (ReplayFast.packedGroup 6 0x18c02f8011060e0c2c1e6863a80bf008404c853112b202640ae802100be018e04c853112b1017e031802106760c7402f82e3074a0c3405c8145130d018e04c83cd0042004419a804d1cb6017c1d2809308ba02dc0318ac711ea2a7204fc50709ae211204cc02102e5024e2c285ba80c71bfc097405d87f20fd2029c7851caa0512010c02113f60d9c00886ff00ba014c0fb8063111a396c0fc80fb152e03f4186875b06c60714065871d1fb1018e02e8021214624cc00889fb00420174851902300a6245405b81f700c61bfc093888d03f2096425884a30eb60e4c493405d80ba008437f872d1f6a026486f82bb0125026637f8011004201747da83a70e5a0e840958fef01260c141588559111a141c26991470eb62392049c0671119017601080110dfe017404981f920461cb472189150bd2179c335809f0132070a04fc6ff002237341998eb91f65024e02e802100221bfc04981f920461cb40e188eb119619ac04c80c9111902660e9833d0dde180c8244093804201744fd812701b1017601080110132024c02e4099804222340108011204607e44fd86ff0e5a041c0af81850cfa065c86f8099013e0af425280df05ae0cf437984d51df9065e37f801100421cb4083902302be061433e914703f20cdc07c802d13261d6c47280ef12ba037c176862904a106168a381f9002219bc0648931030a434c0e14185824e04ac491415f804207e44a84107802227ec0af40fd89621cb2049c58507f1008601083a100bf38440084021804202dc01083670dfe3c640b140218042017c00840218b7a008404986ff00220cc419b823513f608b407e810702be211426b8a9c82bf141431d41079192173433583bf12cd024e01083ad13f60d9c0d380930452058c0c282da8127069c010833700220eb47f489fb06ce1bfc1a38a6b1a5a3f940af8b490b7a0eb44c983c10eb6432432c8093020d057e1d68021068e3f9469681a71fd20cdc00888c906620d9c2b1815f1f3a065c47b415f806643240af8c42834f1bfc1b38f4b02c5057e2c0815e830b141427988350e8642f20afc57d012630544fe412f845a03f62e580fc820f3054507863913d9018614a8c15085e069c00380610352366a07ec8ff0a4200ba063cdb91b82378a049c093029e0584704825f1c15024e0498da904be3692049cc5302aa097c6bd40619b5e10bc6d84021804202dc008809311920182049c0210022024c2c28ac71d2614fc37886eb0b9e017c1d68fe7018e3fc42de40c78ad60042049c01100be004401083ad1fce3e1429f85ab158d00861b3802102c5018648980f900bf0e8c70840219392017c48989fb0dfe018401081d31e96150c07c81f30b6e13a436980fd224e2572010c06100be0fe448989fb0dfe0ccc04980331e96150c01080f903e610442db80c681f30e3c4ae4093866627ec37f8ce90e5a19a41e0858711d216f2030c01100c20cf418e80931e1a4462049c3ad1fca4462030c05f12260d9c00886ff19d2024c1d684110e5a19a408380f900660a5c0978061089a3062030cf5100c104be6a885b4818f0bec07e89048127017c4898fff12b901862be8a3c80bf16ac008403180560ffa008c0310b260042018cebb00c2004437f803103f239748078597025e33bc0e480c70e5a0b4c7f7403180c200442cb803111220044030859713f600c41f68f05025e437c37f872d096612c40494031802201842cb812f13f61bfc02f8031030a20a202fc01100c2165c09781f90386437c4fd86ff0e5a017c02584a91fde408c465815f148e3dc20afc597025e3c140e983732091017e097805f12f2268c049c3c507e901761fc8093188a04bc02e89b10a8103660958337063d03264d1833721bd01866be801182be08640088e4302be0184064801101b20b6c6e38f7081b30184064801109f633a47b840c980c20044064815f0dfe036429e833d0dde0c6c132824f12ba0e84888873284cb27d41dd827681b3057c03080350a760324199813100221bfc3aa89fb04ca334c4ae86d7049d02ae31c8a4880c3004406489fb02be1bfc03083371e960f14204842112ae146c721803307120362030c011019227ec1b3815f015601842b6841d0dda1bc428d90a30ada16e43628f250c1e045a030c15f019227ec00880ab00c200ca07ec6d30d321a6c06881fb01f9018637f801102be032414289fb1e96018429c8333056a277c06c84f30a0a16dc2eb82d481b303641d385bc878313cc28285b71f520f0215ac0c900221bfc7a5815f050a27ec15a83c7071313cc28285b705a90ad63aa86ff00c200b4098833313f6116a142c0c902be00444fd80ab083a146c0198389088103e618c8de111be10ca055c0f9015509966e38e43188903e633885d1084502ae33884230de6173c142401184ca00441fb83e50022057c0648265063600b400c83670e2600cc29e80290292006446783f119ba02ac15a841901f2247c21a8f9b07c22bec55c89ed16722c7c4ca8a34886b06e421991470b81106600989ed16722c7c51a808f135234721f2c01104ca0f941fbc22d00650f960648029003227ec18f803287c3267439c8ab7163a28cc4f58995166d0046064801106ce09941168162802309941f083e50022311425690a28023337400843e584ca0f840af80c9005a0064389853d0b710f8613280290032) (ReplayFast.packedGroup 6 0x28645c98bbd16e606044794105962a18cc58640c1803e1c5410c80c9040a18d40fb8487187a041c5da8a0f17522da40c08471127e09947004025803e032408381f70dfe0304012856d022a007c38a86ff019207dc0608219002224dc49f898111f2220c0ba898f03020d6c0a08dfa818314640388774804b041c00f8115003e1c5410c80c9040a18d40fb8487004a23b44eb8ad91582060423880110b1e3a0a012c01f0e2a00442c7893f126e009400a80b5018205d47fe8f8104ba04141d28340822b24640318010820f007c102801281fb07ec1b840c9803e000c04cc4dd00222cfc31a879f0b79018e2c78936803f007c674801f03961bfc79f405f80be2b443848ae280bf1c2c3868ba0803f026437f801f1e32072a00fc00300be1bbc04c801f1632072a00fc05f0ac2041c0648099057a000c008831b0dea0f7437f86ef1fae0c7418783330292007c30981150262018c07e8818822b18845264063857a04c40e08223103e20843fd879d1b1e018a083c0130193017c04c85d90395026605b81070192017c2b0801100062bb412f86f5063a0c6c35e88e7013234b43778735186229bc19a811e820f004c064c05f00060c74008831b0d7a23d204cc05f063a004418d80030d7a1bcc29f404982f60122043ca43011e2d8a031ca3d010e34845ae405f81321bfc02f801100060ce41a3806301920452031c05f0132004403180c99b7a1172031c05f0132117402f806301320ce4026823b041e29ac29880110dfe163c6b3872d020e19f44ac85bb07e607ec186409f8d22348a02fc09900c600440018339009a08b406489d1026a1e0403189e10022000c04c8339045a032414380b70a62046c8948431013e12243e1801304be017c008872906b623b204fc5cd0cd60b9c14b8c3715ed02664fd8011013e0262098c2230262065a04cc099039504c63108db4820f40e40838f808133018c37f8d290262067c7218565049e10c40088c3f22520d4c08d831f027a086c24480130e52097c02fc2b50132017c0e089c280bf017c5268a271486291451b85c904b1017e6d382f9034209f411a87f91112017c5688fed071108d63b58801054e39cc198421b858a191c2d386ed19bd067e335872c826300444fd83370dfe1d54098872d01920fac24c866b11ce1bb4120821b04a2449c0cf4215849e44bc10a8952838328244f88a0313ba284c4eb8a170c2611c4384838883432c445538b0915fa2c4c1238471011e3b3c0548d58833f0bb439940638676018c1f38011013f13fc2de8a1d03f60e8c478406387ce018c19e86ff013e0d1c08ac72d022a0c7c33e819b1e3e22644d985a4822b045432987310e6e346c094c39b0335045630684970dda0e6c39a409f87ce018c19e840d016e004437f872d0b4a168c2f4866b084a0c7c0cd802b132616f4832846480c70cf400882db033e0c5c0318347034205245358ce30dfe3c6427f8d2d013e355486782bd0912007c3098115056a04a42e3913f0c4211c45888ae311ba293208ac6211771018e18b8011043a1e4c11a8f8100221e4c3388ea30fc6177c35884270dfe3c6427f8d2320ae0454234867f05e615b439a86eb0e022f9c1e780631b4e14bc3fc873b0ed620043ed8643077e0f042e481c10c9211c4560831515f90f065288a17003a2dc21dfcb09148a32045d6406380c62e421c4c5c911b90c5e37f8f19022a004a13bc8f50025067e0e582db067a02dc696831704ee004c12f831f033e047e04c8367023e189c52643678c4e284a08fc11f0c4e001c198c08f16d90ad636c82b50e121c2c568431f819603341cd8938803f007c5c14317816e0cf411a822d002219ac17386a920fa2bdc0158aa2803f2b645d58b991412091c0a0801e85cf19842f8873685b706140084277a24a09da0c2c1851aed027e173809f0dd6178216bc51f12cd0b4e66b893b08650b162d48485019a04f42d240df81be133215ac2b5162104060808bb4857b2da45da8b0d141e2b745d48a49132a2e7215aca1317422eac5b6864b1499018e5c685c900c50a5e332865f0d5241f20afc56502bd0a5651e8b5d011e27f20cbc5e520e617145dc4115822a0b9c0cb86eb12a50a160038c17029e342a13bc93d029509964b28b9c84bf2ef45b98ae9174a294c50c8baf132a2c5212cc681180d09067b482410e6508be0f187348433067c0f38734808f195402382c483fb314c6d48c7f029e382a0d3cc2b1b6d027e3348691013e0b9c36886eb21b2254a04fc2e70996027a0cbc6690d220c5c36690d9005a132a0c2c58f164d05ce25e890b03fa41d20afcde108660576065829313ed04be461855282572094068412788ce40da083c5010b81032609880c882032c3413e8a4881fb18dc561870b1f21021e5c880871601037e06f80fd1711027e375809e81fb0f441ea8b6881bf0f4c1ea8b5c81b322c413e8918819317741ee405383c2014a04fc6691146197a04cc9fd160228f45ae8b831286023c0c08d0880c727f45c18b0116ba301c5be405f8c6e017a02ec18b00b9017e5d58fcf171901761ca8cd68023004403980f101ea16f2010c2bf058e19bc071401180be00446e68021129e403c72e86ff0e5a3ed448a809903ee018c18288eb0fca106c04f805c81331bfc8078fb5129e0b8c0fc830d01f616f2031ca95045208bc080405f8042)) (q (ReplayFast.packedGroup 6 0x27444e85bd01ee0b0a1a0c53d21410cee19d8a92834f0d040d3440d8d0e11d21ffc6b509c90ff600485bc846f2bcc11b421f87ee087c1128a1a87ef087c52443f58e7209921f9c01106c23cca132c26516ae004c1f8c03307db19ac47043e5872e0f744a7435d84fa0c9e497902885df0c4412388431b090b062e587111bea21c406782ef03062432132c2651f462be2132cab7002229c4387835706260dac01986f904ca1e843d682c1169e18d483183c90106333c48742c1848e1c2c3dc834f070e0504708808284cb0d5c7a28b2b217233dc5194083810600445334083955a020c59c83e50c562cca041c3f116620c9c59b8671010628ac1f98aef07da0f9459988550d221a7c8938921166a091c13e83e1112e09d464c408381062ce446a830705821a4413242c18106004c59c408387e60fc45988929113e0e6c1cc8083064e2cdc183885505821dba193c3e50c4e2cca160c6790daa24841ae408387e6227c1cd838707e22cc433c8aef06220fb41f28b330f721ebc3d187b5064e3e2c10e82790cc20b04182808284c30da413043f3872e0f94599862b113e2ce21f8c5df00650f961f2803287df0be41f043e587de28ac43b8b3707e22ce40088a6704422ab46c287a70ed639ec13c885906a61c447dd82f90b960f9435586a1166a0f84577900713ea37cc6a08fdf0a7d0fc643b88d487df19e443b8b370b960f942a288cf0e722ce43888c8515e10f9643b83e487db0d5455643e5966e215439c8b3887c308843cc43df802a325a1eec01106d10f360e481c5021244b216cc4f105b10f2e2e38f5f0d26201c3f386b51e210f2648d8182855f0f241578788815f12547bd80ae87931304247883086f30de4191420d8d9e083208aca4702290f1e0f1889e82b3310c63e8159108e0594625415998fa056461643c5a22616921e0c6c910a900c600b8030877f4204398439f89ae215206cc0d9136d08ce80c905d038908ae115823311cd08ae33c85d10456108a119c6f1046617721c4cb5117422e347558b6c86fb0d8453b43678e9212e216cc66905b10d465c6812314250d361b08a9e86930b4c01043438d420d321a0c00718560a8c6e4415786a6055a19ec181204d0cee54f861b15310ce62b78ec8866f02cc41784ba866b03ec06884f306190cce411847b01a10cc60428bc885b71e8c3da82da85b30b64366431d8dda11fa18dcaaf075d0c5e18c87bf0dc60c5a18cce5d03f2223444c837106a10c5e72e834911190c3e016894085db42243a142e781923baa16dd0290ee2409a169ca47218507060dc81c11fb10b163c78e22857b0edc74842b18cf6218c39686e90dca0ac215ac21d0d490ace3038b2085630a347608c5f20621d0a152c5df0469081e18c828d130a081c4fb802b0339027e334809e852f1bf470e8238850f0f5c29942858b3215a2137c6190025099646686751b2a310427987e30e6d083e2ef820e84bf0d543af41dd85ba0772072c0e51c3109760d2826e84b322b44c94253826208d2128c01f06d1093e0e481092191090e68d873084770da437042358e36004c30c822d840a072a095ce5d08fe04aa103c20718be120a10dc6fd211d083e1e9803283ef349c1e541d38e6220cc2de409581b602520e3c5970b75070653481ac837307e443341ad83f223920c7c3ef07be063a0d0c629109d06161238d4482f711ac3d34175a1d616f20afc1f3068505766f4857e829339241d0837c8263337400941078cd21a3c69140b78d421982041ccdb0191014e8339061058501360228f832271007e00f804d0106014a026c01f06321bfc8038397009a041c05b411f89ae1cda083c72d0562408a05bc107009b007c02681f7063200440ae8319200e082c37f80b70f7e0a7408f404d803e0c64803804d02620acc8514131809a007c1cb81d302623bd4208842c8263007c0e9804d053a0c648038289051a0e5c7cd8433073e0b4a026c01f06323e6c803815f041604c4026833718ba27441fe866b071504c600f8319200e057c0a48e99072e04c48428319200e32dc0564131803e0c64803815f02923a641cb856d210a004400f8083053a061418c900702be052474c9061219a0e9c179839709ba3e6c80c912f04f202b405c88f711ea34b410e83cf02ea04c40bd8007050a0534687417b82f6189c5b9808f14a505ee5b6808f149905d61e482a50f2e1fdc39c8ae115e9052600f815f072e0eb44d281fb072e020c0a480c90e6d057e00f8319002205760e983971f360a7421981b9019602e41d68737061a1a446de815e8293214c2ac4047808e074a098c3671431049e5b48ba908e22ed208fc3191bc2057447b4115838e3a2a064c6a90d4e034200fc0c9003e3c0c08a81ad167e004208ac0c91e060454129801f002207e4446850109de0b52089cb890c662e4a064c011003e397408a8113003e1bfc396866f1c3a07e40644115803e041e0088e5d03f2223459f850109fe13bc16a862d20461cdc354830c820b19d444340c9863e239452382bb20ce25743ef90228183090c0084099873243ca00fc01f07ce014e00888451c22162c178839b0c3a10542df805309f100f63508844804b11b401e401f803e21dc00f80251e060262012c115004a007c0648c3d020e04140608633024d045600f80c903ee08140128c3d020e04140608633175e) (ReplayFast.packedGroup 6 0x3b6c262818f01a606543a98f470fda1664271848d0922065a0cac1eb031e03d402a8c9d071a24942ae85be831f03d476d818f088e3b720c7c42701ea3b6c05e8bfb031e112c21e8c9d1daa03cc07480f1077635047668d571d1a107c2a3855d0aae3b7c36081d11c42015c0d882cf05a20b2c7698ee11d8e18241bb8194836303d476d84c500f2034c2738f47091a12442cc81978ad23b620cac2cb1d8e1a843ac418f884e03d476d816b1dae10a486a8ed482e7426c76640f581ea327407d817282f703746e1417384ea3b320b8c3911b8505767468c9d0d2a05843b08dc282930a941af40a1805644f473884828093052458883970092028400f8260815b0654068819d05120e02050c0ad02ba05245888049076e0284694892b1ec21e9c5d982b10dd220047e88bb8815b05740a48b1100922db40568bb901421e847de829d1d1e2eac5d084710a1e39d2050c0a11426007c54c874b15c502b645385668143057402480a105fe408a050c0a102ba2b8c00f8a99062205245888049135a05c442f80bd05ce2ee439a86ef0dc61bac38088a10e2e401c7b08bab174209e41458b6d0a1e11c446385c71766063c10980ad1ef905c652c86ef0e6902860ae801f02922c44050818b08310286050815d15c6007c54c831102922c4402489ad10be02f41738bb90e6a1bbc371870111421c5c8038f6117562e8413c850f118e39d42e3880517661fdc67b8388814305740a48b11009226b4236856704062ee45d5847116da028408f885e82bb05241cb8b108293012447581490c3205c45d94149976605c420e8bb3177205245c6815d104e2b8c18a8173044a01241838ae3062a05ec27b8c9282f72b8c1ab88d082e72ecc0248b5107aa08c487a83530cfe234415a8f3882bb10743d2825f15c505265d98bb90b8e2b8c02481491776007c54c892b16da05745d585ab17421acc221415d82920dac4b1858f03ad05263ec804880bf0be46c2822102f501260cb8a1315c626b400f8a9900922ecc14781491772017c5c68d5f07aa2d447a684051741017e0a48bb9003e01245d98a4d15c62a64188819700be359c5a88173174205745d58267053a2c420b9c8c90d1a27120aec5c70a1e3d0c41384370765017e0248bb302922ee42e3801f051e2b8c54c8311149a065c5098b6d011e05745d58471093a0f3c1e9841516a22e8402f8c8b0a1e046c71e415d832e052400f829d02b9052600f804917660a3c5268ae315320c440cb817316da05240d88bab0b560b120d8c197149a284c00f8a9915c605cc5b6808f050e2c440c08dbe82e70a1c588801f00922ecc1478ae315320c440cb8a1302e6098c5d5818105660cb40d887a90a1e1de428b8ba0856704745094263803e2a640cb8a4d15c63b8c16241b1865a1e843d48fbd0ef2167c0da81b108da02241314173803e01245d9828f15c62a641888197135a2e341a8832d0f521fec0b982b3175618dc7e74287803e01245d9828f15c62a641438b6d0f7e08e41aa82d786d22fc2143c01f1532065c509811d032e2934509801f15322b8c188804917660a3c047832d0f4e1ea43b58779117a06d413c817d072e0e020a4c48d171a0d44649832d0dbe1ea42f287fb0f890126470804917560a1c5d0850f15c6007c54c8311149a065c509866b0cee19c45dc8b6d08e2023c18f864b1622052472381eb02fa200a0a4ce571c8e0e5c0ce83ad00520c840a442878df63cec0cb8a1315c6007c54c8049175629345b6808f1b7e06047478b108093007c54c819714262934571804905ae3dd4771828685af012400f8a99032e293457182c59742284c3a587a90ff622245c6851902e61694143cb6d02fa37c2024c01f1532065c5098a4d15c62ee414e8b1104fa0a1c16b8ba1058a012452a83570e9611b43d387a110021eb432689f90f050b1614e8b111772293413e82c505af2b8c00f8a990622065c5098f7502fa0dd43db87a50e950a1e37d8286858b2e34571801f15323d345d0415d949a284c5b6808f1532146423e815d023a001a143ca4d032e284c5b6808f15c6007c54c83110ac201c416b8ba106ae36fc6a7817d18762e320cbc41d062e0b140cb8ba1064a2ecc5718311149a0d5c78787a10f5a1c8c7e64197864a0b145d9828f149a105421187a70fe6065c5b68a4d058a2ecc192828f0a8e105420d8b8d08460a1c4d68f4b066621a2211cd8515c50a1e3d387a90fe61fec2f286db050e2ddc297441b8b0a35f220ac3cf138a324a162cb6d15c60c440fc8a4d07da2ee42118b8d06ae0b143db880508362c44217811b06521e843d684150b562e8220acae306ae0c447e68387082a05f40c9842c885f23240e18885174205f4216ce591755108e5b68a4d058a14ac1f68bb9149a1edc402841b16223a3c14e8e471b3237f45d542c595c61e946c24267949a09f454c83110a32171c14788110f6e209c1628266883b007c54c402584f200942cf441b862609f4634836f02fa0e1c20a423d83f210b4579823c88332a6420ad023129e07e40e1811b038a02241a982f3082a0c1c526822108311056811894f03f2070c08d81c501da022423c835305e6105452680a71a522ecc113841982f60cba20ad02303f2071415d88e103950cce2c5858d02c50bc644982a517090b0e0b9867b0dce1b8c2d287310e6a079c1788333073a)))) (q (q (q (ReplayFast.packedGroup 6 0x8c6e1852d1dbe109c22b8ed70a9224243ea876d0e3e160a011c02f20723a32007c03700463b5c261800f09be00bc7468bfb03e600e464e816b01c200ec7f584e9117e370c24680170096053c2718ed51c421fc41da814280772fec00780370072291c39682bb04a900e641f8f61201100de007803900022fec39680371daa012c52f84b31fde095201bc00f005e3a340dd8e650072327476f803b006e3b6201dc02f1d1a003c5fd872d0072327407081bf1b8606ec7328103034a008c76b84c300b612ac0d981151d8e095443d806e8073419c0074023801e419c007802f1d1a008c6e184111fd619ec5fd872c804700bc7468023193900de2cd82ae8047053c0b48e211dba07842ae814a801f2fec01d8ed5001e388401180bf019a019464e815b029e370c027853d006e0eec2288d41068a3e4c20f85570b96102c0858340806f355c0178e8d0046077c7328edf1dae019426f816b001e38842a880551db200ec76a8c9d02b6053c6e1853d009e078c7698039019a015c06d8079006e07bc7698e65026e04d42b2843119ae04341bf81190c8a22a4763406580763b5400081cc80ab12442644023801e388402a803b1daa355c0178e8d00463b740ad8153193a370c036842708a60194037c3a51da5019676b854d0072015c76f8ed701b601e401b81871db2124463b40379dc209c435a81dc80472fec0178e8d00763b5402a800f1c42241c64e814f1b860e9429e804f129e1cb409a8e970bd20ae41a3400f805e3a344bb802f1d1a078401d8ed5000205143b080171b86003c2ae8edd02d20bf464e400f9aae00bc74681e10ec2370c01b85891cca06ac02a81450072005c2a380db09be000476b805b001e3b645e8842700de05aa007c02f1d1a07843b08dc3006e162473281ab028a03fc01580170052008c76981d510f63b1c16f86dd001d008e0f0814500461ae438b8cde80ab000401d8ed5039a05ca01dc0010076109c21f8073193900ee6ab803b00ca00e464e849500aa0a6c12b87510f0e20c202ac02f1d1a0e947698039193a015424a80db00f2000441887ed012a0c341648090812b036c03c8bfb22223b8416e809184023b7a032c1730077355c0488017008601047538dc30bc6019424a803b0072025404b8ed70f9a11641ed852d1db9025e24a80db027d025624a803b005e3a341da83d90f961f3c76f89a70aa2151c3938e208073131476f402f800200bc64e80391c4205344208dc2812300047c04039805e327401c8dc302ca3b740f5806508c216f2032c00100e500e60178c9d00022052017c06503d61a54614806503d60572007c0790522046414d8ee101220b748054005898e0ffa000cedf00023b5c0178d57000a3a3407b8ecd01e2426a002c07900b603d476d818f000a039404a8c9d01e61b047664005801e03d476d84c5031e025464e80f31d9a0b3c1658ed31d8e00143f887ef0fa61f743a680391db20ee4248910f097e11cc2a88e650b3238841bd81a2807303d476d80d30176197404e80391d4e082c74f811905360dec0928096813b123424a8c37077a3b5204ac06503d602e40ae400f80b603d476d84c5031e034c77080951d9a03dc0798e8d193a027476c83b90922138c00787f10fde02d43ee840c813b3b8404a8ecd01e6327407b8e8d00b6063c07a8edb0172027405787c70fda20342d9869502c2151c0bd40af812a3b3407b8e8d03a203cc64e80f51db613140c780d3017a1a0c0578ed5016a1fc440784e30b6212342cc8900816b063c05c87d3081e272c2a38e2102c205ea04ece8d1dc201e407a8edb031e1ad4072409580f2016c07a8edb098a063c06980b905a2039c3f68753109a076c7328e21021e0512017c0ed01d5000676f8001005e3b641e180951aae03a40768ecd05a20b2c7708ec7186e02743f08254812b3b7c07a8edb098a02d43a88787000a3b3407b80f31d1a025464e40b59dbe00040178ed9078602d406a8c9d01e603c47668e8d05a20b2c7708ec7186e19742468f9500720e447538dc310c2082c4b740d5805e3b6406a8ecd01ee3a3404ac09502c2370a06ac3c305a20b2c7708ec7186e123417a80d4824b06a473240959d1a019405c8124805f03d476d84c5017202543f787dd0e9a00bc76680ed01ee03cc6ab8e8d193a12441c88dc3024b05bc34a8edd0aba0372017c0f51db62fec16782d105963b4c7708ec7032a355c24880391d4e082c0928ed500a209d464e80f1005e05c474641258f121fa42cc859b034a0494732402f817a02d41dd8453005e107c7c986050215065617980eb81d2256204ac18f01ea3b6c06984e30922355c07687d71d99000607a8edb1dbe13140c780011aae03a407680eb1d9a1f5c64e80551d1a03d476d84c501a61fb4426816f0d2a399432b8edc800b063c07a87d71db5000607a8edb1dbe13140c780d3017a01e40008e2100ae076c3a9875d0fda1e2c271848d092a124476a8ed90ad216642d785470a96350476e4001817a02ec05a80011d1a03c435b8172800301e407a8edb1dbe13140c780bb03d606542a381970f92076402a8001000a32740798ecd03623b64248809508ea0a6c151829f0c8a3a9c74f8ec68363015464e80f5071a02ca0cbc18f01ea3b6c06980bd0fda138c24a84911daa3b646a080b31dba114c0b78c9c832b3b7c0e8807901ea) (ReplayFast.packedGroup 6 0x26bc5d741239afa162c008806f15d207e40498b93016a15b483b8e4b175d041e4398ae881a7253c6be858b07b902b65d290b3172502760068bae80ff0c14427407d9cce02b203dc455035901e64c1804880ef0da408a404794ee273c0478a1a807f00fc1378047007e01dc1528996808f1ce401fc0471f8e1654008803f1eb1011e023899f00ef1bec03b872c808f01dc02389b51d2a20ac09c838b12e101de086803e808f04f4192803f008e22bc396807900fa1bfc39586fd0df623644b8899f02721e6c45e404780ee220403c807d043619bc4b881390f76041c48b809d051a011c39686ff01a62f5446c81990276048c5ee404792b6220403d807f00f226346e2880b0ef63c5c46c8207008e170c2e6821d133e0f5c24e410790ea041a09cc077110201ec03c87791e2e041e85188d880ef01dc03d807f0272041c08688d9027e26d410d908f12e21b940a1891710ea1eec4048dc5001a26320a1cc5f0cde0a34176413f821a236409c8143133e3a5441687bd10ea04fa0a1c8eb020f04e44578107136a04f403c807d0442050c3ca82a8828701ec3d98c69027f0e5c48b4107915e0fb44cf81390446041c8078353027e18cc4de413f80f601f41748f4b11b208e45f788d317d20dec48b410787da267c3108309027e041c31c8944827f04e417181f900ee2abc19a85bc827304e409ec10d11b104e603d807f001a38444c6897f0a1e04e448b8d3910e904e6192803f118904d63f283b0826707bc1d6412f97be1cb2022c421008a25f2095c9770b7504a609b906720720f32092c78305b61eba08ccce50a45045612383550001007617c801c82231f7c67383a8821f08bc2de410d9d76007a085c76502f1040e7078c83029e36ba07fc15702d9021e00885cb0132013c29f80870ab63ff2067c5cb010d028e096826481430fac115409d84360ac2046c00d126901be0378a9e8117048c0c08e531321013e16083e31fbe19e4870804e810f1c44578853e80af1a8438a8d3700ad01c623881811a9a264481481cf0f4e1e843d488011f7a1ecc3bc8f5f0b3a3afc0da86db0a26145413f8281011a022c32484d10e7d012e1aa83e0807b00f48988a0a807b187c3128a0c801f021c501400d9e060a7407f800f001a07e40f9879f03f61d8c24b80d1113e1cd439b86a905ca0bac00f86ed0dc616942ed91130052005c01580a3090a00f42dc804b1ace01c404bc3e9026501c62b6823f05e2235c0d380f5054a1ce42f7404b8b2e129c204403d801e00340fc829d03e6125c781879f0e6e07ec06886a90e6a1bb42d29113005612143718a96801b003c07f829d0b7616f401e804b10aa211439882430e6e1bb41cd862d0b46066c09e88990a0200a40068db30cc202842cb404b807a16f4007829d009602e444c8071040a00343234071807a0a7402580b9092e02ec00785bd0a0a1abc32985010b760e2c7ac8208809703fc007862d113e007c0258369075d012e2de80ff0d920b94555403d8b7a00f481187350e6e0b9407d8096807b16f400780ff0c5a140407d900f007a21541ee403d813a3c0c1cc800f073607c42de80ff0c5a1404008889900e20a74397804b007a0e2c4f38653024900f62de85bb1296165c104803d1325012e2de80ff001e18b407781c5013a16842808011113201c40c886f90936012c37b801906f102762de80ff001e18b428085bb1e060e641cd81f1002203ec807819106e604e42918019071e2662007c0ff053a033c05e80cd001e16f426984ed09ae027424b400f8c6a033414e81f9092e120426d84d91cee337c39b86ed078a0e8c014824d001d03fe14e8f0311d6040c07f810b021e168c08680cd09a6120426d8e77033616f439b801f0052005c40d83a5217a339415f400f816a09c4007410d853a040c07f810b0b463c0c087810d211e1b8c39a87310e7a1e7c32e83050b7a03bc41e40ff82063c0c446818d01fe0e6430e81110fca403c08a870f07b9045608a8f03111a040c0c680ff07320a7408881f10fca403c0de861d002207e408c83dc824b349c24241198df2126c1a441159e062234081818d01fe0e6414e811103e21f940de861d00220d2c0fc81910dce1bb428c851f211e0f24169813903a60afc00c812e82230c7459d410f853a0b0c7b0410d853a040c08585a3090a00ac0cd9113017228741b882d482171bb429381290e69040e2d285a704861b9c2928f6309b6423c24240ffa046047c3f240f59436290c511831106ae050419487a10f521eb43a38fcd112a05da078c4dd009103ae3108b9c81d30fac13b400d84b20032072c0e50ead039e188833881cb0d5457340e18b92229206dc3950759035610f8bf081a71ba41c140bfa2523b1408840b7970a2c8a05ac35b1a6202d41b28a5a816b34c400f40af99d635da017c1c508f203bc017409d8e62070404bc6ed0255025679e8e0507f1024634483cc80af026402b406f9f4e01b61f6801280cb05f443381c501de16f202dc2470001015e2e5866b016e41f42af40558c460cea027c85d19721e440288f6c809704e40e4403b9c3632440aa8e848073092c1d8403781760b94664402f8962092479140238c7a2aca007c013009100060178e8d001e000464e815b1dba05a43c28dc2801f003c76d802f0b6e3a32000c00f1db62ff400080731dba003c76d8fdd1daa)) (q (ReplayFast.packedGroup 6 0x2de04f809d0e1e1ac43228fc70b1a1644876808703a5027e0198e4307ea04b4132801114e6027c4f680b7146a00cc6948ab9163e039e047805e81b700a474840b791d600ca04fc3f116aa0f9457d801114e604b41f98265006623ac1f78a3480ef0e1c86b406b860219d484b8878805301ac01487150e1e043403b861900a901de1f6802880d701b4014806b0dc6067a035c02901ce1a444f1802901ce027c38787170e2a00a407386690dd61a4432f842512a601ac05b804900ee00cc06f83f9080e3b9c7a485ff01b5039e387871503ae00342138005016e1c3c38b8d990e2a012403b8701016a215c2b987f501922b7430d8ae881931ffc3d68311191e05041a786010aa902de38787170e2a03ac02440298e2a1c3c03680b70396032401480c789f619cc40b86cd02be3522014c06d016e00cc063870f0e2a0124014871700ee037c06dc61f15ba039c5ce40c9818e1c3c0368715009202dc014800d0e2e366438086e3084e3c6400280c901b62ed456e8b9d024e0c447a188c7100a39d408040db8e2a1c3c022c06d008903263718e1c818f1c3c0368715009202dc0868621152502de721870f0e2a012405b8bbd0b921c3c721800d0e2e043403787150092366457488510f4223ac6c28a52816f1c3c052c71500fb189c024407780da1c54387810d00922a0c565810700ed00ae0078e56805317142e48bb4801f3a440fc809d00da003402d83971d1e07ec4d2810d0dda1bbc8038f9b0866067401480170056029424480c9170a02dc007807d11d6047c20080c714ee2b045b18f4d16b9003e036810d052a3924023800f0ae63d3407a8ac1011e275a064c00d033a00a4219838b1aee0e1439b86791de102764b0889e80b7016c350890301f9016e05a83ed0192056c04e87df00da012402d80da813b0ea404e896882b70944064c70f1d22056c1e383e703f603220adc9611f9101b60368234813707d47d6809b11c5055e0778144813b0e9c04e415399ca094a0a2c24f038904ce0fc839b026605d455740a1872e1c144a880a10ef9050e08680fd00fe24b209fc6350e2a13f4427413d821a07dc245413b821a24b2098c311016a21cc3d087ad0fa21cd2038c0b51f9500fe01f8070821700fc81e40e984f6337408b40258f663ef40c080251d7d038e11090c6803b088400e40d781c61b3c14c400980122152065c0cb0c7e0012065c005021a2a2c05a8ad706223f1c831856d0b2201a45cb8b81028204844b9810a809702d419540078c720016002800700962ebc3618264809700140038e4300661b0c0258ba8814326944a8404b90ee01163108048800f001c721803309fe22341298d35054a08740228e43021a2c145448a05172a0c4c0258b7f0ae2142a025ce43021a0a5a022ce43021a3a3c1528ad3151228145ca8d250f521fec5a38dbd16fd001e0868a8b04ca001c1cb82a515ae2e9c098821d1c222e5c0228a071a4a1ea43fd8b4701d22e02022c397021a23ac06b4007821a2a2c022898b054a2e9c0038130808b0d6456b4007800e10145cb4007960e0434545821d20421ea43fd857901d209dc4f28b80800b1ce40228007000a2d0c0508b091d1e2b64188804a814300140038b430626263c202804b80962e0c08680cb0275012e4c780a10b1e2ea449b861b0091011600380050096011209dcd4f1731012e39c804a81af0fb481181f9055a26ac11b404b948a0be43588ad90246012402b8bad0096260c58440458e72008e3198ba8800f001408687391519001636180331312418c043862716790006209813d084e419c3b3823105360ec4182813b039a3e0400c80150036010419f80050cf619bc0e48253000e2e1405b8dbb1ba600047ed822513262da42498dd6800f163c022400587620c147c08041067e073409d8767046200145fe812f1fb6048421080230225001683383b1060a3e040208019039a04ec09e84270ece08c414d813f000336ac6dd8dd3000e37640e5825b0bc6095c06b84950bea000426787511baa1e1c30580051bb904fe1d883051f0201040e6813b027a1d9c1188253067e3f6c0908113027e1164210413f8b1e118a09ecd9f076104ee1829061039a2472083c7150fbe041a09cc757044a2ed2083c70f020d048e3138bae820f04341b4809c81b701243108adc813b1c541d483ab013a1c3c0f988fb03960ea404e83ab03e623ec47580f720b20c32069c3fd0e6d032e56c835515190306553835514c1027673383e68127032c1ca818b01b6070c0e28fb721160e0202ec1f9111a030458a805d00de024c122838b013a03340c5802e813b030458a888d1cba07e404e405d9cba07e4008805d0a0213bc35687430e3a0eb2060c0c10126007c03740c19afa07e42c280c1174a01bc05a80ad070e0b6c3d78138815b22340fc83ad01f6091472e8371023e0e2c43f82d4813b0e5c39b800912a1024e5c98121172635f42b68093129e0d4c0568b15128e0272056cb9301260c946be856d03f202b45d78ae9129e0d4c72540ad8326034a049c093174a223472e80ad162a0e541c9839d0c3a2dcc1328eab0ffa1eac1b08106815b0e1c0498ba5024601bc06080b5015a1fd43d681398f062ba2091c38701262e940fc8ae9016a0492069c1911ddd024e6be856d03f2024c2c58b93002202d403780d3070e048c58a89471322) (ReplayFast.packedGroup 6 0x3f1c00b809513a9005e00685951fc6006c04a886506621c0c00b85910a5202ec3878951004102560038ce11f8e025404e85bc812b1654077839f0a0d024601983bf05f5021e00680048003000409e4085800207da041c00101ad01ee000820c80d300046b440218002008202cc0011c39014e000887c8097000452340438002423a016c0010e59004e06e81470a3a1022003c0011ec1001602180051f8e164401980070c7e18e45c08e4316fd001e003804300660f440098005016a04847e3856d14fa1ff42c680530ed200b4025806902f201640a088eb15a501660028fc70b1a23ac5ca402d808600cc01688b48027010c008800500263f1c2c680bf0b2207e4048803314ae2a14034814118b2025431f8a8a80a704841108438800f00147e3856d008600442c68591000e2aec53a8b5916be0c4409080b5028225cc3b2805302f1001e0038f3d0009014e02180690065010e3618004805b287c0a08a3e800f032c002c06d000e000479f8005084e010c721802d131e004c03d8053228e03bc0e04053911a004a021c02d00570944015402d9a52001a011c4e10065004e0098043005a008c016810d00862a3456c8a0900261ac44758a450246017c024808f16ce244431f803280871ce4009c06d002600b4003c0071751004e016806d002500b60868fc70ada1b0c01985910b1a00b44e38a5714f62a1412e8889028202d43fe8769116900b60218fc70b1a164436180330ada00b456689ff16ea2e5c18880b51c861d141ea8b94805b00b40218fc70d8600cc2b68f4d15ae390c569804b844a012a016cfc70b221b0c019856d021a27cc562825d016a05043a5802d0f51010e35880ca805b1d1c45a40139c862eba000c0130df61cac37f8001008608e45f0820b00a50006000811b00da1be437e86ff170a004c83390de8003004c37e86ff02521cac000802d058e01b437d86f90dfe021a016d0670027028c05a8bc7000209d4602400180b200b400080330df61be408b8163060e1a3c00980aa80b3000437d86f9022e016400080830df61b9437c872b0dfe22e4059865f1b3e058c00983070472087c5e14059813e020c02c844f010901660418001013e02cc39580cf00b20cda067c0010df61bf41fc8084813f1bf4000803301061be4226843b013d00b637d86ff053608e40164085800200cc04186f90dfa17542cb84451819016642584b4805b0a6c01680590109027e2cb8c0e810b000401986fb0df21bfc0b1808501d2004c10f8bd317ee1a2420140598536000401980830df61be437f8059013e058c07486c9002622e410f844f0bd6033a04fc0010df61be408b405980021bec37c811701f60b7c18686c90002020c37286e311721844059821120fd00b614d80010df61be4044805905be027c07d802d061a1b2445c8116813f027c14d80d1074e1702068c0d1016a0352068c0010066020c37d86fd0dfe05245f88c0b0af628e42ba409f80021be4041862e810b000404186fb0dca1b8c37c8163022e27a472485f30d1500b616f886d0002020c39583371e4a02cc40e85ad005a451c0f2829280b30224000803301061bec37e872b00b20fe419b8085087636845e282a117850166044800101061cac02c80d1066e027c04240d180021bec37c86fd00da037a04fc059000200cc21580830df21bf404f82a10b2e2fe204fc00101061be437e8597180502165fa82a1180101665f982a117fd00064368000806f01b45c2400180020e9c00080b503f20212000c037000203ac37d86e50e56004c86d80d101ea041c0f64037800202d401b80a30dfa1bfc05a86fb0756079c04281531ddd000605a8059000200de1d381ef0109000605a8001060e028c06a400180b203ac05a8037014600041d581e9013d028e37c86ff06d1016637c80eb0df61bfc073821f0146034402c8369016a00045f680d9178d016618386f90dfe02d437d86e50dc61bf439583a703963f6c08984170242185409782b700b1039e37c86ff016a1bec37e872b01e60c1c07b83a717e23f6c0898ce501cd03de05180f3060e03ac06886fb0df2072c07ac41707fa22e2079c0eb016a00dc06a83030a060e9c1fe8cae81d71be437f80b501061bec05c80bd01e603dc18280f500da035410f8beb178603ac0b080dd17b500de37d86e50dc61be45578e5b061a00dc0e54107819a02f416c4083816a020a07ac6fb0dfe35fc3f2823881d71bec37e86ff02c205545eb811917c5027e04f8be481ab1bec37c86ff0472035206cc72b02c20554097876117c9021637d86f90dfa1cac37f81370109020e436808301b20c1437181a081cf416c090812e81b31bec37c86ff047201b410f82d6819f2f0c2228bf2816f01b410f40a38dc60b8c81f408381061bec37c81ca813f2f1c0aa8bec810f087c5ed408585e204ba041c3070df61b9437486f90dfe0c2c11c806d0c76087c04288391ad603645f74033813e00cc7ac404f8bea044408a4033809e19e4019404f810e027c05a80a3006638143358265156a28c431383111b0a2d343d087ad20c6004404f8083009e05043868ccd019d028e04380110eae19ac0194087814602dc008809f006623ac07380870c4e29b2073c09f00660fcc1f78627145e021e7e3858d0b22021a05bc0a30022027c01988eb0cee02dc7d18aa114ba289457580e713b1))) (q (q (ReplayFast.packedGroup 6 0x4ca058c0b507dd027e0078b1a80ab1c541a1404591d600cc4c18054806700cc01487310002390c0058697008900ce0008e43001636f443b80330c3e0122036c09f1135002e036800a808f01b4023405d80da0172056c06d018102ae036837c815301b41a6404980da0122052c06d151d028e0368166814301b446d409f80da220a04ec06d1155026e03689be812b01b44dc409380da2df2046c06d1749020e0368b0280ff01b4543407d80da2d7203dc06d146d01e60368a7680ef01b45b9407180da27c2035c06d143101a603689c280c301b4530405f80da2a0a02cc06d159501460368a52809f01b457e404b80da289a020c06d162900f60368918807701b4574403180da2772017c06d1435009e03689ce804301b4501401b80da275a00bc06d13f90036036896c800b01b408687570036285c0068005004e02d408e832f0f42005c2d58ba30a1e008458981811a9a40540f585bb070e2b9c2b684dd0e1a0324024402180da00844758a510036285c08687571c8e34a4573817d1be22dc200bc06d021a1d5c00d8a17016a009c08e832f0f521fec5c8801711122c4c7478ba2804f01b40868757004e0884528402791d60086036800b021a039409c806d00422c4c3108078804301b400680050036285c0868757030240541c3862101e1005e036800d000a04343ab801b142e005c5c8401b80da043407280211a52003c006801b004e00a401781b903820624046402f80da00340108e43177a003c528810d0eae006c05c81ad0112017c57340278042390c056806d003616ac5d181f9162604343ab8387024a2b9a010c06d0042006c086800f001a26dc0fc802d018e1b1c0e080bd04750086007802d063219f200dc06d136e07e41cb89510126034a00ac3d10065003e47581f9002a1b0c007906721be01047cc813a801f005436181f9027635f400a82ff03f200b415d81c50036437c15c86c3000e162c2c782330042437c1b181f9129e051406280b5068200ec00780fe804300543618250803739740c6861d111900560008011002a0da480782bb005900560008011047a058a007c21d04a6002c1128a8e8017002c0078317141d003e0078b0d001a001400a8b9d0b56006a00ac00f161a00340028015003702d401040158016359c019800d000a143c0078b0d030204345498313016a04742bb899106520e1c3d0873509ba1c0402480c915b9002e013800a801f009c524800f176e0434549801516d22b7402f808f003500860868a931712005e014808a801700bc507800d021a02d400b800b15ba00845ce80bf02820da41fb82391c35008638b8020805f2da4086800f176e2a4c0138a49011e017c56e4027821a2a4c56e89a106d2013c02487150e6a0e6c31a80fd0269006e507800b002d003e0078add00b229240868a9307ee08e400d8a811739006e18880b51c061e843d686690d22151c386887700920854123807105de3ab41c382e10dd6197c2128ea90a9e17f4428400f80b229240868a93176a009c5ce800f161a0404189801b141e02d4701802f0f4201243d980770f61006e02c801a805f1c242e48a93062629244cd83f71c060f8407080e30f4e1e8417a82f70d0a05fc0c0876b100243e408582a90c9e14443ee808f08e5003e02c8a49021a0e5c00a87b116d2003c00b8add0092254450780a919ce023c1fb82390309009e32289a10e2e1dfc31d80bb017200347478b0d004e026c00b806b1fee0412013ca0f001a00140c0810d15260c4c006800510ee384456e8049070e1c2c2e490270f6e204c2d5850d171100860fc888d0e6a2cec0ab862c8037031c00bc9a103f200b433e86c70036005c586401b872e23ec4a84017805a19f4363800d03f22ed452489a106d609f40e080bd0dc20d4c0868a93002e05f40e281c308f20db408d8fef1c520e1c1934017821a2a4c10f88d2802b031c5db898300f9002e0058619176d002e05283970e661a8403e400980da2e4a000c70f0e6a00044af8766800300540008fc70b22165442a870f021a04dc26b85b700120424017802c8013043409b8735001a3bb40a240018e1e215426b80011cba213c07790de800300043878fc70e6a215400485b70b1a16440869125001607f400b801b129209d41358fe9185d006e35f8272802f2154362802c802b0004387873510aa002447780a080172ff47e3400989ae03ec31640019f8e00542ca80b111d616440868015001616dc02590c3001a16542c6870f00f6000408683f9006201a415e8322800316542c88033021a000444986310c3e09cc43b84ea800333842c6870f00161cd400680150b2a16442db801710aa135c0258009057a086400040099fd2043409b8c1d228e00244a4401790aa0434134844f1e4a1814899830e801716342ca801704d218d40059105002a16542c6801704d218d4086830f0305005e00a804b001a1634387859100f6165401988eb05f60fe402880310cf60d9a00ac017060a3f1c00b80150186006a00ac595006616342c88021002a009c1ef8183000e0fec17d83c10a0d0086387807e800304342c881370b2a00cc006870f0f8201840008c33007a00ca00dc8550e1e1cd40168595003607fc12485bc803721543878735019a0e941fe4017801a1c3c1988095057e1c0c44d88ef0b22005c22f8e910105005e198870f109e) (ReplayFast.packedGroup 5 0x3bea017c01d04fa0044043836b021a00cc81483270f4e0e1c400847700923b0c33f8f650099008e0088087003a0434017807b013a008c81484710f4e1e8401f88011f7a01a432481f90db601942cf402d805600cc33e802c80630044043836b021a1c543508635042e174c1c3832704f20114333402b80660fb4116401d8056015c0198041009e00e4025810d00c20884019804105f202b401e8087002203f419787a70ed600741558031011202cc02dc1c506c602e202bc057007a00cc02187150c6a050a02bc0331306010a02ac007016d00ee02a8087108a00cc046803b0a1e1c3402b80490d3a016a02bc011006604347618057070e0014054835c80ab12341898011010e00cc086836b0016072c11387151d8618d419683870f4e1e8440087b31c9e0dbc0028279008a223a011c67f00aa0014340802280ab1234043867f06d6127c335828500aa0124340805b87da0012029c13f013203f40878508809b01ec03b80790162013a021c8eb039500d6014810d0032021c007807100fa02ac06d808b009d008e43780488033003c0214013816a04dc2cb85d51bb5004600886c30032004c08680368023004c0088019000200da00cc11b0066003c0fc90df0b7a03bc01684b120ce029c4d1801900461b0c03380f8804707e42de811b21be003c01684b1134603bc053803320ce00d460481c3002601743f590190046002c16680398c4e012201ad0df1afa162c2c6801103f20da401c4023804600d40a68c830bc631ea01acc4d0bc63162011c11b02c2053c08185e31c0d004e0198053002616f401a84fd09da001c011862d063500d600985bd009a451c011c0130b7a046c02680531192052c7a789868027262401a811b009a014c02d80a3119207cc0318421002616dc036805f004621940a8406d8236018c21085b70102046c03184090dda10842db81fb009a232407e80730121018e0f981fb131200d408d804d00a6016c05188c900ea052c13685b70a6e0544011805f1aea058a02fc079023a01c201cc3b1005a03b415d803880b7232486f81f90d12070c80c898680a7017c026c98902360134645858f013e00d40218d770dda0474036404d848a359c08d8d33005a016c33e40359312046c46480111ace322c2c78d331aee04ac0578035009a1bb437a851d13f6014c1148159214607ec0f980630cfa1a8c0e5406382360e8c02f81af1aed017e4c483dc8087021c0038043004d01160428cfa80870114030818100f200cc03780a1008623ac3ab800b0b8e017c2d5807f180e143c34083cb0092018c107405f80f2017c052850d079502ee2cc8486817316647ec40b3801e)) (q (ReplayFast.packedGroup 4 0x72a005c00d001e021c00580b50052020c049808b0041003618b800480170014005800d09ea16f2007c005006623144c18677039500360058547038d002e2a3800b03f200a4086803711fa004a005c1eb000a002c05a810d03f200dc00688570ffa1da43bd87ab02ee050400d81b7065e022402a84f5012d0036014813100b1002e2a380050ada350c2ea40058066002c0028e11070e01dc043810d00de0074008800d00ba0144035833d1de6196a002c033001601dc043801d021a01bc189808d0a1e0034028800f00d6023c0c0864b007600440da80050d421dcc01281ca801f00cc005805c801b00cc0058077010e04340378095003a00440078043015201ac018803f0009002e086802b000a008c00c800b0cf20e2c00a80350052003c0088087003a009c00b800d016a00fa013c087003a009c05a808a804f003c0108f4d0035005601980430cf20e2c0078011010e00747088387050602d481489910f5206043fd8071002e005486e400b8c66002a011c0b5005a00ac00e810d000a021c008802304fa00bc03c8039004e011c32d87770ed6200415386bb1ec900e6002801d04fa021c1b581f901660be401c882d0f3a0a9c044805a8073021c002810d005e01e4238801d04fa0dac23b8f65009219fc38a86351d86090405d8f010742) (ReplayFast.packedGroup 2 0x80051a52001400180331ace058a001c10d000e1ac400180051a523f6a003c033000a34a4002801f0012072c003800b13060102005c08d00de02a44a6400783961c6404d8052800700140198007001e002c70888450736226400189d31a52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28437 : (runProg 6 (evenMask 217) (s28437,get4 s28437 0) p28437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h20 h52 h64 h76 h84 h91 h94 h96 h110 h111 h112 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28437 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z817 1),Z5026,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,Z6466,Z1763,Z1763⟩,⟨Z2629,Z7182,Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4115,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1041,Z5379,Z1041,Z1041⟩,⟨Z1911,Z6783,Z1911,Z1911⟩,⟨Z2826,Z7383,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z389 1),Z4380,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1212,Z5549,Z1212,Z1212⟩,⟨(R u112 Z2074 112),Z6896,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3018,Z7646,Z3018,Z3018⟩⟩,⟨⟨Z609,Z4616,Z609,Z609⟩,⟨(R (R Z1497 u94 94) u125 125),Z5765,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u12 Z2262 12),Z7043,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z875 20),(R Z5219 u91 91),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1815,Z6723,Z1815,Z1815⟩,⟨(R u52 (R u20 Z2670 20) 52),Z7217,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨Z293,Z4235,Z293,Z293⟩,⟨Z1082,(R Z5419 u91 91),Z1082,Z1082⟩,⟨Z1951,Z6811,Z1951,Z1951⟩,⟨(R u127 Z2862 127),Z7474,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u12 Z456 12),Z4475,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 Z1280 121),Z5663,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),Z6919,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u52 Z3089 52) 64),Z7718,(R u64 (R u52 Z3089 52) 64),(R u64 (R u52 Z3089 52) 64)⟩⟩,⟨⟨Z650,Z4688,Z650,Z650⟩,⟨(R u96 Z1637 96),Z5809,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2339,Z7064,Z2339,Z2339⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z916 u84 84),Z5282,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u52 Z1832 52),Z6743,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 (R u20 Z2686 20) 52),Z7266,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u71 Z325 71),Z4276,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1124 u94 94),(R Z5462 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1981 7),Z6842,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u52 Z2897 52),Z7533,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u12 Z503 12),Z4504,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1346,Z5684,Z1346,Z1346⟩,⟨(R Z2185 u110 110),Z6940,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3321,Z7783,Z3321,Z3321⟩⟩,⟨⟨(R Z699 u94 94),Z4934,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1695 65),Z5962,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z7096,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4076,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 (R u20 Z977 20) 52),Z5338,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1862,Z6760,Z1862,Z1862⟩,⟨(R Z2767 u125 125),Z7314,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4324 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),(R Z5500 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2042,(R Z6871 u111 111),Z2042,Z2042⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7596,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z557 12),Z4560,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u20 (R u12 Z1408 12) 20),Z5722,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R Z2236 u111 111),Z6976,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3425⟩,⟨⟨(R u71 Z736 71),Z4992,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1743,Z6146,Z1743,Z1743⟩,⟨(R u52 Z2563 52),Z7141,(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z5034,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1777,Z6510,Z1777,Z1777⟩,⟨Z2656,Z7189,Z2656,Z2656⟩⟩,⟨⟨Z247,Z4200,Z247,Z247⟩,⟨Z1051,Z5391,Z1051,Z1051⟩,⟨Z1922,Z6789,Z1922,Z1922⟩,⟨Z2848,Z7407,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z418 65),Z4400,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,Z5564,Z1224,Z1224⟩,⟨Z2083,Z6901,Z2083,Z2083⟩,⟨(R u57 Z3032 57),Z7673,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z626,Z4639,Z626,Z626⟩,⟨Z1564,Z5777,Z1564,Z1564⟩,⟨Z2271,Z7047,Z2271,Z2271⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z5248,Z895,Z895⟩,⟨Z1819,Z6731,Z1819,Z1819⟩,⟨(R u52 Z2674 52),Z7228,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z297,Z4244,Z297,Z297⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5443 u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1957,Z6818,Z1957,Z1957⟩,⟨(R u127 Z2866 127),Z7494,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z476,Z4480,Z476,Z476⟩,⟨(R (R Z1311 u30 30) u58 58),Z5668,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2131,Z6923,Z2131,Z2131⟩,⟨(R (R Z3123 u116 116) u128 128),Z7737,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z654,Z4702,Z654,Z654⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5826,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7071,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,Z5301,Z943,Z943⟩,⟨Z1836,Z6748,Z1836,Z1836⟩,⟨(R (R Z2740 u54 54) u61 61),Z7295,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4284,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R Z5470 u91 91),Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z6850,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2914,Z7569,Z2914,Z2914⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4524,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1362,Z5695,Z1362,Z1362⟩,⟨Z2194,Z6948,Z2194,Z2194⟩,⟨Z3339,Z7802,Z3339,Z3339⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4946,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),Z6002,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),Z7107,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4088,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u20 Z982 20),Z5355,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1869 u116 116),Z6765,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u126 Z2800 126),(R Z7329 u111 111),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4340 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z5506 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2055 u48 48),Z6884,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2953 121),Z7606,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z561 12),Z4578,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),Z5741,(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨(R Z2240 u111 111),Z6986,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3439⟩,⟨⟨(R u71 Z748 71),Z4997,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1750,Z6238,Z1750,Z1750⟩,⟨Z2605,Z7153,Z2605,Z2605⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z5048,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,Z6713,Z1791,Z1791⟩,⟨(R Z2661 u116 116),Z7196,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z268,Z4211,Z268,Z268⟩,⟨Z1070,Z5405,Z1070,Z1070⟩,⟨Z1928,Z6796,Z1928,Z1928⟩,⟨(R u127 Z2853 127),Z7417,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4411,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z5579,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2097 57),Z6905,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3046 121),Z7693,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z632,Z4675,Z632,Z632⟩,⟨(R Z1579 u63 63),Z5784,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u112 Z2280 112),Z7054,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3524⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨Z908,Z5254,Z908,Z908⟩,⟨Z1823,Z6735,Z1823,Z1823⟩,⟨(R u52 Z2678 52),Z7249,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z316 7),Z4248,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1106,(R Z5448 u91 91),Z1106,Z1106⟩,⟨Z1966,Z6825,Z1966,Z1966⟩,⟨Z2878,Z7503,Z2878,Z2878⟩⟩,⟨⟨Z486,Z4492,Z486,Z486⟩,⟨Z1316,Z5674,Z1316,Z1316⟩,⟨(R (R Z2159 u46 46) u58 58),Z6928,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7750,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4712,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5854,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R (R Z2425 u48 48) u63 63),Z7075,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3955,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z5308,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1846,Z6752,Z1846,Z1846⟩,⟨Z2746,Z7299,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z333 71),Z4296,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R Z5479 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z6859,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2928 u128 128),Z7584,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u12 Z549 12),Z4536,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1366,Z5700,Z1366,Z1366⟩,⟨Z2207,Z6955,Z2207,Z2207⟩,⟨Z3380,(R Z7827 u111 111),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z714 7),(R Z4954 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,Z6038,Z1723,Z1723⟩,⟨(R u121 Z2542 121),(R Z7125 u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4103,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z987 20),Z5360,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1879,Z6770,Z1879,Z1879⟩,⟨(R u126 Z2809 126),Z7337,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4358 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),Z5524,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2062,Z6888,Z2062,Z2062⟩,⟨(R u121 Z2961 121),(R Z7615 u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z565 12),Z4583,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5748,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2245,Z6996,Z2245,Z2245⟩,Z3449⟩,⟨⟨(R u112 Z788 112),Z5010,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1755,Z6362,Z1755,Z1755⟩,⟨Z2611,Z7173,Z2611,Z2611⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z5054,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1799,Z6717,Z1799,Z1799⟩,⟨Z2665,Z7204,Z2665,Z2665⟩⟩,⟨⟨Z287,Z4220,Z287,Z287⟩,⟨Z1075,Z5410,Z1075,Z1075⟩,⟨(R Z1946 u46 46),Z6806,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2857,Z7445,Z2857,Z2857⟩⟩,⟨⟨Z436,Z4416,Z436,Z436⟩,⟨(R u121 Z1268 121),Z5657,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2115 121),Z6911,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3058 121),Z7706,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z644,Z4684,Z644,Z644⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5794,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2295,Z7059,Z2295,Z2295⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z912 u84 84),Z5271,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1827,Z6739,Z1827,Z1827⟩,⟨(R u52 (R u20 Z2682 20) 52),Z7253,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨(R u71 Z320 71),Z4267,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1115,(R Z5452 u91 91),Z1115,Z1115⟩,⟨(R Z1974 u110 110),Z6833,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u64 Z2886 64),Z7513,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R Z490 u76 76),Z4498,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1336 u94 94),Z5678,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2166,Z6936,Z2166,Z2166⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7759,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z679,Z4721,Z679,Z679⟩,⟨(R u1 Z1672 1),Z5864,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128),Z7084,(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128)⟩,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z973 20),(R Z5321 u91 91),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1853,Z6756,Z1853,Z1853⟩,⟨Z2757,Z7307,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z337 7),Z4307,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z5486 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z6865,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),Z7591,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z553 12),Z4544,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1398,Z5709,Z1398,Z1398⟩,⟨Z2219,Z6965,Z2219,Z2219⟩,Z3386⟩,⟨⟨(R u7 Z722 7),Z4967,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,Z6106,Z1735,Z1735⟩,⟨(R u121 Z2550 121),Z7132,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4110,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z5373,Z1023,Z1023⟩,⟨Z1897,(R Z6776 u111 111),Z1897,Z1897⟩,⟨(R u126 Z2816 126),Z7357,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4364 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u20 Z1195 20),Z5529,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2069,Z6892,Z2069,Z2069⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7634,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z570 12),Z4610,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1485,Z5756,Z1485,Z1485⟩,⟨(R u12 Z2252 12),Z7038,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3456⟩,⟨⟨(R u112 (R u96 Z800 96) 112),Z5017,(R u112 (R u96 Z800 96) 112),(R u112 (R u96 Z800 96) 112)⟩,⟨Z1759,Z6386,Z1759,Z1759⟩,⟨(R u52 Z2620 52),Z7177,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z5027,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,Z6478,Z1764,Z1764⟩,⟨Z2632,Z7183,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4116,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,Z5380,Z1046,Z1046⟩,⟨Z1919,Z6785,Z1919,Z1919⟩,⟨Z2832,Z7384,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z392 1),Z4384,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1217 96),Z5557,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2075,Z6897,Z2075,Z2075⟩,⟨(R u57 Z3020 57),Z7654,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z620,Z4628,Z620,Z620⟩,⟨(R (R Z1498 u94 94) u125 125),Z5766,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2263 u48 48),Z7044,(R Z2263 u48 48),(R Z2263 u48 48)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3795,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z877 20),(R Z5220 u91 91),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1816,Z6724,Z1816,Z1816⟩,⟨(R u52 Z2671 52),Z7221,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z294,Z4239,Z294,Z294⟩,⟨Z1088,(R Z5427 u91 91),Z1088,Z1088⟩,⟨Z1953,Z6812,Z1953,Z1953⟩,⟨Z2863,Z7489,Z2863,Z2863⟩⟩,⟨⟨Z459,Z4476,Z459,Z459⟩,⟨(R Z1282 u91 91),Z5664,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2125 121),Z6920,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7719,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z651,Z4695,Z651,Z651⟩,⟨(R u96 Z1638 96),Z5812,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z7065 u111 111),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,Z5283,Z917,Z917⟩,⟨Z1833,Z6744,Z1833,Z1833⟩,⟨(R u52 Z2687 52),Z7267,(R u52 Z2687 52),(R u52 Z2687 52)⟩⟩,⟨⟨(R u71 Z326 71),Z4279,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1126 u94 94),(R Z5464 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1984 7),Z6843,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u64 Z2898 64),(R Z7549 u111 111),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z519,Z4506,Z519,Z519⟩,⟨Z1347,Z5685,Z1347,Z1347⟩,⟨(R Z2187 u110 110),Z6942,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3326,Z7798,Z3326,Z3326⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4935,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),Z5974,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z7097,Z2507,Z2507⟩,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4080,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z978 20),Z5352,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1865 u116 116),(R Z6761 u111 111),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2769 u125 125),Z7320,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4328 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R Z5501 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2052 u48 48),Z6874,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2949 121),Z7599,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z558 12),Z4567,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u20 Z1409 20),Z5723,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2237 u111 111),Z6977,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3427⟩,⟨⟨(R u71 Z739 71),Z4993,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1744,Z6178,Z1744,Z1744⟩,⟨(R u52 Z2576 52),Z7146,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3741,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z5042,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z6554,Z1787,Z1787⟩,⟨Z2658,Z7191,Z2658,Z2658⟩⟩,⟨⟨Z262,Z4206,Z262,Z262⟩,⟨Z1054,Z5394,Z1054,Z1054⟩,⟨Z1923,Z6793,Z1923,Z1923⟩,⟨(R Z2850 u63 63),Z7412,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4403,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1228 96),Z5574,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2086 57),Z6902,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z7674,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z628,Z4640,Z628,Z628⟩,⟨(R Z1574 u32 32),Z5780,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u112 Z2273 112),Z7048,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z5249,Z897,Z897⟩,⟨Z1820,Z6732,Z1820,Z1820⟩,⟨(R u52 (R u20 Z2675 20) 52),Z7232,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨Z298,Z4245,Z298,Z298⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5444 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1960,Z6820,Z1960,Z1960⟩,⟨(R u127 Z2868 127),Z7495,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z483,Z4482,Z483,Z483⟩,⟨(R Z1312 u58 58),Z5669,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2136,Z6924,Z2136,Z2136⟩,⟨(R u126 Z3204 126),Z7742,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z657,Z4703,Z657,Z657⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5830,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7072,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z5304,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u52 Z1837 52),Z6749,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7296,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4291,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z5471 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z6856,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2920,Z7572,Z2920,Z2920⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4531,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1363,Z5696,Z1363,Z1363⟩,⟨Z2196,Z6950,Z2196,Z2196⟩,⟨Z3372,Z7818,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),Z4947,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z6006,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),Z7109,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4092,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u52 (R u20 Z983 20) 52),Z5357,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R Z1870 u116 116),Z6766,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u126 Z2803 126),Z7332,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4348 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),Z5521,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2057,Z6885,Z2057,Z2057⟩,⟨(R u121 Z2955 121),Z7612,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z562 12),Z4579,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1447,Z5744,Z1447,Z1447⟩,⟨(R Z2241 u111 111),Z6988,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3443⟩,⟨⟨Z758,Z4999,Z758,Z758⟩,⟨Z1752,Z6294,Z1752,Z1752⟩,⟨(R Z2607 u116 116),(R Z7155 u111 111),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z5049,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,Z6714,Z1794,Z1794⟩,⟨(R Z2662 u116 116),Z7198,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z269,Z4212,Z269,Z269⟩,⟨Z1072,Z5406,Z1072,Z1072⟩,⟨Z1931,Z6798,Z1931,Z1931⟩,⟨Z2854,Z7419,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z428 65),Z4412,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z5582,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),Z6906,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3047 121),Z7698,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z635,Z4679,Z635,Z635⟩,⟨(R u96 Z1581 96),Z5786,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2282,Z7055,Z2282,Z2282⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,Z5255,Z909,Z909⟩,⟨(R u52 Z1824 52),Z6736,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 (R u20 Z2679 20) 52),Z7250,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4256 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1109,(R Z5449 u91 91),Z1109,Z1109⟩,⟨Z1969,(R Z6826 u111 111),Z1969,Z1969⟩,⟨(R u64 (R u52 Z2883 52) 64),Z7506,(R u64 (R u52 Z2883 52) 64),(R u64 (R u52 Z2883 52) 64)⟩⟩,⟨⟨(R Z487 u76 76),Z4494,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1317,Z5675,Z1317,Z1317⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6929 u111 111),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7751 u111 111),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4714,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1659,Z5855,Z1659,Z1659⟩,⟨(R (R Z2426 u48 48) u63 63),Z7076,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3589⟩⟩,⟨⟨⟨Z88,Z4055,Z88,Z88⟩,⟨(R Z969 u91 91),Z5310,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1848,Z6753,Z1848,Z1848⟩,⟨Z2748,Z7300,Z2748,Z2748⟩⟩,⟨⟨Z334,Z4299,Z334,Z334⟩,⟨(R u7 Z1141 7),(R Z5482 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),(R Z6860 u111 111),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7588,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z550 12),Z4539,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1394,Z5702,Z1394,Z1394⟩,⟨Z2212,Z6958,Z2212,Z2212⟩,⟨Z3382,(R Z7834 u111 111),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),(R Z4962 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,Z6046,Z1724,Z1724⟩,⟨(R u121 Z2544 121),Z7129,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4104,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u52 (R u20 Z988 20) 52),Z5361,(R u52 (R u20 Z988 20) 52),(R u52 (R u20 Z988 20) 52)⟩,⟨Z1893,Z6772,Z1893,Z1893⟩,⟨(R u126 Z2812 126),Z7347,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4359 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,Z5526,Z1182,Z1182⟩,⟨(R u112 Z2064 112),Z6889,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2962 121),Z7618,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z566 12),Z4592,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5750,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u12 Z2246 12),Z7003,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3451⟩,⟨⟨(R u112 (R u96 Z794 96) 112),Z5013,(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨Z1756,Z6370,Z1756,Z1756⟩,⟨(R Z2612 u116 116),Z7174,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,Z5206,Z859,Z859⟩,⟨Z1802,Z6718,Z1802,Z1802⟩,⟨(R u52 Z2667 52),Z7205,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z288,Z4224,Z288,Z288⟩,⟨Z1076,Z5412,Z1076,Z1076⟩,⟨(R (R Z1948 u46 46) u54 54),Z6807,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2858,Z7447,Z2858,Z2858⟩⟩,⟨⟨Z440,Z4470,Z440,Z440⟩,⟨(R u121 Z1270 121),Z5658,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),Z6912,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z7708,Z3071,Z3071⟩⟩,⟨⟨Z646,Z4685,Z646,Z646⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5804,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2310,Z7060,Z2310,Z2310⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z913 u84 84),Z5274,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u52 Z1828 52),Z6740,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2683 52),(R Z7254 u111 111),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 Z321 71),Z4268,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1118,(R Z5456 u91 91),Z1118,Z1118⟩,⟨(R Z1975 u110 110),Z6835,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u64 Z2887 64),Z7516,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z491,Z4499,Z491,Z491⟩,⟨(R Z1337 u94 94),Z5681,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2171,Z6937,Z2171,Z2171⟩,⟨(R u64 (R (R (R Z3289 u32 32) u48 48) u63 63) 64),Z7770,(R u64 (R (R (R Z3289 u32 32) u48 48) u63 63) 64),(R u64 (R (R (R Z3289 u32 32) u48 48) u63 63) 64)⟩⟩,⟨⟨Z680,Z4722,Z680,Z680⟩,⟨(R u65 Z1689 65),Z5866,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),Z7085,(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128)⟩,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4064 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z5325 u91 91),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1855,Z6757,Z1855,Z1855⟩,⟨Z2758,Z7308,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z338 7),Z4308,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z5496 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),(R Z6866 u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z7592,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z554 12),Z4547,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u20 (R u12 Z1402 12) 20),Z5714,(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2223,Z6972,Z2223,Z2223⟩,Z3388⟩,⟨⟨(R u7 Z723 7),Z4976,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1738,Z6114,Z1738,Z1738⟩,⟨(R u121 Z2551 121),Z7133,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4111,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,Z5374,Z1025,Z1025⟩,⟨Z1899,Z6779,Z1899,Z1899⟩,⟨(R u126 Z2818 126),Z7358,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4374,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u20 Z1201 20),Z5530,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u112 Z2070 112),Z6893,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7637,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u12 Z572 12),Z4611,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1487,Z5758,Z1487,Z1487⟩,⟨Z2256,Z7040,Z2256,Z2256⟩,Z3458⟩,⟨⟨(R u112 (R u96 Z804 96) 112),Z5018,(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1760,Z6410,Z1760,Z1760⟩,⟨(R u52 Z2623 52),Z7178,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3737,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z825 1),Z5030,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,Z6494,Z1765,Z1765⟩,⟨Z2651,(R Z7185 u111 111),Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4191,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1047,Z5382,Z1047,Z1047⟩,⟨Z1920,Z6786,Z1920,Z1920⟩,⟨Z2837,Z7401,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z398 1),Z4388,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1222 96),Z5560,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u112 Z2076 112),(R Z6898 u111 111),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3021 57),Z7661,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z621,Z4631,Z621,Z621⟩,⟨(R Z1499 u125 125),Z5774,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u112 Z2269 112),Z7045,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z879 20),Z5223,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1817,Z6725,Z1817,Z1817⟩,⟨(R u52 Z2672 52),Z7223,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z295,Z4240,Z295,Z295⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5428 u91 91),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1954,Z6814,Z1954,Z1954⟩,⟨Z2864,Z7490,Z2864,Z2864⟩⟩,⟨⟨Z465,Z4477,Z465,Z465⟩,⟨Z1288,Z5666,Z1288,Z1288⟩,⟨(R u121 Z2126 121),Z6921,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7720 u111 111),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z652,Z4699,Z652,Z652⟩,⟨(R u96 Z1640 96),Z5814,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z7069,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z922 20),Z5290,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u52 Z1834 52),(R Z6745 u111 111),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2719,Z7278,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z327 71),Z4280,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u94 94),(R Z5465 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1986 7),Z6844,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2907,Z7567,Z2907,Z2907⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4507,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1349,Z5693,Z1349,Z1349⟩,⟨(R Z2188 u110 110),Z6946,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3328,Z7799,Z3328,Z3328⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4940,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),Z5982,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z7101,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3611⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,⟨(R u52 (R u20 Z979 20) 52),Z5353,(R u52 (R u20 Z979 20) 52),(R u52 (R u20 Z979 20) 52)⟩,⟨(R Z1867 u116 116),Z6763,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2770 u125 125),Z7322,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4332 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R Z5503 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2053,(R Z6875 u111 111),Z2053,Z2053⟩,⟨(R u121 Z2951 121),Z7601,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z559 12),Z4571,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z5729,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R Z2238 u111 111),Z6978,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3433⟩,⟨⟨(R u71 Z742 71),Z4994,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,Z6194,Z1746,Z1746⟩,⟨(R (R Z2585 u54 54) u58 58),Z7147,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z5044,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z6614,Z1788,Z1788⟩,⟨Z2659,Z7192,Z2659,Z2659⟩⟩,⟨⟨Z265,Z4207,Z265,Z265⟩,⟨Z1058,Z5395,Z1058,Z1058⟩,⟨Z1924,Z6794,Z1924,Z1924⟩,⟨(R Z2851 u63 63),Z7413,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4404,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1231 u84 84),Z5575,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2089 57),Z6903,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z7675 u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z629,Z4643,Z629,Z629⟩,⟨(R (R Z1577 u32 32) u63 63),Z5781,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u112 Z2274 112),Z7049,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3809,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,Z5250,Z899,Z899⟩,⟨(R u52 Z1821 52),Z6733,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 (R u20 Z2676 20) 52),Z7242,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨(R u7 Z306 7),Z4246,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,(R Z5445 u91 91),Z1103,Z1103⟩,⟨Z1962,Z6822,Z1962,Z1962⟩,⟨(R u127 Z2869 127),Z7500,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z484,Z4490,Z484,Z484⟩,⟨(R (R Z1313 u30 30) u58 58),Z5670,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2151,Z6925,Z2151,Z2151⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7743,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z663,Z4704,Z663,Z663⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5833,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2412,Z7073,Z2412,Z2412⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3889,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),Z5305,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u52 Z1838 52),Z6750,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7297,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4292,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R Z5473 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z6857,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7578,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z547 12),Z4532,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1364,Z5698,Z1364,Z1364⟩,⟨Z2198,Z6952,Z2198,Z2198⟩,⟨Z3373,(R Z7820 u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),Z4949,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,Z6014,Z1706,Z1706⟩,⟨(R u121 Z2538 121),Z7112,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3635⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4099,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u52 (R u20 Z985 20) 52),Z5358,(R u52 (R u20 Z985 20) 52),(R u52 (R u20 Z985 20) 52)⟩,⟨Z1871,Z6767,Z1871,Z1871⟩,⟨(R u126 Z2806 126),Z7333,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4354 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),Z5522,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u112 Z2058 112),Z6886,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2956 121),Z7613,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z563 12),Z4581,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1461,Z5745,Z1461,Z1461⟩,⟨Z2242,Z6993,Z2242,Z2242⟩,Z3446⟩,⟨⟨(R (R Z782 u32 32) u48 48),Z5000,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1753,Z6310,Z1753,Z1753⟩,⟨(R Z2608 u116 116),Z7158,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3757,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z5051,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1796,Z6715,Z1796,Z1796⟩,⟨(R Z2663 u116 116),Z7202,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z270,Z4215,Z270,Z270⟩,⟨Z1073,Z5408,Z1073,Z1073⟩,⟨Z1937,Z6800,Z1937,Z1937⟩,⟨Z2855,Z7428,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z430 65),Z4414,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z5584,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2102 57),Z6907,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7699,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z637,Z4680,Z637,Z637⟩,⟨(R u96 Z1582 96),Z5790,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u112 Z2285 112),Z7056,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z910,Z5256,Z910,Z910⟩,⟨Z1825,Z6737,Z1825,Z1825⟩,⟨(R u52 Z2680 52),Z7251,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4260,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1112,(R Z5450 u91 91),Z1112,Z1112⟩,⟨(R Z1971 u110 110),Z6829,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u52 Z2884 52),Z7508,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R Z488 u76 76),Z4495,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1322,Z5676,Z1322,Z1322⟩,⟨(R (R Z2162 u46 46) u58 58),Z6931,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7753,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4715,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z5858,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2427 u63 63),Z7078,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4056,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z971 20),(R Z5315 u91 91),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1849,Z6754,Z1849,Z1849⟩,⟨Z2749,Z7301,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z335 7),Z4302,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R Z5484 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),Z6863,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7589,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z551 12),Z4540,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u20 Z1396 20),Z5703,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2213,Z6960,Z2213,Z2213⟩,Z3384⟩,⟨⟨(R u7 Z719 7),(R Z4963 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,Z6054,Z1726,Z1726⟩,⟨(R u121 Z2547 121),Z7130,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4107,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u52 (R u20 Z989 20) 52),Z5365,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1894,Z6773,Z1894,Z1894⟩,⟨(R u126 Z2813 126),Z7354,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4360 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u20 Z1183 20),Z5527,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u112 Z2067 112),Z6890,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2963 121),Z7619,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z567 12),Z4602,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5753,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2250,Z7022,Z2250,Z2250⟩,Z3454⟩,⟨⟨(R u96 Z798 96),Z5015,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1757,Z6374,Z1757,Z1757⟩,⟨Z2613,Z7175,Z2613,Z2613⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z5210 u91 91),Z864,Z864⟩,⟨Z1813,Z6719,Z1813,Z1813⟩,⟨(R u52 Z2668 52),Z7209,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z289,Z4231,Z289,Z289⟩,⟨Z1077,Z5413,Z1077,Z1077⟩,⟨(R (R Z1949 u46 46) u54 54),Z6808,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z2859 127),Z7449,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u12 Z452 12),Z4472,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u121 Z1271 121),Z5660,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),Z6913,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u52 Z3076 52) 64),Z7712,(R u64 (R u52 Z3076 52) 64),(R u64 (R u52 Z3076 52) 64)⟩⟩,⟨⟨Z647,Z4686,Z647,Z647⟩,⟨(R u127 Z1594 127),Z5805,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7061,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z914 u84 84),Z5275,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u52 Z1830 52),Z6741,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 (R u20 Z2684 20) 52),Z7259,(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨(R u71 Z322 71),Z4271,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1121,(R Z5460 u91 91),Z1121,Z1121⟩,⟨(R Z1976 u110 110),Z6840,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2888,Z7518,Z2888,Z2888⟩⟩,⟨⟨(R Z492 u76 76),Z4502,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1339 u94 94),Z5682,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2177,Z6938,Z2177,Z2177⟩,⟨Z3318,Z7776,Z3318,Z3318⟩⟩,⟨⟨Z683,Z4723,Z683,Z683⟩,⟨(R u65 Z1692 65),Z5869,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),Z7089,(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128)⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4068,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z975 20),Z5328,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1857,Z6758,Z1857,Z1857⟩,⟨Z2761,Z7309,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z339 7),(R Z4316 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R Z5497 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z6868,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),Z7593,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z555 12),Z4548,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u20 Z1403 20),Z5715,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2224,Z6974,Z2224,Z2224⟩,Z3390⟩,⟨⟨(R u7 Z725 7),Z4977,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1740,Z6122,Z1740,Z1740⟩,⟨Z2556,Z7136,Z2556,Z2556⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4112,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,Z5376,Z1032,Z1032⟩,⟨Z1905,Z6780,Z1905,Z1905⟩,⟨Z2821,(R Z7359 u111 111),Z2821,Z2821⟩⟩,⟨⟨Z386,Z4376,Z386,Z386⟩,⟨(R Z1206 u32 32),Z5540,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u112 Z2071 112),Z6894,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7639,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z599,Z4614,Z599,Z599⟩,⟨(R (R Z1495 u94 94) u125 125),Z5759,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u12 Z2257 12),Z7041,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3469⟩,⟨⟨Z811,Z5019,Z811,Z811⟩,⟨Z1761,Z6426,Z1761,Z1761⟩,⟨Z2625,Z7179,Z2625,Z2625⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),Z5033,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1773,Z6506,Z1773,Z1773⟩,⟨Z2655,Z7188,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4196 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,Z5388,Z1049,Z1049⟩,⟨Z1921,Z6787,Z1921,Z1921⟩,⟨Z2838,Z7405,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z415 65),Z4392,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1223 96),Z5563,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2079,Z6900,Z2079,Z2079⟩,⟨(R u57 Z3022 57),Z7667,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z625,Z4636,Z625,Z625⟩,⟨Z1553,Z5776,Z1553,Z1553⟩,⟨Z2270,Z7046,Z2270,Z2270⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,Z5233,Z882,Z882⟩,⟨Z1818,Z6726,Z1818,Z1818⟩,⟨(R u52 (R u20 Z2673 20) 52),Z7227,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨Z296,Z4243,Z296,Z296⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5429 u91 91),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1956,Z6817,Z1956,Z1956⟩,⟨(R u127 Z2865 127),Z7491,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z472,Z4478,Z472,Z472⟩,⟨(R (R Z1310 u30 30) u58 58),Z5667,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z6922,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3120 u128 128),Z7735,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z653,Z4700,Z653,Z653⟩,⟨(R u96 Z1649 96),Z5825,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z7070,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z926 20),Z5300,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u52 Z1835 52),Z6747,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2735,Z7294,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z328 71),Z4283,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1128 u94 94),(R Z5469 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1987 7),Z6849,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2908,Z7568,Z2908,Z2908⟩⟩,⟨⟨(R Z541 u76 76),Z4520,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1358,Z5694,Z1358,Z1358⟩,⟨Z2189,Z6947,Z2189,Z2189⟩,⟨Z3337,(R Z7800 u111 111),Z3337,Z3337⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4944,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),Z5990,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),Z7103,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4084,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u52 (R u20 Z980 20) 52),Z5354,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R Z1868 u116 116),Z6764,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2771 u125 125),Z7326,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4336 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R Z5504 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2054 u48 48),(R Z6878 u111 111),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2952 121),Z7605,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z560 12),Z4575,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u96 Z1433 96),Z5730,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2239,Z6983,Z2239,Z2239⟩,Z3437⟩,⟨⟨(R u71 Z745 71),Z4996,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1749,Z6234,Z1749,Z1749⟩,⟨Z2592,Z7152,Z2592,Z2592⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3753,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z5045,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,Z6638,Z1790,Z1790⟩,⟨(R Z2660 u116 116),Z7194,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z267,Z4208,Z267,Z267⟩,⟨Z1060,Z5403,Z1060,Z1060⟩,⟨Z1925,Z6795,Z1925,Z1925⟩,⟨Z2852,Z7416,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z424 65),Z4408,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5578,Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z6904,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7691,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z631,Z4644,Z631,Z631⟩,⟨(R (R Z1578 u32 32) u63 63),Z5783,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u112 Z2279 112),(R Z7050 u111 111),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3822,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,Z5253,Z907,Z907⟩,⟨Z1822,Z6734,Z1822,Z1822⟩,⟨(R u52 Z2677 52),Z7244,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z314 7),Z4247,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R Z5446 u91 91),Z1105,Z1105⟩,⟨Z1963,Z6823,Z1963,Z1963⟩,⟨Z2874,Z7501,Z2874,Z2874⟩⟩,⟨⟨Z485,Z4491,Z485,Z485⟩,⟨(R (R Z1314 u30 30) u58 58),Z5672,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6926,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u127 Z3255 127),Z7749,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z674 u46 46),Z4711,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5835,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2423 u48 48),Z7074,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3927,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z5307,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1845,Z6751,Z1845,Z1845⟩,⟨(R (R Z2744 u54 54) u61 61),Z7298,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4295,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z5477 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z6858,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7582,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z548 12),Z4535,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1365,Z5699,Z1365,Z1365⟩,⟨Z2204,Z6953,Z2204,Z2204⟩,⟨Z3378,Z7823,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z713 7),Z4950,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨(R u121 Z2541 121),Z7122,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3642⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4100,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u52 (R u20 Z986 20) 52),Z5359,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1873,Z6769,Z1873,Z1873⟩,⟨(R u126 Z2807 126),Z7334,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4356 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),Z5523,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u112 Z2061 112),Z6887,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2957 121),Z7614,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z564 12),Z4582,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5747,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2244,Z6995,Z2244,Z2244⟩,Z3447⟩,⟨⟨(R u96 Z787 96),Z5009,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1754,Z6354,Z1754,Z1754⟩,⟨(R Z2610 u116 116),(R Z7160 u111 111),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z5052,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,Z6716,Z1797,Z1797⟩,⟨(R Z2664 u116 116),Z7203,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z271,Z4216,Z271,Z271⟩,⟨Z1074,Z5409,Z1074,Z1074⟩,⟨(R (R Z1945 u46 46) u54 54),Z6802,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z2856 127),Z7438,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4415,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1251 57),Z5654,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2112 121),Z6909,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7705,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z641,Z4683,Z641,Z641⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5793,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R Z2292 u76 76),Z7058,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z911 u84 84),Z5266,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u52 Z1826 52),Z6738,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 (R u20 Z2681 20) 52),Z7252,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4266,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,(R Z5451 u91 91),Z1114,Z1114⟩,⟨(R Z1972 u110 110),Z6832,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u52 Z2885 52),Z7512,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R Z489 u76 76),Z4496,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1328,Z5677,Z1328,Z1328⟩,⟨Z2164,Z6934,Z2164,Z2164⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7754,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4716,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z5860,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u112 Z2498 112),Z7083,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4059,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z972 20),(R Z5319 u91 91),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1851,Z6755,Z1851,Z1851⟩,⟨Z2755,Z7303,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z336 7),Z4303,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R Z5485 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z6864,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),Z7590,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z552 12),Z4543,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u12 Z1397 12),Z5705,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2217,Z6961,Z2217,Z2217⟩,Z3385⟩,⟨⟨(R u7 Z720 7),(R Z4964 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,Z6102,Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z7131,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3649⟩⟩,⟨⟨⟨Z194,Z4108,Z194,Z194⟩,⟨(R u52 (R u20 Z990 20) 52),Z5371,(R u52 (R u20 Z990 20) 52),(R u52 (R u20 Z990 20) 52)⟩,⟨Z1895,Z6775,Z1895,Z1895⟩,⟨(R u126 Z2815 126),Z7356,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4362 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u20 Z1194 20),Z5528,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2068,Z6891,Z2068,Z2068⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7620 u111 111),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 Z569 12),Z4603,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1484,Z5755,Z1484,Z1484⟩,⟨(R u12 Z2251 12),Z7037,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3455⟩,⟨⟨(R u112 Z799 112),Z5016,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1758,Z6382,Z1758,Z1758⟩,⟨(R u52 Z2619 52),Z7176,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3782,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z869,(R Z5214 u91 91),Z869,Z869⟩,⟨Z1814,Z6720,Z1814,Z1814⟩,⟨(R u52 Z2669 52),Z7211,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z290,Z4232,Z290,Z290⟩,⟨Z1079,Z5415,Z1079,Z1079⟩,⟨(R (R Z1950 u46 46) u54 54),Z6810,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 Z2860 127),Z7455,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u12 Z453 12),Z4474,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1279 121),Z5661,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),Z6918,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u52 Z3088 52) 64),Z7714,(R u64 (R u52 Z3088 52) 64),(R u64 (R u52 Z3088 52) 64)⟩⟩,⟨⟨Z649,Z4687,Z649,Z649⟩,⟨(R u127 Z1595 127),Z5808,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7062,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3841,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z915,Z5277,Z915,Z915⟩,⟨Z1831,Z6742,Z1831,Z1831⟩,⟨(R u52 (R u20 Z2685 20) 52),Z7261,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨(R u71 Z324 71),Z4275,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1123 u94 94),(R Z5461 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1977,Z6841,Z1977,Z1977⟩,⟨(R u64 (R u52 Z2896 52) 64),Z7525,(R u64 (R u52 Z2896 52) 64),(R u64 (R u52 Z2896 52) 64)⟩⟩,⟨⟨(R u12 Z500 12),Z4503,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1340 u94 94),Z5683,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2183 u110 110),Z6939,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3319,Z7782,Z3319,Z3319⟩⟩,⟨⟨Z689,Z4724,Z689,Z689⟩,⟨(R u65 Z1694 65),Z5958,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),Z7095,(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,Z3608⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4074,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z976 20),Z5336,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1859,Z6759,Z1859,Z1859⟩,⟨(R Z2766 u125 125),Z7311,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4322 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5499 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z6869,Z2030,Z2030⟩,⟨(R u57 Z2947 57),(R Z7594 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z556 12),Z4556,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u12 Z1404 12),Z5717,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2225,Z6975,Z2225,Z2225⟩,Z3415⟩,⟨⟨(R u71 Z733 71),Z4991,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1741,Z6130,Z1741,Z1741⟩,⟨Z2560,Z7139,Z2560,Z2560⟩,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4114,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1038,Z5377,Z1038,Z1038⟩,⟨Z1908,Z6782,Z1908,Z1908⟩,⟨Z2825,Z7364,Z2825,Z2825⟩⟩,⟨⟨Z387,Z4379,Z387,Z387⟩,⟨(R u96 Z1210 96),Z5548,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u112 Z2073 112),Z6895,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7644,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z602,Z4615,Z602,Z602⟩,⟨(R (R Z1496 u94 94) u125 125),Z5762,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u12 Z2258 12),Z7042,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3470⟩,⟨⟨(R u1 Z814 1),Z5021,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,Z6462,Z1762,Z1762⟩,⟨Z2626,Z7180,Z2626,Z2626⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28437 ok28437)
